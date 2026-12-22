# chansig

The signatures `commitment_signed` carries for the funding output, as
`docs/spec/03-transactions-and-scripts.md` sections 3 and 7 describe them. The
package comment in `chansig.go` is the contract; this page records the
choices, the measurements and what is left open.

## What is signed

The funding tree has two leaves (rules FO1 to FO3):

```text
funding_ecc:     <P_agg> OP_CHECKSIG
funding_hybrid:  OP_DUP OP_SHA256 <SHA256(P_agg)> OP_EQUALVERIFY OP_CHECKSIGVERIFY
                 <pq_funding_1> OP_CHECKSIGVERIFY <pq_funding_2> OP_CHECKSIG
```

`P_agg` is the untweaked two-of-two MuSig2 aggregate of the two nodes' P-521
funding keys, sorted. For the receiver's commitment number *n*, the signer
sends three things (`Signature`):

| Part | What it is | Bytes | Wire field (TLV type) |
|---|---|--:|---|
| `ECC` | MuSig2 partial signature, then the signer's public nonce, for `funding_ecc` | 66 + 134 = 200 | `partial_signature_with_nonce` (2) |
| `Hybrid` | the same for `funding_hybrid` | 200 | `hybrid_partial_signature_with_nonce` (58) |
| `PQ` | SHRINCS signature of the signer's `pq_funding_key`, leaf *n*, over the `funding_hybrid` message | 548 to 4,619 stateful, 5,777 stateless | `pq_commitment_signature` (50) |

The caller passes the two messages (`Messages`): the signature hashes of the
commitment for each leaf, which differ because a BIP 341 script-path
signature hash commits to the leaf. This package assumes they commit to the
commitment transaction, and through it to the commitment number, and does not
check that. The SHRINCS signature signs `Messages.FundingHybrid` as is, so a
stateless one, which names no leaf, is tied to its height only through that
hash.

All of the P-521 arithmetic is libp521's (`github.com/roasbeef/libp521`,
pinned at commit b14f9b7 of its `main` branch): key aggregation in
`schnorr/musig2.NewContext`, nonces and partial signatures in its `Session`,
and the check of every share and the final signature in `CombineSig`. The
SHRINCS half is package `pqsig`.

## The API

`New(NodeKeys, PeerKeys)` returns a `Node` for one channel. `NodeKeys` holds
the node's 66-byte P-521 funding private key, a 32-byte nonce seed, its
`pq_funding_key` and whether it may sign statelessly; `PeerKeys` holds the
peer's 67-byte compressed funding key, its 48-byte SHRINCS key, that key's
tree depth and whether its signatures may be stateless. Every key is checked
in `New`, never at signing: a private key out of range, a peer key that is
not a point or equals the node's own, an all-zero seed, a missing
`pq_funding_key` and a depth outside 1 to 30 are `ErrBadKey`.

| Method | Used by | Does |
|---|---|---|
| `AggregateKey()` | both | returns the 66-byte x-only `P_agg` that `funding_ecc` holds and a hybrid spend's witness carries; both nodes compute the same |
| `FundingKey()` | both | returns the node's 67-byte compressed funding key, the peer's `PeerKeys.FundingKey` |
| `VerificationNonces(h)` | the owner of commitment *h* | returns its two public verification nonces for *h*, one per leaf, sent to the peer ahead of time |
| `Sign(h, msgs, nonces)` | the signer of the peer's commitment *h* | returns the two partial signatures with signing nonces and the SHRINCS signature of leaf *h* |
| `Verify(h, msgs, sig)` | the owner, on receipt | checks the SHRINCS signature with `pqsig.Verify` at *h* and both partial signatures |
| `Complete(h, msgs, sig)` | the owner, at broadcast | does what `Verify` does and returns the two 132-byte signatures under `P_agg` |

`Signature.Bytes` and `ParseSignature` are a flat encoding, ECC (200 bytes)
then Hybrid (200 bytes) then PQ to the end, for the state machine's seam,
which carries one byte string. It is not a wire format: the wire carries the
three parts as the TLV records above. `ParseSignature` rejects as
`ErrMalformed` an input shorter than 400 bytes, a partial signature scalar
out of range, a nonce whose two halves are not both valid compressed points,
and a SHRINCS part of a length no SHRINCS signature has (548 to 4,619 or
5,777, the lengths the Lean codec `ShrincsSig.ValidLen` accepts). `Verify`
makes the same checks of the two partial signatures on a `Signature` built
by hand, and `pqsig.Verify` refuses a SHRINCS part that is not a signature.

Past the last leaf, `Sign` returns an error wrapping
`pqsig.ErrHeightOutOfRange`, unless `NodeKeys.AllowStateless` is set, in
which case the SHRINCS part is stateless. A failed SHRINCS check returns
pqsig's error, wrapped, so `errors.Is` works on it; a failed partial
signature is `ErrInvalidSignature`; a peer nonce `Sign` cannot use is
`ErrBadNonce`.

## Nonces

Each leaf's MuSig2 session for commitment *k* has two nonces: the owner's
verification nonce, sent ahead of time, and the signer's signing nonce, sent
with the partial signature. Neither is drawn at random.

**Verification nonce.** The 32 bytes libp521 reads for the owner's nonce for
commitment *k* and a leaf are

```text
SHA-256(T || T || seed || k || leaf),  T = SHA-256("pq-lightning-channels/chansig/verification-nonce/v0")
```

with *k* as eight big-endian bytes and `leaf` one byte (1 for `funding_ecc`,
2 for `funding_hybrid`), and no message is bound, since the nonce is sent
before the message is known. This is rule KY13: the node stores no secret
nonce and sends the same nonce for *k* after a reconnection or a restart.
libp521 also hashes the private key and the key set into the nonce.

**Signing nonce.** The 32 bytes for the signer's nonce are

```text
SHA-256(T' || T' || funding_private_key || seed || k || leaf || msg || peer_nonce)
```

with `T'` the hash of `pq-lightning-channels/chansig/signing-nonce/v0`, and
the message is also bound with libp521's `WithMessage`. This is the pattern
of BIP 327's deterministic signing for the last signer to contribute a nonce:
the signer has the owner's nonce before it makes its own, and any change to
the message or to the owner's nonce changes the signing nonce. Two sessions
share a secret signing nonce only if they share the message and both nonces,
and then they make the same partial signature. So `Sign` is deterministic, and
a retransmitted `commitment_signed` can be re-signed to the same bytes (rule
MC8), which the state machine's simulation checks (`ExactReplay`).

This is a choice. Rule KY13 says a signing nonce "MUST NOT be derived that
way", from a secret, *k* and the leaf alone, because its partial signature
depends on the peer's nonce. That reason does not apply here, since the
derivation takes the peer's nonce and the message too. Rule MC2 asks for "a
fresh signing nonce"; here the nonce is fresh for each pair of message and
peer nonce, not for each call. The tags are placeholders.

## Checking a partial signature, and the hazard

libp521 exports no check of one partial signature on its own. So the owner
checks the peer's this way: it rebuilds its own session from its verification
nonce for that height and leaf, registers the peer's nonce, makes its own
partial signature, and combines the two. `CombineSig` checks each share and
the final signature. The owner's share is never returned.

**Hazard: the completed signature reveals the owner's share.** The 132-byte
combined signature is the sum of the two shares, and the peer knows its own,
so it learns the owner's from the result. The owner's verification nonce for
a height is fixed, so each completed signature the owner releases at one
height for a different challenge gives the peer another share made with one
secret nonce. The challenge changes with the message and also with the
peer's signing nonce: the same commitment retransmitted with a fresh peer
nonce is a second challenge. A MuSig2 nonce has two secret scalars, so three
such shares let the peer compute the owner's funding key. So a node may
complete and publish only the first peer partial signature and nonce it
persisted at that height (rule KY12), and a share computed to check a
signature the node rejects is discarded, never released. `Verify` discards both shares;
`Complete` returns them inside the completed signatures. `Node` keeps no state
and cannot enforce this. The turn protocol's rules S2 and C7 mean an honest
node accepts and persists one commitment per height, and completing the same
signature again is safe, since `Complete` is deterministic.

## What each part costs

Measured with

```text
go test ./chansig -run xxx -bench . -benchtime 200x -count=3
```

on an Apple M4 Max (16 cores, arm64, darwin), Go 1.27.3, one invocation of
three runs of 200 iterations each, at the last leaf of a depth-4 SHRINCS tree:

| Benchmark | run 1 | run 2 | run 3 |
|---|--:|--:|--:|
| `Sign` | 6.25 ms | 6.72 ms | 5.86 ms |
| `Verify` | 11.8 ms | 11.8 ms | 12.7 ms |
| `VerificationNonces` | 0.746 ms | 0.745 ms | 0.744 ms |

`Sign` makes two MuSig2 sessions, each with a partial signature that libp521
checks against itself, plus one SHRINCS signature. `Verify` rebuilds two
sessions, makes the owner's two shares and combines each pair, which checks
both shares and the final signature; the SHRINCS check is tens of
microseconds (`pqsig/README.md`). An earlier single run of the same command
with `-count=1` while other tests were running gave 7.2 ms and 25.0 ms, so
treat these as an order of magnitude. Under the race detector one run with
`-benchtime 20x` gave 97 ms and 243 ms. The secp256k1 stand-in this package
used before was 0.15 ms to sign and 0.11 ms to verify for its ECC half.

## Tests

The tests use a SHRINCS tree of depth 4 (heights 0 to 15). They cover the
round trip and the sizes at several heights; that both nodes compute the same
`P_agg`; that the completed signatures verify with libp521's `schnorr` under
`AggregateKey`, each for its own leaf's message only; determinism, across a
fresh `Node` too, and that a different message or peer nonce for a leaf
changes that leaf's signing nonce and not the other's; that verification
nonces differ by height, leaf and seed; a change to each part failing
(either scalar, either nonce, the SHRINCS signature, the two partial
signatures swapped); the wrong height, swapped leaf messages, either message
changed alone, a node checking its own signature, and the wrong verification
nonces; hostile nonces (a peer nonce that is not a point, a partial signature
whose nonce repeats or cancels the owner's); every rejection of
`ParseSignature` and the same checks in `Verify`; stateless signing past the
last leaf when allowed, `ErrHeightOutOfRange` when not, and a verifier that
does not allow it; and every construction error. `TestRapidRoundTrip` draws
heights and messages and flips one bit anywhere in the flat encoding. It runs
on one goroutine and is skipped under the race detector, where its hundred
rounds take over a minute.

The rejecting checks of `New`, `ParseSignature` and `parsePart`, and the
registration of the peer's nonce in `Sign`, were each removed in turn and the
package's tests run; every removal made at least one test fail. Removing the
parse of either funding key in `New` is caught only by the error text, which
`TestNewErrors` checks, since libp521 refuses the missing key later with
another message. `go test
-race -count=1 -cover ./chansig` reported 98.3% of statements. The lines not
covered are the panic for a MuSig2 session that cannot start, which `New`
rules out, and a failed `Sign` in a signing session, which needs the peer to
cancel a signing nonce it cannot know in advance.

## Open questions

- **The messages.** The caller's two messages stand in for BIP 341 signature
  hashes of a commitment transaction this repository does not build. The
  state machine's adapter derives them from the ledger's digest
  (`chanfsm.DigestMessages`).
- **The nonce exchange.** `VerificationNonces` has to reach the signer before
  it signs. The spec puts the nonces in `channel_ready`, `revoke_and_ack` and
  `channel_reestablish` (rules MV2 and ME1); the state machine's messages do
  not carry them, and the simulation reads them from the peer's `Node`.
- **The signing nonce's derivation** departs from KY13 and MC2 as above, and
  is not yet ruled on.
- **The tags** of the two nonce hashes are placeholders.
- **The reserve.** `Sign` signs leaf *n* for any *n* the tree has; it knows no
  reserve (rule LF3), as `pqsig` does not.
- **MuSig2 on P-521** is libp521's draft, not a published specification.
