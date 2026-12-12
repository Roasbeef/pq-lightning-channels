# chansig

The signature in `commitment_signed`, in one of three modes behind one
abstraction. A channel type names its mode with one byte (`Mode`): 1 is ECC,
2 is PQC, 3 is Hybrid. These matched the funding tree of `docs/design.md` as
it was on 2026-12-07, which had a leaf for each. The owner's rulings of
2026-12-11 replaced that tree with two leaves, an ECC leaf and a hybrid leaf,
and removed every leaf that SHRINCS signatures spend alone. This package was
not changed: it still has the three modes, its PQC mode matches no leaf of the
design, and the design's ECC-enabled state needs two MuSig2 partial signatures
where Hybrid mode has one ECC signature. `docs/spec/channel.md` has the
design as it stands. The
package comment in `chansig.go` is the contract; this page records the
choices, the measurements and what is left open.

`NewSigner(mode, SignerKeys)` holds a node's own keys and signs the peer's
commitment number `height` over the caller's 32-byte `digest`.
`NewVerifier(mode, VerifierKeys)` holds the peer's public key bytes and is
the seam the state machine calls with height, digest and signature bytes. An
unknown mode, or a key the mode cannot use, is an error at construction. The
package imports neither `chanfsm` nor `ledger`.

## The ECC half is a stand-in

The design's ECC half is P-521, and the ECC leaf is a two-of-two MuSig2 key,
so the real ECC half is a MuSig2 partial signature. Neither exists in a
library. Here the ECC half is one BIP 340 Schnorr signature on secp256k1 by
the sender's funding key (`github.com/btcsuite/btcd/btcec/v2/schnorr`).
All of it is in `ecc.go`, so a P-521 half replaces one file. The MuSig2
form of the half is in `musig.go` but not yet wired in; see the section on
it below.

## What each half signs

Neither half signs the caller's digest as is. Each signs the tagged hash

```text
SHA-256(SHA-256(Tag) || SHA-256(Tag) || half || height || digest)
```

where `Tag` is `pq-lightning-channels/chansig/v0` (a placeholder until the
spec chooses one), `half` is 1 for ECC and 2 for PQC, and `height` is eight
big-endian bytes. The height gives the ECC half, which has no leaf index, the
tie to the commitment number that the PQC half's leaf gives it, and ties a
stateless SHRINCS signature, which has no leaf, to its height. The caller's
digest is assumed to commit to the channel and the commitment number; this
package does not check that.

The mode is not signed, because each half of a hybrid signature must stand
alone: the ECC leaf and the PQC leaf are each spent with one half, and
falling back to the SHRINCS half is the point of Hybrid. A half therefore
verifies in every mode that has it, and leaf n signs the same message in PQC
and Hybrid mode, so a change of mode never makes a leaf sign two messages
(`TestPQCHalfSameAcrossModes`). Downgrade protection lies in the verifier's
configured mode: a Hybrid verifier requires both halves, and an ECC or PQC
verifier rejects a hybrid-encoded signature as bytes.

## The hybrid encoding

```text
ecc_len (2 bytes, big-endian) || ecc || pqc_len (2 bytes, big-endian) || pqc
```

The signature must end exactly after the PQC half. Both halves carry a
length, so the encoding parses the same way when a P-521 half of another
size replaces the 64-byte one. A truncated or padded signature, or one whose
lengths disagree with its contents, is rejected as `ErrMalformed` before
either half is checked, and then both halves must verify. A ModeECC verifier
handed a hybrid signature fails to parse it as a 64-byte BIP 340 signature
rather than reading its first half; a ModePQC verifier rejects it through
pqsig's leaf check. The hybrid public key is the 32-byte ECC key followed by
the 48-byte SHRINCS key; both have fixed sizes, so it needs no prefix.

## Determinism

A retransmission must be byte for byte the original (spec rule C4). The PQC
half is a pure function of (key, height, message), as pqsig documents, for
stateful and stateless signatures alike. BIP 340 signing with auxiliary
randomness would not be. The ECC half never passes auxiliary randomness:
btcec then derives the nonce by RFC 6979 from the private key and the signed
hash, so the ECC half is also a pure function of (key, height, digest), and
so is the hybrid signature. `TestDeterministic` and `TestStateless` check
this. The cost is that the nonce loses the protection BIP 340's auxiliary
randomness gives against fault and side-channel attacks.

## What the modes cost

Measured with

```text
go test ./chansig -run xxx -bench . -benchtime 20x -count=1
```

on an Apple M4 Max (16 cores, arm64, darwin), Go 1.27.3, one run of 20
iterations each, so treat the figures as an order of magnitude. Signing and
verifying use the last leaf of the tree. The signature size is the length of
the signature the benchmark signed.

| mode | depth | signature (bytes) | sign | verify |
|---|--:|--:|--:|--:|
| ECC | any | 64 | 0.15 ms | 0.11 ms |
| PQC | 4 | 596 | 0.50 ms | 17 us |
| PQC | 8 | 660 | 7.7 ms | 16 us |
| PQC | 10 | 693 | 31 ms | 16 us |
| Hybrid | 4 | 664 | 0.63 ms | 0.12 ms |
| Hybrid | 8 | 728 | 7.9 ms | 0.13 ms |
| Hybrid | 10 | 761 | 30 ms | 0.12 ms |

The ECC rows are from depth 4 (0.148 ms and 0.112 ms); depths 8 and 10 gave
0.142 to 0.145 ms and 0.107 ms. A hybrid signature is the two halves plus four
bytes of lengths. These figures were taken before `pqsig` moved to the SHRINCS
node cache, so the PQC and Hybrid signing times are those of an uncached
signature, which recomputed the tree on every call; with the cache a signature
at these depths takes tens of microseconds (see `pqsig/README.md`), and this
table was not rerun. Verifying in Hybrid is
dominated by the ECC half. btcec's `schnorr.Sign` verifies each signature it
makes unless given `FastSign`, which this package does not pass, so the ECC
signing figure includes one verification. Depths past 10 were not run here. A
stateless hybrid signature would be 64 + 5777 + 4 = 5845 bytes, from pqsig's
measured stateless size; that size was not benchmarked in this package.

## Tests

The tests use a SHRINCS tree of depth 4 (heights 0 to 15). They cover the
round trip per mode, determinism per mode, a signature for height n failing at
every other height drawn (including stateless ones), the wrong digest and the
wrong key, the hybrid downgrades (each half alone, a corrupted half), every truncation and a padding of a
hybrid signature, single-mode verifiers handed hybrid signatures, each half
of a hybrid signature verifying alone in its own mode, the
stateless opt-in on both sides, and construction errors. `TestRapidRoundTrip`
checks the round trip, height and digest binding and a one-bit flip anywhere
in the signature for random modes, heights and digests.

Each rejecting check was removed in turn and the package's tests run; every
removal made at least one test fail. Removing the hybrid public key's
exact-length check is caught only for a key shorter than 32 bytes (by a
panic), since the PQC half's length check catches every other wrong length.
The package's tests take about 12 seconds under `-race`, most of it the
stateless signatures in `TestStateless`.

## The MuSig2 ECC half

In the design the ECC leaf is a two-of-two MuSig2 key, so the real ECC half
of `commitment_signed` is a MuSig2 partial signature. `musig.go` builds it,
following lnd's simple taproot channels (`lnwallet/musig_session.go`), with
the musig2 package of `github.com/btcsuite/btcd/btcec/v2` doing all of the
arithmetic. It is not yet wired into the modes: `Signer` and `Verifier`
still use the single-signer half in `ecc.go`.

`NewMuSig2(MuSig2Config)` takes the node's own funding scalar, the peer's
funding public key, a 32-byte per-channel nonce seed and an optional
32-byte script root. Both keys are sorted into the key set, so the two nodes
agree on the aggregate key without agreeing on an order. With a script root
the aggregate key is tweaked as BIP 341 tweaks an internal key
(`InternalKey` is the untweaked one, `AggregateKey` the result).

| Method | Used by | Does |
|---|---|---|
| `VerificationNonce(h)` | the owner of commitment *h* | returns the public verification nonce for its own height *h*, sent to the peer ahead of time |
| `SignRemote(h, digest, nonce)` | the peer that signs commitment *h* | makes a fresh signing nonce and returns the partial signature with that nonce |
| `VerifyRemote(h, digest, sig)` | the owner, on receipt | checks the partial signature against the peer's key and the owner's nonce for *h* |
| `Complete(h, digest, sig)` | the owner, at broadcast | checks the partial signature, adds the owner's own, and returns a BIP 340 signature under `AggregateKey` |

Each signs the same tagged message as the single-signer half (`half` = 1),
so the domain separation above carries over unchanged.

The sizes, from the constants in `musig.go` and pinned by
`TestMuSig2Sizes`:

| Item | Bytes |
|---|--:|
| funding public key in the key set (compressed point) | 33 |
| public nonce (two compressed points) | 66 |
| partial signature (the scalar *s*) | 32 |
| partial signature with nonce, *s* then nonce, as lnd's `lnwire.PartialSigWithNonce` | 98 |
| aggregate key (x-only) | 32 |
| completed signature (BIP 340) | 64 |

So the ECC half on the wire grows from 64 bytes to 98. A hybrid signature
would grow by the same 34 bytes; the length-prefixed hybrid encoding parses
it unchanged.

What is a stand-in. secp256k1 stands in for P-521, as in `ecc.go`. The
nonce seed stands in for lnd's taproot nonce shachain, which lnd derives
from the revocation root by an HMAC (`chanstate.DeriveMusig2Shachain`) and
indexes by height; here the randomness for height *h* is a tagged SHA-256 of
the seed and *h*, fed to `musig2.GenNonces` in place of its CSPRNG with the
node's public key, exactly as lnd feeds it the shachain preimage. The tag is
a placeholder. The message is the package's tagged hash, not a BIP 341 or
BIP 342 sighash.

One check is added on top of the musig2 package: each signer nonce must be
two valid compressed points. `musig2.AggregateNonces` alone reads 33 zero
bytes as the point at infinity and accepts it (found by
`TestMuSig2Malformed`); BIP 327 allows infinity only in an aggregate
nonce. lnd makes the same check when it decodes a nonce
(`lnwire.ValidateMusig2Nonce`).

**Hazard 1: retransmission.** `SignRemote` makes a fresh signing nonce on
every call, so it is not deterministic (`TestMuSig2FreshSigningNonce`), and
two calls give two different valid partial signatures for one height. A
retransmitted `commitment_signed` must therefore resend the stored bytes of
the original, never sign again. That keeps spec rule C4 and property P5
(a retransmission is the original) for the ECC half as well as the PQC
half. lnd does the opposite: on reconnection it signs again with a fresh
signing nonce (`resignMusigCommit` in `lnwallet/channel.go`).

**Hazard 2: the owner's nonce.** The owner's verification nonce for height
*h* is fixed by the seed and *h*. If the owner ever completed two
signatures at height *h* over different pairs of aggregate nonce and
message, it would sign twice with one secret nonce, which MuSig2 forbids
and which can leak its funding key. `MuSig2` keeps no state and cannot
prevent this. The caller must: at each height, persist exactly one partial
signature, together with the commitment it signs and in the same write,
never replace it, and call `Complete` only at broadcast and only with that
one. Completing the same partial signature again is safe, since `Complete`
is deterministic and returns the same bytes. The turn protocol's rules S2
and E3 to E4 already mean an honest peer's partial signature is persisted
at most once per height; resending stored bytes (hazard 1) means the owner
is never even offered a second one.

The tests cover the round trip at several heights with and without a tweak,
binding to height, digest, verification nonce and signer key, malformed
lengths, scalars and nonces, the nonce across a restart, heights and
seeds, fresh signing nonces, and construction errors; `TestRapidMuSig2`
draws random heights, digests and tweaks and flips one bit anywhere in the
partial signature. Each rejecting check in `musig.go` was removed in turn
and the MuSig2 tests run; every removal made at least one test fail. No
benchmark was run for this half.

## Open questions

- **Wiring in the MuSig2 half** (issue 8 of the repository). `musig.go` exists
  (see above) but the modes still use the single-signer half. Wiring it in needs the peer's
  verification nonce at signing, a nonce in `revoke_and_ack`,
  `channel_ready` and `channel_reestablish`, and the retransmission rule
  above written into the spec. MuSig2 on P-521 is also unspecified.
- **P-521.** The ECC half is secp256k1 standing in for P-521. The swap
  changes `ecc.go` and the ECC public key and signature sizes, and nothing
  that parses the hybrid encoding.
- **The tag.** `Tag` is a placeholder until the spec fixes the message each
  half signs.
