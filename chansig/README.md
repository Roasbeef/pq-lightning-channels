# chansig

The signature in `commitment_signed`, in one of three modes behind one
abstraction. A channel type names its mode with one byte (`Mode`): 1 is ECC,
2 is PQC, 3 is Hybrid. These match the three leaves of the funding tree in
`docs/design.md`: the ECC leaf, the PQC leaf and the combined leaf. The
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
All of it is in `ecc.go`, so a P-521 half replaces one file. MuSig2 is
deliberately not built; see the open questions below.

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
bytes of lengths. Signing at depth 10 is dominated by SHRINCS, which recomputes
the tree on every call (see `pqsig/README.md`), and verifying in Hybrid is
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

## Open questions

- **The ECC half as a MuSig2 partial signature.** In the design the ECC leaf
  is a MuSig2 key, so the ECC half of `commitment_signed` is a partial
  signature. That needs a nonce exchange, a place in the ledger for the
  nonces, and a rule for retransmission (the same partial signature needs
  the same nonce, which must never sign a different message). MuSig2 on
  P-521 is also unspecified. Not built.
- **P-521.** The ECC half is secp256k1 standing in for P-521. The swap
  changes `ecc.go` and the ECC public key and signature sizes, and nothing
  that parses the hybrid encoding.
- **The tag.** `Tag` is a placeholder until the spec fixes the message each
  half signs.
