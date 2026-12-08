---
title: The chansig package
type: implementation
updated: 2026-12-07
sources: [chansig/README.md, chansig/chansig.go, chansig/ecc.go, chansig/pqc.go, chansig/hybrid.go]
---

# The chansig package

`chansig` is the commitment signature in three modes behind one abstraction
([signature modes](../concepts/signature-modes.md)). `NewSigner(mode, keys)`
signs the peer's commitment number over the caller's 32-byte digest;
`NewVerifier(mode, keys)` is the object [`chanfsm`](chanfsm.md) calls through
its `Verifier` interface. The package imports neither `chanfsm` nor `ledger`.

Each half signs a tagged hash of the half's number, the height and the digest,
with a placeholder tag until the spec fixes one. The mode is not signed, so a
half stands alone. A hybrid signature is the ECC half and the PQC half, each
with a two-byte length, and a truncated or padded one is rejected before either
half is checked. The ECC half derives its nonce deterministically (RFC 6979),
so every signature is a pure function of key, height and digest, as rule C4
requires; the cost is losing the protection BIP 340's auxiliary randomness
gives against fault and side-channel attacks.

Stand-ins: the ECC half is single-signer Schnorr on secp256k1 where the design
has a P-521 MuSig2 partial signature; MuSig2 and P-521 are not built. Each
rejecting check was removed in turn and a test failed, with one exception the
README records. Costs per mode are on the [cost of signing](../concepts/cost-of-signing.md)
page, and the README is [here](../../../chansig/README.md).
