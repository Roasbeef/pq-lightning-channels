---
title: Signature modes
type: concept
updated: 2026-12-07
sources: [docs/design.md, chansig/README.md, pqsig/README.md]
---

# Signature modes

A channel can rely on the ECC signature at every level and also carry SHRINCS
signatures so that it can fall back to them (hybrid). ECC-only and PQC-only are
the other two modes. This is the owner's direction of 2026-12-07
([source](../sources/owner-direction.md)), and the three modes match the three
leaves of the [funding tree](funding-tree.md). The statement is in
[design.md](../../design.md), "Signature modes".

`chansig` implements the three behind one `Signer` and `Verifier`, with the
mode named by one byte (1 ECC, 2 PQC, 3 Hybrid). Three points carry weight:

- The mode is not part of the signed message, so each half of a hybrid
  signature stands alone and can spend its own leaf. A half therefore verifies
  in every mode that has it, and leaf *n* signs the same message in PQC and
  Hybrid mode.
- Downgrade protection lies in the verifier's configured mode: a Hybrid
  verifier requires both halves.
- Signatures are deterministic today, so a retransmission is byte for byte the
  original (rule C4).

Two parts are stand-ins. The ECC half is a secp256k1 BIP 340 Schnorr signature
where the design has P-521, and it is a single-signer signature where the
design has a MuSig2 partial signature. The MuSig2 form of the half is built in
`chansig/musig.go` (two-party key aggregation, a verification nonce per height,
a partial signature with its signing nonce, completion at broadcast), but it is
not wired into `Signer` or `Verifier`: wiring it needs a nonce exchange, a
place in the ledger for the nonces and a retransmission rule, and is waiting on
the rulings on issue 8 ([chansig](../implementation/chansig.md)). Swapping the
curve changes `chansig/ecc.go` and `chansig/musig.go`. One consequence of
wiring it in: the ECC half would no longer be deterministic, so the third point
above would hold for it only by resending the stored bytes. The encoding, sizes and
costs are in [`chansig/README.md`](../../../chansig/README.md), summarized on the
[chansig page](../implementation/chansig.md).
