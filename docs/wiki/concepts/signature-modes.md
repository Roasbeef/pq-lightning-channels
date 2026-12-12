---
title: Signature modes
type: concept
updated: 2026-12-12
sources: [docs/design.md, docs/spec/03-transactions-and-scripts.md, docs/raw/2026-12-11-owner-rulings.md, chansig/README.md, pqsig/README.md]
---

# Signature modes

The design no longer has signature modes to choose from. The owner's direction
of 2026-12-07 named three, hybrid, ECC-only and PQC-only, matching the three
funding leaves of that date. The owner's rulings of 2026-12-11
([source](../sources/owner-direction.md)) removed every leaf that SHRINCS
signatures spend alone and left the [funding tree](funding-tree.md) with two
leaves, so a channel is in one of two states:

| State | Signatures exchanged on an update |
|---|---|
| ECC leaves enabled | the ECC-leaf signatures and the hybrid-leaf signatures |
| ECC leaves disabled | the hybrid-leaf signatures only |

Both sets are exchanged on every update, and the nodes expect to publish only
the ECC-leaf ones. Only the pure ECC leaves are expected to be disabled; the
design assumes a P-521 signature inside a hybrid leaf stays valid, so after
that the channel keeps exchanging the hybrid set and P-521 and MuSig2 stay for
its life. The statement is in [design.md](../../design.md), "Signature modes"
and "When ECC leaves are disabled", and in section 9 of
[spec document 3](../../spec/03-transactions-and-scripts.md). How the two nodes agree on the moment is
[open](../open-questions.md).

## What the code still does

The Go package `chansig` was not changed and still implements the three modes
of 2026-12-07 behind one `Signer` and `Verifier`, with the mode named by one
byte (1 ECC, 2 PQC, 3 Hybrid). Its PQC mode, a SHRINCS signature alone,
matches no leaf of the design now. Its Hybrid mode carries one ECC signature
and one SHRINCS signature, each standing alone, where the ECC-enabled state
needs two MuSig2 partial signatures, one for each funding leaf, and a SHRINCS
signature. What it shows that still applies:

- The mode is not part of the signed message, so a half verifies in every mode
  that has it, and leaf *n* signs the same message in PQC and Hybrid mode. The
  design keeps this for its two states: the hybrid-leaf signatures are the same
  in both.
- Downgrade protection lies in the verifier's configured mode: a Hybrid
  verifier requires both halves.
- Signatures are deterministic today, so a retransmission is byte for byte the
  original (rule C4).

Two parts were stand-ins already. The ECC half is a secp256k1 BIP 340 Schnorr
signature where the design has P-521, and it is a single-signer signature where
the design has a MuSig2 partial signature. The MuSig2 form of the half is built
in `chansig/musig.go` (two-party key aggregation, a verification nonce per
height, a partial signature with its signing nonce, completion at broadcast),
for one session, but it is not wired into `Signer` or `Verifier`: wiring it
needs a nonce exchange, a place in the ledger for the nonces and a
retransmission rule, and is waiting on the rulings on issue 8
([chansig](../implementation/chansig.md)). Swapping the curve changes
`chansig/ecc.go` and `chansig/musig.go`. One consequence of wiring it in: the
ECC half would no longer be deterministic, so the third point above would hold
for it only by resending the stored bytes. The encoding, sizes and costs are in
[`chansig/README.md`](../../../chansig/README.md), summarized on the
[chansig page](../implementation/chansig.md).
