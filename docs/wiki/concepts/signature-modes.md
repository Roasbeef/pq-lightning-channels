---
title: Signature modes
type: concept
updated: 2026-12-14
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

## What the code does

Until 2026-12-14 the Go package `chansig` implemented the three modes of
2026-12-07, with the mode named by one byte and a secp256k1 stand-in for the
ECC half. It now has no modes. For the receiver's commitment it makes the
spec's three signatures: a P-521 MuSig2 partial signature with its nonce for
each of the two funding leaves, and a SHRINCS signature of leaf *n* over the
`funding_hybrid` message, and a verifier requires all three. That is the
ECC-enabled state; the code has no way to leave out the `funding_ecc`
signature, so the disabled state is not implemented. Signing is
deterministic, including the MuSig2 signing nonce, so a retransmission is byte
for byte the original (rules C4 and MC8). The encoding, sizes and costs are in
[`chansig/README.md`](../../../chansig/README.md), summarized on the
[chansig page](../implementation/chansig.md).
