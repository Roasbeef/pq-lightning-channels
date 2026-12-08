---
title: Turn taking
type: concept
updated: 2026-12-07
sources: [docs/spec/turn-protocol.md, docs/design.md, tla/README.md]
---

# Turn taking

At most one node holds the turn, and only the holder proposes updates. A turn
is the exchange of figure 1 in the spec: updates and `commitment_signed` from
the holder, `revoke_and_ack` and `commitment_signed` from the other node, then
`revoke_and_ack` from the holder, which ends the turn and hands it to the
other node. The first turn goes to the node with the lesser node id. The
protocol comes from [BOLTs pull request 867](../sources/bolts-pr-867.md) and
is specified in [the spec](../../spec/turn-protocol.md) as rules G, U, C, R, N,
S and E, with properties P1 to P9.

The design leans on it for three reasons, each argued in
[design.md](../../design.md). Only one commitment is in flight, so there is one
leaf of the funding key in flight. A reconnection replays an unfinished turn
exactly, so a retransmission is the same message and signs with the same leaf
([the commitment number is the leaf](commitment-number-is-leaf.md)). And one
commitment in flight reduces MuSig2 nonce bookkeeping to one nonce each way
per turn. A turn also batches any number of updates under one pair of
signatures, which matters because every signature is large.

A node that wants to send while the other holds the turn sends `update_noop`;
the holder answers `yield` if it has not started its own turn, and ignores the
request if it has (rules N1 to N3). Differences from the pull request, settled
in the spec's section 9: an out-of-turn node sends only `update_noop` and
never signs, an out-of-turn `commitment_signed` is a violation, a holder never
signs an empty turn, an idle holder keeps the turn until asked, and
`channel_reestablish` carries `turn_unfinished`. The cost of the last two,
a round trip for every turn taken from an idle holder, has not been measured.

Checked by the [TLA+ model](../implementation/tla.md) at small bounds, by the
[ledger's harness](../implementation/ledger.md) and by the
[P model](../implementation/pmodel.md); [reconnection](reconnection.md) is
the part of the protocol where the bugs were found. None of this is a proof.
