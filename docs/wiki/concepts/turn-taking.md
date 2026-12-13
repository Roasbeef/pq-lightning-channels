---
title: Turn taking
type: concept
updated: 2026-12-12
sources: [docs/spec/01-turn-protocol.md, docs/design.md, tla/README.md]
---

# Turn taking

At most one node holds the turn, and only the holder proposes updates. A turn
is the exchange of figure 1 in the spec: updates and `commitment_signed` from
the holder, `revoke_and_ack` and `commitment_signed` from the other node, then
`revoke_and_ack` from the holder, which ends the turn and hands it to the
other node. The first turn goes to the node with the lesser node id. The
protocol comes from [BOLTs pull request 867](../sources/bolts-pr-867.md) and
is specified in [the spec](../../spec/01-turn-protocol.md) as rules G, U, C, R, N,
S and E, with properties P1 to P9.

The diagram shows one turn held by A, from height n to height n+1, with the
spec's phase names beside each node, and then a request for the turn by
`update_noop`. [Section 4 of the turn protocol](../../spec/01-turn-protocol.md#4-per-node-state) has the state diagram of the phases,
including reconnection.

```mermaid
sequenceDiagram
    participant A as A (holds the turn)
    participant B as B

    Note over A,B: Both current commitments at height n. A is HoldIdle, B is WaitIdle.

    A->>B: update_add_htlc / update_fulfill_htlc / update_fail_htlc
    Note left of A: Building
    Note right of B: Following

    Note left of A: persist, then sign B's commitment n+1<br/>with leaf n+1 of pq_funding_key
    A->>B: commitment_signed (height n+1, ECC-leaf and hybrid-leaf signatures)
    Note left of A: Signed

    Note right of B: verify every signature, persist,<br/>then sign A's commitment n+1 with leaf n+1
    B->>A: revoke_and_ack (revokes B's commitment n)
    B->>A: commitment_signed (height n+1, ECC-leaf and hybrid-leaf signatures)
    Note right of B: Answered

    Note left of A: verify every signature, persist
    A->>B: revoke_and_ack (revokes A's commitment n)
    Note left of A: WaitIdle
    Note right of B: HoldIdle

    Note over A,B: Both at height n+1. The turn has passed to B.

    opt A wants the turn back while B is idle
        A->>B: update_noop
        B->>A: yield
        Note over A,B: A is HoldIdle, B is WaitIdle
    end
```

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
in [section 9 of the turn protocol](../../spec/01-turn-protocol.md#9-open-points-settled-here): an out-of-turn node sends only `update_noop` and
never signs, an out-of-turn `commitment_signed` is a violation, a holder never
signs an empty turn, an idle holder keeps the turn until asked, and
`channel_reestablish` carries `turn_unfinished`. The cost of the last two,
a round trip for every turn taken from an idle holder, has not been measured.

Checked by the [TLA+ model](../implementation/tla.md) at small bounds, by the
[ledger's harness](../implementation/ledger.md) and by the
[P model](../implementation/pmodel.md); [reconnection](reconnection.md) is
the part of the protocol where the bugs were found. None of this is a proof.

## PTLCs

A PTLC is an HTLC to the turn protocol. Turn taking is also what lets a
`commitment_signed` carry signatures about the sender's own commitment, which
PTLCs need, since both commitments at the next height are fixed when the
holder signs. The [PTLCs](ptlcs.md) page has the argument.
