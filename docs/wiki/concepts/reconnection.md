---
title: Reconnection
type: concept
updated: 2026-12-12
sources: [docs/spec/01-turn-protocol.md, chanfsm/README.md, pmodel/README.md, tla/README.md]
---

# Reconnection

On any disconnection or restart a node continues from its persisted state and
discards the rest: an unsigned turn, an outstanding `update_noop`, and which
node held a resting turn (rule E1). Each node then sends `channel_reestablish`
with two BOLT 2 counters and the `turn_unfinished` field (rule E2; on the
wire a TLV of type 74 with no value, present when set, the number a
placeholder), and decides from its persisted record and the peer's message, by the table in
[section 7 of the turn protocol](../../spec/01-turn-protocol.md#7-reconnection) (rules E3 to E7). Each persisted record has a case: a signed
turn resumes and either replays or awaits, an answered turn resends what the
peer lacks, and a resting node resends the `revoke_and_ack` that ended its turn
or takes the turn by node id. Anything else fails the channel (E7), including
a node whose state is behind its peer's. A node replaying a turn must send the
same updates (E8).

[Section 9 of the turn protocol](../../spec/01-turn-protocol.md#9-open-points-settled-here) records why `turn_unfinished` exists: with BOLT 2's
counters alone, a holder whose `commitment_signed` was never received looks
the same as a node at rest, and if the holder has the greater node id both
nodes then hold the turn. The TLA+ mutant `MutNoTurnBit` finds exactly this,
and so does the P mutant of the same name.

The state machine does one thing the spec leaves open, and so does the P model:
a local command given between reconnecting and receiving the peer's
`channel_reestablish` is refused, and a first message from the peer that is not
`channel_reestablish` fails the channel. Both are marked as open points in
[appendix B, section 3](../../spec/appendix-open.md#3-not-specified-by-the-turn-protocol), which holds the list that section 11 of the turn protocol summarizes, and listed in [open questions](../open-questions.md).
Data loss recovery (BOLT 2's `your_last_per_commitment_secret`) is not
implemented: the ledger fails the channel instead.

Where it is checked: every table row and every sync plan by the
[`chanfsm` tests](../implementation/chanfsm.md), every reachable pair of
persisted records by the [ledger](../implementation/ledger.md), and the
reconnection exchange as messages, with faults between them, by the
[P model](../implementation/pmodel.md). See also [turn taking](turn-taking.md).
