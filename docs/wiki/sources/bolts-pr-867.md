---
title: "Source: BOLTs pull request 867"
type: source
updated: 2026-12-12
sources: [docs/raw/2026-12-07-bolts-pr-867-simplified-update.md, docs/spec/01-turn-protocol.md, docs/design.md]
---

# Source: BOLTs pull request 867

`option_simplified_update` by Rusty Russell, closed on 2026-05-30 with a
request to revive it. It is the base of the [turn-taking protocol](../concepts/turn-taking.md).
The diff was read in full on 2026-12-07; the [raw record](../../raw/2026-12-07-bolts-pr-867-simplified-update.md)
says what else was and was not read.

What the pull request gives this repository: the rule that nodes take turns
(the first turn goes to the node with the lesser SEC1-encoded node id), that
sending `revoke_and_ack` gives up the turn and receiving it takes the turn,
that `update_noop` asks for a `yield`, and that a node with an unfinished turn
must retransmit the same updates after a reconnection. Its stated benefits are
one commitment in flight, an exact replay on reconnection, and matching
commitments at the same height.

What this repository changes, argued in the spec: an out-of-turn node sends
only `update_noop` and never signs, there is no `update_fee`, and
`channel_reestablish` carries a `turn_unfinished` field, because BOLT 2's two
counters cannot tell a node that the peer's turn is unfinished when the
holder's `commitment_signed` was never received. The model checker finds both
nodes holding the turn without the field (mutant `MutNoTurnBit`).

One claim about the pull request is the spec's, not this page's: its
reconnection test, read with BOLT 2's definitions, is true for both nodes at
rest, so it cannot be used as written.
