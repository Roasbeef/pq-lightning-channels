---
title: The chanfsm package
type: implementation
updated: 2026-12-07
sources: [chanfsm/README.md, chanfsm/doc.go, chanfsm/table.go, chanfsm/sig.go, go.mod]
---

# The chanfsm package

`chanfsm` is the state machine of one node, written with the `protofsm` API of
lnd pull request 11229 and modelled on lnd's `lnwallet/chanfsm`
([source](../sources/lnd-chanfsm-stack.md)). It is much smaller than lnd's,
because the [ledger](ledger.md) already decides everything the protocol
decides. A transition calls the one ledger method its event names and returns
the next state and a list of effects as values: `Persist`, `Send`, `Refused`
and `FailChannel`, with `Persist` always before `Send` in one transition.
There is no link, switch, wallet or transaction.

States: the seven working phases, plus `Disconnected`, `Reestablishing` and a
terminal `Failed`. The transition table in `table.go` lists every transition,
and `TestReadmeTable` fails if the table in the package README differs from
it; another test fails on an unlisted transition and every table entry must be
taken. The package README renders the whole table and the state diagram, so
this page does not.

The signature seam is two interfaces, `Signer` (`SignCommitment(height,
digest)`) and `Verifier` (`VerifyCommitment(height, digest, sig)`). Because
the height is the leaf index, the seam carries no tree or counter
([why](../concepts/commitment-number-is-leaf.md)). The tests use a fake whose
signature is a string and which errors if one height is signed with two
digests; [`chansig`](chansig.md) provides real implementations of the seam.

What it does not cover, from its README: the deterministic simulation test,
persisting the `Failed` state, forwarding, data loss recovery, an `error`
message, timers and a limit on the commitment number. One behaviour is not in
the spec: while reestablishing, a peer message other than
`channel_reestablish` fails the channel, and local commands are refused
([reconnection](../concepts/reconnection.md), [open questions](../open-questions.md)).
The README is [here](../../../chanfsm/README.md).
