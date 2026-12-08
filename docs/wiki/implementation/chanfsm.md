---
title: The chanfsm package
type: implementation
updated: 2026-12-07
sources: [chanfsm/README.md, chanfsm/doc.go, chanfsm/table.go, chanfsm/sig.go, chanfsm/sigadapter.go, chanfsm/dst_test.go, chanfsm/pmodel_bridge_test.go, go.mod]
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
terminal `Failed`. There is no event for a lost connection: `Restart`, from
the disk, is the only way into `Disconnected`. A driver that loses the
connection, crashes or fails a write discards the machine and calls `Restart`,
so the reconnection state is never built from memory (issue 23, decided by
removing the `Disconnect` event; [open questions](../open-questions.md)). The transition table in `table.go` lists every transition,
and `TestReadmeTable` fails if the table in the package README differs from
it; another test fails on an unlisted transition and every table entry must be
taken. The package README renders the whole table and the state diagram, so
this page does not.

The signature seam is two interfaces, `Signer` (`SignCommitment(height,
digest)`) and `Verifier` (`VerifyCommitment(height, digest, sig)`). Because
the height is the leaf index, the seam carries no tree or counter
([why](../concepts/commitment-number-is-leaf.md)). The tests use a fake whose
signature is a string and which errors if one height is signed with two
digests; [`chansig`](chansig.md) provides real implementations of the seam, and
`sigadapter.go` connects them: `SignerOf` and `VerifierOf` wrap a chansig signer
or verifier, and `DigestHash` turns the ledger's digest string into the 32 bytes
chansig signs (a stand-in for a transaction sighash).

**The simulation.** `TestSimulation` runs two machines under one seeded
scheduler with real keys in each signature mode (SHRINCS depth 4). A step is a
command, a delivery, one effect of a node, a failed write, a cut, a crash, a
restart or a reconnection, so a crash falls before a write, between a write and
its send and between two messages of one send. A failed write and a cut both
discard the machine and restart the node from its disk. After every step it checks the ledger
harness's invariants under the same names, and after the run turn liveness.
Two byzantine events happen once per run: a flipped bit in a signature in
flight and a validly signed `commitment_signed` out of turn, and each must fail
the channel. One run of 100 seeds in each mode took 76 of the 126 table
entries, with 88 failed writes in PQC mode; its other counts, and a driver
variant that keeps its machine after a failed write and is caught, are in the
package README. A seed gives
the same transcript twice. `TestSimulationLastLeaf` records a finding: at the
last leaf the signer errors, the turn stays persisted, and the channel neither
advances nor fails, even after a reconnection; what should happen is on issue 3
([open questions](../open-questions.md)).

**The replay bridge.** `TestPModelBridge` feeds the runs recorded by the
[P model](pmodel.md) into the machine and compares what it emits with what the
model's node printed, with three differences mapped by design. It replayed 4162
lines and 2066 inputs with no divergence in one run.

What the simulation does not reach: receiver checks against messages an honest
peer never sends, every `channel_reestablish` rejection, and the 50 table
entries random runs miss, which only the table conformance test covers.

What it does not cover, from its README: persisting the `Failed` state,
forwarding, data loss recovery, an `error` message, timers and a limit on the
commitment number. One behaviour is not in
the spec: while reestablishing, a peer message other than
`channel_reestablish` fails the channel, and local commands are refused
([reconnection](../concepts/reconnection.md), [open questions](../open-questions.md)).
The README is [here](../../../chanfsm/README.md).
