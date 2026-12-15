---
title: The chanfsm package
type: implementation
updated: 2026-12-14
sources: [chanfsm/README.md, chanfsm/doc.go, chanfsm/table.go, chanfsm/sig.go, chanfsm/sigadapter.go, chanfsm/dst_test.go, chanfsm/dst_sig_test.go, chanfsm/pmodel_bridge_test.go, go.mod]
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
removing the `Disconnect` event, and the issue is closed). The transition table in `table.go` lists every transition,
and `TestReadmeTable` fails if the table in the package README differs from
it; another test fails on an unlisted transition and every table entry must be
taken. The package README renders the whole table and the state diagram, so
this page does not.

The signature seam is two interfaces, `Signer` (`SignCommitment(height,
digest)`) and `Verifier` (`VerifyCommitment(height, digest, sig)`). Because
the height is the leaf index, the seam carries no tree or counter
([why](../concepts/commitment-number-is-leaf.md)). The tests use a fake whose
signature is a string and which errors if one height is signed with two
digests; [`chansig`](chansig.md) provides the real implementation, and
`sigadapter.go` connects them: `SignerOf` and `VerifierOf` wrap a
`chansig.Node`, and `DigestMessages` turns the ledger's digest string into the
two messages chansig signs, one per funding leaf (stand-ins for the
transaction's signature hashes). The signature crosses the seam in chansig's
flat encoding. `SignerOf` also takes a function giving the peer's MuSig2
verification nonces for a height, because the ledger's messages do not carry
the nonce exchange; the simulation reads them from the peer's `chansig.Node`.

**The simulation.** `TestSimulation` runs two machines under one seeded
scheduler with real keys: P-521 MuSig2 and SHRINCS at depth 4. A step is a
command, a delivery, one effect of a node, a failed write, a cut, a crash, a
restart or a reconnection, so a crash falls before a write, between a write and
its send and between two messages of one send. A failed write and a cut both
discard the machine and restart the node from its disk. After every step it checks the ledger
harness's invariants under the same names, and after the run turn liveness.
Two byzantine events happen once per run: a flipped bit in a signature in
flight and a validly signed `commitment_signed` out of turn, and each must fail
the channel. One run of 100 seeds took 76 of the 126 table entries, with 95
failed writes; its other counts, and a driver variant that keeps its machine
after a failed write and is caught (checked before chansig moved to P-521),
are in the package README. P-521 made each signature cost milliseconds, so the
seeds run in 16 parallel subtests, and under the race detector 32 seeds run
instead of 100; the README gives the times. A seed gives
the same transcript twice. `TestSimulationLastLeaf` records a finding: at the
last leaf the signer errors, the turn stays persisted, and the channel neither
advances nor fails, even after a reconnection; what should happen is on issue 3
([open questions](../open-questions.md)).

**The replay bridge.** `TestPModelBridge` feeds the runs recorded by the
[P model](pmodel.md) into the machine and compares what it emits with what the
model's node printed, with four differences mapped by design. It replayed 4220
lines, 2109 inputs and 54 completed turns with no divergence on 2026-12-14.
The fourth difference is amounts, which the P model does not have: since
2026-12-14 `AddHTLC` carries an amount and `New` takes the channel's
`ledger.Funding` and `ledger.Limits`, so the bridge gives every add the
same amount, which its funding and limits always allow, and maps the
digests between the model's form and the ledger's, which writes each
entry's amount. The transition table lists a refused `AddHTLC` in HoldIdle
and Building for an add the node cannot afford.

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
