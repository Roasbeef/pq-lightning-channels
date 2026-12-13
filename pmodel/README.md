# P model of the turn protocol

This directory is a model of the turn-taking update protocol of
[docs/spec/01-turn-protocol.md](../docs/spec/01-turn-protocol.md), written in
[P](https://p-org.github.io/P/): two node machines, a world that drives
them and delivers, cuts and crashes, and one monitor per property P1 to P8
of the spec. The P checker runs the machines under many random schedules
and stops at the first violated monitor. It complements the TLA+ model in
[../tla/](../tla/README.md), which checks every behaviour of a smaller
instance. Neither is a proof; both are evidence about the rules.

## Running it

```sh
pmodel/check.sh                    # SCHEDULES=2000 by default
SCHEDULES=20000 pmodel/check.sh    # the run quoted below
KEEP_TRACES=1 TRACE_RUNS=5 pmodel/check.sh   # refresh traces/
```

`check.sh` compiles the project, runs every honest case for `SCHEDULES`
schedules and requires no bug, runs every mutant case and requires the
monitor named for it to fire, then records `TRACE_RUNS` seeded schedules
of each honest case twice and requires the two recordings to be equal. It
prints one line per case and exits non-zero if anything is not as
expected. It needs P 3.0.4 (`dotnet tool install --global P --version
3.0.4`, found on `PATH` or at `~/.dotnet/tools/p`).

| Variable | Default | Meaning |
|---|---|---|
| `SCHEDULES` | 2000 | schedules per case |
| `MAX_STEPS` | 20000 | scheduling step bound per schedule |
| `TRACE_SEED` | 1 | seed of the recorded runs |
| `TRACE_RUNS` | 20 | schedules recorded per honest case |
| `KEEP_TRACES` | 0 | set to 1 to write the recorded traces into `traces/` |

To see one failing execution:

```sh
cd pmodel
p compile -pp turnprotocol.pproj
p check PGenerated/PChecker/net8.0/TurnProtocolModels.dll \
  -tc tcMutNoTurnBit -s 2000 -v
```

## What is modelled

| File | Contents |
|---|---|
| `src/node.p` | `Node`: one node, rule by rule, with the mutant switches |
| `src/world.p` | `World`: owners' commands, the two links, faults, the drain |
| `src/spec.p` | the monitors |
| `test/turn_test.p` | drivers and test cases |
| `scripts/extract_traces.sh` | pulls the node trace lines out of `p check -v` output |
| `traces/` | recorded honest runs for the replay bridge |

**Node.** Its state is the Go ledger's: the phase, its current commitment,
the peer's current commitment as it knows it, the turn's updates, whether
an `update_noop` is outstanding, and the in-flight commitment with its
digest. What it persists is a separate value with the shape of the
ledger's `Restored` (rule S1). A crash or a cut keeps only that value
(rule E1); the node then sends `channel_reestablish` and waits in a
Reestablishing phase for the peer's, which it answers with the
reconnection table, `turn_unfinished` included. A signature is the digest
of the signed commitment and one bit for whether both halves verify, as in
the ledger and the TLA+ model; the signer's leaf is the commitment number,
so there is no leaf counter. A table entry is a status and a lock kind,
hash for an HTLC or point for a PTLC, which no rule reads and the digest
includes. HTLC keys and digests name the nodes absolutely (A is the
lesser node id), so both nodes compute the same digest without
translating local and remote.

A transition that both persists and sends (rules C1, C2 and R2) is split
in two: the node writes, then waits in a `Pending` state until World
either releases its messages or crashes it. So a crash between the persist
and the send is a step World can choose, not an argument about message
loss.

**World.** It hands one event at a time to one node and waits for the
node's acknowledgement. Its choices: a command from either owner (add,
fulfill, fail, sign, request the turn; three in four are commands the
node's phase allows, the rest may be refused), delivery of the next
message in either direction (in order per direction), an owner coming to
want the turn, a cut, a crash of either node, a crash of a pending node,
and clearing the `ok` bit of one `commitment_signed` in flight. A cut and
a crash both empty both links and reconnect both nodes, one after the
other, through an ordinary exchange of `channel_reestablish` messages.
After a budget of 100 to 299 steps World drains: it finishes pending
transitions, delivers everything, has a holder with updates sign and has
a node that wants the turn ask for it, until nothing is left. A failed
channel ends the run.

**Monitors.** Named as `tla/TurnProtocol.tla` and
`ledger/harness_test.go` name the properties. Each keeps its own
bookkeeping from announcements and reads no node variable.

| Spec | Monitor | Checks |
|---|---|---|
| P1 | `OneInFlight` | per owner, distinct signed digests at or above the revoked height number at most two, and at most three over both |
| P2 | `Agreement` | when both nodes rest, the current commitments are equal and each node's view of the peer's is the peer's |
| P3 | `BothHalves` | a node revokes height k only after accepting k + 1 with both halves valid |
| P4 | `NoLeafReuse` | no signer signs one commitment number with two digests |
| P5 | `ExactReplay` | every `commitment_signed` for one owner and height carries the same digest and turn updates |
| P6 | `TurnExclusive` | the two nodes never both hold the turn |
| P7 | `TurnLiveness` | hot while a node wants the turn and does not hold it; a run that ends hot is a liveness bug |
| P8 | `HonestNeverFails` | a node fails the channel only after a corruption |

The node also asserts the model's own `PersistDiscipline` after every
event that is not mid-transition: what is on disk is the projection of the
node's state.

## Rule-to-handler map

| Rule | `src/node.p` |
|---|---|
| G1 | `Init` entry |
| G2 | `RecvRevocation`, `RecvYield`, `OnReestablish` are the only places the phase crosses between holder and non-holder |
| G3 | `MsgKind` has no `update_fee` |
| G4 | `Violate`; `OnMsg` on `M_REEST` |
| U1 | `HolderCheck`, `CmdAdd`, `CmdRemove` |
| U2 | `CmdAdd` (`NextId`) |
| U3 | `CmdRemove` (`RemovableErr`) |
| U4, U5, U6, U7 | `RecvUpdate` |
| C1, C3, C4, C5 | `CmdSign` |
| C2 | `RecvSig`, phase Following |
| C6, C8 | `RecvSig`, the other phases |
| C7 | `CheckSig` |
| R1, R2 | `RecvSig`: `Persist` before `Stage` |
| R3 | `RecvRevocation` |
| N1 | `CmdRequest` |
| N2, N3 | `RecvNoop` |
| N4 | a yield is built only in `RecvNoop` |
| N5 | `RecvYield` |
| N6 | `req` is not part of `tDisk`; `Reconnect` clears it |
| S1 | `tDisk`, `Project` |
| S2 | `Persist` then `Stage`, released from state `Pending` |
| S3 | `Persist` is called only by `CmdSign`, `RecvSig`, `RecvRevocation` (and the two mutants) |
| E1 | `Reconnect` |
| E2 | `Reconnect` (the `channel_reestablish` fields) |
| E3 to E7 | `OnReestablish` |
| E8 | `OnReestablish` replays `upd` from disk |

## Cases and results

| Case | Kind | Faults | Corrupt | Monitors |
|---|---|---:|---:|---|
| `tcHonest` | honest | 0 | 0 | all eight |
| `tcFaults` | honest | 4 | 0 | all eight |
| `tcCorrupt` | honest | 3 | 1 | all eight |
| `tcMutOutOfTurnSig` | mutant | 0 | 0 | `OneInFlight` |
| `tcMutSignBeforePersist` | mutant | 1 | 0 | `NoLeafReuse` |
| `tcMutReplayNewUpdates` | mutant | 1 | 0 | `ExactReplay` |
| `tcMutNoTurnBit` | mutant | 1 | 0 | `TurnExclusive` |
| `tcMutRevokeBeforeVerify` | mutant | 0 | 1 | `BothHalves` |
| `tcMutNoYield` | mutant | 1 | 0 | `TurnLiveness` |

Each node may offer six HTLCs or PTLCs per run, each add drawing its lock
kind evenly from the two, and an owner may come to want
the turn three times. Each mutant switches on one flag of `tProfile` in
both nodes; the flag breaks the node the way the TLA+ mutant of the same
name does (see the comment on `tProfile` in `src/node.p` and the mutant
table in [../tla/README.md](../tla/README.md)), uses that mutant's fault
budget, and attaches only the monitor its `.cfg` file checks.

The "depth" in the mutant lines is the number of events the two nodes
were given (commands, messages, reconnections and releases) in the
failing schedule. The schedule number is the one the checker stopped at.

The summary lines of the run of `KEEP_TRACES=1 TRACE_RUNS=5 ./check.sh`
started at 2026-12-12 20:06 UTC with the default 2000 schedules, after
adds gained a lock kind, copied from its output. It exited 0 and took 41
minutes 9 seconds, sharing the machine with TLC for most of that time; the
earlier run before the lock kind, alone, took 9 minutes 30 seconds.

```text
P 3.0.4.0, schedules 2000, max steps 20000
PASS tcHonest: 0 bugs in 2000 schedules; scheduling points 902 (min), 1819 (avg), 2775 (max).
PASS tcFaults: 0 bugs in 2000 schedules; scheduling points 964 (min), 1890 (avg), 2875 (max).
PASS tcCorrupt: 0 bugs in 2000 schedules; scheduling points 65 (min), 671 (avg), 2832 (max).
PASS tcMutOutOfTurnSig: OneInFlight fired in schedule 2 after 40 node inputs: Assertion Failed: src/spec.p:79:5 OneInFlight: unrevoked commitments A 2, B 2
PASS tcMutSignBeforePersist: NoLeafReuse fired in schedule 2 after 32 node inputs: Assertion Failed: src/spec.p:169:9 NoLeafReuse: B signed leaf 1 with two different digests
PASS tcMutReplayNewUpdates: ExactReplay fired in schedule 4 after 36 node inputs: Assertion Failed: src/spec.p:203:9 ExactReplay: B's commitment 1 was sent twice, differently
PASS tcMutNoTurnBit: TurnExclusive fired in schedule 35 after 20 node inputs: Assertion Failed: src/spec.p:227:7 TurnExclusive: both hold the turn, A in HoldIdle and B in Signed
PASS tcMutRevokeBeforeVerify: BothHalves fired in schedule 1 after 11 node inputs: Assertion Failed: src/spec.p:141:7 BothHalves: A revoked 0 without accepting 1 with both halves valid
PASS tcMutNoYield: TurnLiveness fired in schedule 25 after 219 node inputs: PImplementation.TurnLiveness detected liveness bug in hot state 'Wanting' at the end of program execution.
PASS trace tcHonest: 5 runs, seed 1, 1435 lines, same on a second recording
PASS trace tcFaults: 5 runs, seed 1, 1792 lines, same on a second recording
PASS trace tcCorrupt: 5 runs, seed 1, 788 lines, same on a second recording
```

Which monitor caught each mutant, and where, in that run:

| Mutant | Monitor | Schedule | Depth (node inputs) |
|---|---|---:|---:|
| `MutOutOfTurnSig` | `OneInFlight` | 2 | 40 |
| `MutSignBeforePersist` | `NoLeafReuse` | 2 | 32 |
| `MutReplayNewUpdates` | `ExactReplay` | 4 | 36 |
| `MutNoTurnBit` | `TurnExclusive` | 35 | 20 |
| `MutRevokeBeforeVerify` | `BothHalves` | 1 | 11 |
| `MutNoYield` | `TurnLiveness` | 25 | 219 |

The schedule and depth change with the random seed, since the checker
stops at the first failing schedule; an earlier run at 300 schedules and
a shorter step budget caught the same six with the same monitors at
depths between 14 and 90.

Two ad hoc checks that the monitors are not vacuous, run on scratch copies
of the model and not kept: resending `commitment_signed` before
`revoke_and_ack` under rule E4 was caught by `HonestNeverFails` in
`tcFaults` ("A failed the channel with no corruption: ErrOutOfTurn"), and
dropping the table of the peer's commitment on `revoke_and_ack` was caught
by `Agreement`.

## How this differs from the TLA+ model

| | TLA+ (`tla/`) | P (`pmodel/`) |
|---|---|---|
| Search | every behaviour within the bounds | a sample of random schedules |
| HTLCs per node | 1 or 2 ids | 6 adds per run, ids reused after a forgotten turn |
| Faults | 1 (Safety), 6 (Faults), 3 (Liveness) | up to 4, plus 1 corruption |
| Persist and send | one atomic step; the opposite order is the mutant | separate steps, with a crash between them a choice |
| Reconnection | both nodes rebuild and plan in one atomic step | two `channel_reestablish` messages on the links, processed one at a time, with faults possible in between |
| Refused commands | not modelled; guards only enable legal ones | issued and recorded |
| Liveness | `wants ~> Holder` under weak fairness, and deadlock freedom | only that the drain at the end of a bounded run leaves no node wanting the turn; the drain asserts it settles within 1000 steps |

What the TLA+ model can show and this one cannot: that no behaviour
within its bounds violates a property, and liveness under fairness over
infinite behaviours. What this one adds: more HTLCs and more faults per
run, and longer histories, though not long ones (100 schedules of
`tcFaults` at seed 1 wrote 441 HolderRevoked records, about four turns
per schedule), a crash between a write and its send as a
separate event, reconnection as a message exchange rather than an atomic
step, and node traces that a replay bridge can feed to the Go state
machine. A schedule count says nothing about coverage of the state
space; the honest results only say these schedules found nothing.

## Traces

Every line a node prints for the bridge starts with `CTRACE <node>`; the
checker prefixes it with `<PrintLog> ` under `-v`, and
`scripts/extract_traces.sh` strips both. A run starts with each node's
`begin` line. The lines are:

| Line | Meaning for the Go ledger |
|---|---|
| `A begin lesser=1` | `New(lesser)` |
| `A in cmd add lock=L`, `fulfill id=N`, `fail id=N`, `sign`, `request` | a local command; `L` is `hash` or `point` |
| `A out refuse ErrX` | the command is refused with the ledger error of that name (`ErrReestablishing` has no ledger counterpart; see the replay bridge below) |
| `A in msg <msg>` | a peer message received |
| `A out send <msg>` | a message released to the peer |
| `A out persist <record> local=(...) remote=(...) ...` | the write of `Step.Persist`, printed as the record type and its fields |
| `A out fail ErrX[: reason]` | a `*Violation`; the channel fails |
| `A in cut`, `A in crash` | the node continues from disk; it then sends `channel_reestablish` |
| `A out plan Resume`, `Await`, `ReplayTurn`, `ResendRevocation`, `ResendAnswer` | the `SyncPlan` variant, followed by its messages |

Messages print as `add id=N lock=L`, `fulfill id=N`, `fail id=N`,
`cs h=N ok=B d=<digest>`, `raa h=N`, `noop`, `yield` and
`reest nc=N nr=N unf=B`. The digest is printed exactly as the ledger's
`Digest` string (`owner=second h=1 {first/0=live:point}`), in which each
entry is `offerer/id=status:lock`. A crash right after a
`persist` line, with no `send` lines between, is a crash between the
persist and the send: the bridge applies the write and drops the step's
messages.

`traces/` holds the honest cases recorded with `TRACE_RUNS=5` and
`TRACE_SEED=2`, the same `p check` command `check.sh` runs to record,
and recorded a second time with the same result. Seed 1, the default,
gave traces whose reconnections never reach `ResendRevocation`, which
the bridge requires; seeds 2 to 5 each reach every plan, and 2 was kept.
The three trace lines of the `check.sh` output above are from its seed 1
recording, which was replaced by the seed 2 one.

## The replay bridge

`chanfsm/pmodel_bridge_test.go` (`TestPModelBridge`) replays every trace
in `traces/` into the Go state machine of [../chanfsm/](../chanfsm/). The
model and the machine were written separately from the same spec, so the
bridge checks each against the other. Each node of each run becomes a
`chanfsm` machine driven by the package's test driver, and each `in` line
of that node is applied to it in order: a command, a received message, or
a cut or a crash, which are replayed alike, as `Restart` from the node's
disk and then `Connect`, since the machine has no event for a lost
connection. What the machine emits for the input is printed in
the trace format and compared with the node's `out` lines for that input:
the refusal or failure by error identity (`errors.Is` against the named
error; a failure's reason text is not compared), each persisted record in
full, each message with its fields and digest, in order, and the
reconnection plan. The plan is not an effect of the machine, so the
bridge computes it from the same `Restored` and message with
`Restored.Reestablish`, which is a pure function. Signatures are the
test fake of `chanfsm/helpers_test.go`: a received `ok=1` carries the
peer's fake signature and `ok=0` another key's, and a sent `cs` prints
`ok=1` only if the machine's sealed signature verifies. The first
difference fails the test with the trace, the line number and both
sides. A line the parser does not know is an error, an empty trace
directory or a trace file with no node lines fails the test, and the test
requires every plan of the reconnection table to appear.

Three differences are by design, and the bridge maps each explicitly.

| Model | Machine | Why |
|---|---|---|
| `refuse ErrReestablishing` for a command between a reconnection and the peer's `channel_reestablish` | `Refused` with `chanfsm.ErrNotReestablished` in `Reestablishing` | the ledger has no command on a `Restored`; each side names the refusal itself |
| `fail ErrNotReestablished` for a first message that is not `channel_reestablish` | `FailChannel` with `chanfsm.ErrReestablishFirst` | the same rule under another name; the model's name is the machine's name for the refusal above |
| `persist`, then a crash or cut with no `send` | `Persist` and `Send` from one transition | the model splits the transition so a crash can fall between the write and the send; the bridge keeps the machine's `Persist`, which is on the node's disk when it restarts, and drops its `Send` |

E7 (a `channel_reestablish` that cannot be reconciled) cannot appear in
these traces: the honest cases fail the channel only on a corrupted
signature, and `HonestNeverFails` checks that. The second mapping did not
occur either, since a cut empties both links and each node's first
message after it is its `channel_reestablish`.

One run of `go test ./chanfsm/ -run TestPModelBridge -v` on the traces
recorded above, copied from its log:

```text
tcCorrupt.trace: 5 runs, 575 lines
tcFaults.trace: 5 runs, 2172 lines
tcHonest.trace: 5 runs, 1473 lines
replayed 4220 lines, 2109 inputs, 54 completed turns
plans: map[Await:24 ReplayTurn:9 ResendAnswer:10 ResendRevocation:5 Resume:9]
mapped: map[refuse ErrReestablishing:45]; crash between persist and send: 17
```

No input diverged. A completed turn is counted when a node in `Answered`
takes the turn on `revoke_and_ack`. Set `CHANFSM_PMODEL_TRACES` to a
directory to replay other traces, for example ones recorded with a
different `TRACE_SEED`.
