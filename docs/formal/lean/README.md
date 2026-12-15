# Lean: the leaf-reuse rule and the ledger

This directory is a Lean 4 project (`leanprover/lean4:v4.36.0`, no Mathlib, no
other dependency) with two things in it. `PqChannels/Leaf` holds two small
models of the one rule a stateful hash-based key needs, that a one-time leaf
never signs two different digests, each with a theorem over every trace and a
mutant that breaks. `PqChannels/Ledger` holds a hand-written model of the Go
package [`ledger`](../../../ledger), with invariants proved for every state one
node can reach, and `PqChannels/Vectors` checks that model against calls
recorded from the Go code.

Nothing here proves the channel type secure. The theorems are about models
written by hand from the Go source. The leaf models are not connected to the Go
code by anything but the comparison in this file. The ledger model is connected
to the Go code by a differential check on 2137 recorded calls, which is
evidence that the model was transcribed correctly and not a proof. No theorem
is about two nodes at once, about a signature scheme, or about SHRINCS.

## Running it

`make lean` from the repository root regenerates the recorded calls in memory,
fails if the committed file differs, and then runs `lake build`. It is not part
of `make check`. `make lean-vectors` rewrites the recorded calls and is run on
purpose, when the ledger or the generator changed.

Run on 2026-12-12 with Lake 5.0.0 and Lean 4.36.0 on arm64 macOS, after
deleting `.lake`, once adds carried a lock kind: `make lean` exited 0 and its last line was
`Build completed successfully (30 jobs).` The build printed no warning. A
search of the sources for `sorry`, `admit` and `axiom` finds none.

Run again on 2026-12-14 on the same toolchain, with `Bounds.lean` added, on a
`.lake` directory that held the build of the files before it: `make lean`
exited 0 and its last line was `Build completed successfully (32 jobs).`

Run again on 2026-12-14, on the branch that gave the Go ledger amounts, after
`make lean-vectors` rewrote the recorded calls and on a fresh `.lake`
directory: `make lean` exited 0 in 15 seconds and its last line was `Build
completed successfully (32 jobs).`

## Files

| File | What it holds |
|---|---|
| `PqChannels/Leaf/Counter.lean` | The counter model: a next-leaf counter in memory and a reserved counter on disk. The step relation, the dependently typed `Signer`, the trace theorem and the mutant. |
| `PqChannels/Leaf/Record.lean` | The record model, which is what the Go code does: no counter, an in-flight record written before the signature is released. The trace theorem and the mutant. |
| `PqChannels/Ledger/Types.lean` | The ledger's types. |
| `PqChannels/Ledger/Model.lean` | The ledger's methods, `Restore`, `Reestablish`, and `exec`, which runs one input. `Reachable`. |
| `PqChannels/Ledger/Table.lean` | What a turn's checked updates do to a table (`Valid`, `Shape`). |
| `PqChannels/Ledger/Trans.lean` | `Trans`, the list of every successful transition, and `exec_trans`: the methods take no other. |
| `PqChannels/Ledger/Invariants.lean` | The invariant `WF` and its corollaries. |
| `PqChannels/Ledger/Properties.lean` | Properties of steps and traces, including the ledger-level leaf-reuse theorem. |
| `PqChannels/Ledger/Amounts.lean` | An accounting of balances that the Go ledger does not have. |
| `PqChannels/Ledger/Bounds.lean` | BOLT 2's bound on what a node offers, as a layer over the ledger's steps, and the theorems that with it no balance is negative and the total is conserved. |
| `PqChannels/Vectors/Case.lean`, `Check.lean` | The differential check. |
| `PqChannels/Vectors/Data.lean` | The recorded calls. Generated, do not edit. |
| `PqChannels/Axioms.lean` | The axiom audit. |
| `gen/main.go` | The Go program that records the calls. |

## Part one: leaf reuse

### The counter model

`Counter.lean` models the textbook discipline for a stateful key. The state is
the next unused leaf, held in memory, a counter on disk, and the log of
signatures released. There are three steps, in any order: write a counter that
is not below the one on disk, sign a digest with the next leaf, and crash,
which sets the memory counter to the disk counter. The model has one switch,
`guarded`. With it on, a signature needs the disk counter to be above its leaf
first. With it off, that one condition is dropped and nothing else changes.

The type `Sig D leaf` is a signature indexed by its leaf, and `Signer D` is the
state with three proofs as fields: the counter is above every leaf issued
(`fresh`), the disk counter is not below the memory counter (`reserved`), and
no two log entries share a leaf (`once`). A `Signer` value with a reused leaf
cannot be built. Its `sign` takes the proof that the leaf is reserved as an
argument, and its `crash` is where `reserved` is used: the disk counter is
above every leaf issued only because no leaf was issued before the disk covered
it. Without that field `crash` does not type check.

| Theorem | Statement |
|---|---|
| `reach_lifts` | Every state the guarded model reaches is the erasure of a `Signer`. |
| `no_leaf_reuse` | In every trace of persist, sign and crash steps of the guarded model, no leaf signs two different digests. |
| `leaf_used_once` | In the guarded model a leaf is used at most once, for any digest. |
| `sign_first_reuses` | With the guard off, the trace sign, crash, sign uses leaf 0 for two digests. |
| `guarded_signs` | The guarded model does sign: it reaches a state with leaves 0 and 1 used. |

### The record model

The Go code has no counter, so `Record.lean` models what it has. A node holds,
in memory and on disk, the peer's current commitment number and at most one
in-flight record: the number and digest of the commitment it signed and holds
no revocation for. The steps are `prepare` (build the record in memory),
`persist` (write memory to disk), `release` (sign and send, which may repeat
for a retransmission), `revoke` (the peer's number advances and the record is
dropped) and `crash` (memory is rebuilt from disk). The switch `guarded`
requires a release to find the same record on disk.

| Theorem | Statement |
|---|---|
| `no_leaf_reuse_record` | In every trace of the five steps of the guarded model, in any order, no commitment number is signed with two different digests. |
| `guarded_turn` | The guarded model does release: prepare, persist, release, crash, release again, revoke is a trace of it. |
| `release_first_reuses` | With the guard off, the trace prepare, release, crash, prepare, release signs commitment 1 with two digests. This is the trace the TLA+ mutant `MutSignBeforePersist` finds. |

Both theorems assume what the spec assumes: a completed write is never lost. A
disk that is rolled back, or a key restored from a backup, is outside both
models.

### The models against the Go signer, rule by rule

The first table is the counter model. Almost every rule differs, which is why
the record model exists.

| Counter model | Go code | Difference |
|---|---|---|
| The state holds a next-leaf counter in memory and a counter on disk. | `pqsig.Signer` holds a private key and a depth. Its doc comment says it holds no counter. `chansig`'s `pqcSigner` adds a mode and a flag. | The Go signer has no state. The leaf index is the `height` argument, which the caller chooses. |
| `sign` needs the disk counter to be above the leaf. | `pqsig.Signer.Sign` checks only `height > MaxHeight`. | Nothing in `pqsig`, `chansig` or `chanfsm.Seal` reads the disk. The rule is a contract on the driver (see the next table). |
| Every `sign` uses a new leaf. A leaf is used once. | A retransmission calls `Sign` again with the same height and digest. | The Go code uses a leaf many times for one digest. The counter model forbids that; the record model allows it. |
| `crash` moves the counter to the disk counter and so skips every reserved leaf. | After a restart the node signs the same commitment number again, or the next one. | The Go code cannot skip a leaf, because the leaf index is the commitment number. |
| `persist` writes any counter not below the disk's, so it can reserve many leaves. | The write is the node's whole persisted state, with at most one in-flight commitment. | The Go code reserves nothing ahead. |
| Leaves are the natural numbers. | A tree of depth d has leaves 0 to 2^d - 1. Past the last one `Sign` returns `ErrHeightOutOfRange`, and `pqcSigner` signs statelessly if `allowStateless` is set. | The end of the tree and stateless signatures are not modelled. A stateless signature uses no leaf. |

The second table is the record model.

| Record model | Go code | Difference |
|---|---|---|
| `prepare` needs no record in memory and builds one for the peer's number plus one. | `Ledger.Sign` in Building, and `receiveSig` in Following, build `InFlight` at `remote.Height + 1`. Neither phase holds an in-flight record. | None found. |
| `persist` copies memory to disk, at any time. | `Step.Persist` is the whole persisted state. `chanfsm` emits `Persist` before `Send`, and the driver writes. A write happens only when a step asks for one. | The model allows more writes than the Go code makes. |
| `release` needs the same record in memory and on disk. | `chanfsm.Seal` calls `Signer.SignCommitment(height, digest)` for each `commitment_signed` of a `Send`. | The Go code does not check the disk at this point. The condition is the driver's duty, stated in the comments on `Seal` and `Persist`. Only the simulation's test signer (`simSigner` in `chanfsm/dst_sig_test.go`) checks it. That the height and digest passed are the in-flight record of the state just written is proved for the ledger model below (`released_is_pending`, `persist_discipline`). |
| `release` logs the number and the digest. | The leaf signs `chanfsm.DigestMessages(digest).FundingHybrid`, a tagged SHA-256 of the ledger's digest string, which names the height. | The model's digest is the ledger's. The signed bytes are a function of that digest, so one digest per height gives one message per leaf. Hashing is not modelled. |
| `revoke` needs a record in memory, and checks nothing else. | `receiveRevocation` also needs the revoked height to be the peer's current one, and its result is persisted. | The model is looser. |
| `crash` copies disk to memory. | A driver discards the machine and calls `Restart` with its disk after a crash, a lost connection or a failed write. `Reestablish` then resumes the persisted phase or fails the channel. | The Go code can also stop (rule E7). The model has no failed state. |
| Any step may follow any other. | The driver finishes each transition's write before its send and before the next event. | The model is looser, for example it allows a `prepare` before the write of a `revoke`. |
| The run starts with no signature released. | Leaf 0 signs commitment 0 during funding, outside the ledger. | Funding is not modelled. Every number the model signs is at least 1. |
| One node, one key, one thread. | `pqsig.Signer` must not be used from two goroutines, and one key belongs to one channel. | Concurrency and key sharing are not modelled. |
| A released signature is never forgotten. | After the revocation the in-flight record is gone from disk. | Same in both: what prevents a second signature at that number is that the peer's number has moved past it, which is the first half of the invariant `Covers`. |

The first row of the counter table is the main finding of the comparison, and
it is not new: `pqsig`'s package comment says the package cannot enforce the
rule. What keeps it in the Go tree is the ledger's rule S2 and the driver's
ordering of write and send, and the only code that checks the ordering at the
moment of signing is test code.

## Part two: the ledger

`Types.lean` and `Model.lean` follow `ledger/types.go`, `turn.go`,
`messages.go`, `ledger.go` and `restore.go` declaration by declaration, and
each Lean definition names the Go one it stands for. `Ledger.exec` runs one
input: a local command, a peer message, or a restart from disk followed by the
peer's `channel_reestablish`. `Reachable` is every state `exec` reaches from
`New`, for either node, under any sequence of inputs. The peer is not assumed
honest: its messages are arbitrary values, and after a rejected message the run
may go on, which the Go contract forbids, so the model reaches more states than
a real node.

### What is proved

Every theorem is about one node. "Reachable" means reachable in the Lean model.

| Theorem | Statement | Spec |
|---|---|---|
| `exec_trans` | Every successful `exec` is one of the twelve transitions `Trans` lists. | |
| `wf_reachable` | The invariant `WF` holds in every reachable state: in each phase, how the node's commitment, its record of the peer's, the in-flight commitment and the turn's updates relate. | |
| `heights` | The in-flight commitment is at the peer's height plus one. The two current heights are equal, except that the peer's is one ahead in Revoked and the node's is one ahead in Answered. | P1, one node |
| `views_agree` | In HoldIdle, Building, Signed, WaitIdle and Following the node's commitment and its record of the peer's are the same commitment. | P2, one node only |
| `no_settle_and_fail` | In no reachable state is an HTLC fulfilled in one of the node's two commitments and failed in the other. | |
| `statuses_monotone` | Along any run from a reachable state, in each of the node's two commitments, a status only moves from absent to live to fulfilled or failed, and heights never fall. | |
| `ended_is_final` | An HTLC that is fulfilled or failed in a commitment has the same status there in every later state. | |
| `persist_discipline` | A step writes exactly the new persisted state, or writes nothing and leaves the persisted state unchanged. | `PersistDiscipline` |
| `both_halves` | A step that changes the node's own commitment is the receipt of a `commitment_signed` with `verified` set, for the next height, over the digest the node computes. | P3, one node |
| `ledger_no_leaf_reuse` | Over every run, no two `commitment_signed` messages the node sends, retransmissions included, carry the same commitment number and different digests. | P4, and the digest part of P5 |

Within one commitment "both settled and failed" cannot be written at all: a
table gives each HTLC one status. The content of the two theorems about it is
across the node's two commitments and across time.

`ledger_no_leaf_reuse` treats a step as atomic: the write and the send of one
`Step` happen together, and a restart sees every earlier write. The record
model of part one is what covers a crash between the write and the send. The
two are joined by argument, not by a refinement proof: `released_is_pending`
says a step releases only its new state's in-flight record, and
`persist_discipline` says that state is what the step writes.

### Not proved

P2 between the two nodes, P6 (one holder), P7 (liveness) and P8 (honest runs
do not fail) are about two nodes or about progress, and are not stated in this
package. Since 2026-12-14 they are proved in the chain package's
`PqChain.Pair` ([Two nodes](../chain/README.md#two-nodes)), which imports this
model and puts two of its ledgers side by side over a network: `agreement`,
`one_holder` and `never_fails` over every behaviour, and `liveness` under the
named fairness hypothesis `Fair`. No step there corrupts a message, so P8 is
about honest nodes only. P9 (forwarding) is stated nowhere: the spec leaves
forwarding out of the turn protocol. The TLA+ and P models check P1 to P8 on
bounded instances. The part of P5 that says a replayed turn carries the same
updates is not proved. Nothing is proved about `chanfsm`, the driver,
`chansig` or `pqsig`.

### Amounts

The spec leaves amounts out ([document 1, section
11](../../spec/01-turn-protocol.md#11-not-specified-here), with the list in
[appendix B, section
3](../../spec/appendix-open.md#3-not-specified-by-the-turn-protocol)). Two
files add them to the model, beside the ledger model, which holds none.
Since 2026-12-14 the Go ledger carries an amount on each add and applies the
same bound, and the differential check replays its calls against `execA`
(below).

`Amounts.lean` fixes one accounting of a table, given an amount per HTLC in
millisatoshis and two opening balances: a live HTLC is taken from its offerer
and locked, a fulfilled one is paid to the other party, a failed one returns.

`Bounds.lean` adds the rules of BOLT 2 that bound an `update_add_htlc`, as a
layer over the ledger's steps: `Ledger.execA` runs the ledger's step and
refuses it when an add the node sends or receives fails `offerOk`, and
`ReachableA` is the states reachable that way. A node checks the add against
the table the turn's updates so far give over its own commitment, which is
the table both commitments hold when the turn ends. Each value of the bound
is a field of `Limits`, a named parameter, because the spec does not give
it:

| BOLT 2 rule | In `offerOk` | What this channel type's spec says |
|---|---|---|
| `amount_msat` is greater than 0 | `0 < amt` | Nothing |
| `amount_msat` is at least the receiver's `htlc_minimum_msat` | `Limits.minimum` | Nothing |
| The sender can pay the amount at the current fee rate and keep `channel_reserve_satoshis` | `Limits.reserve`, with a fee of 0 | Nothing on the reserve. CT5 and MO5 set `feerate_per_kw` to 0, and CT9 pays the anchor from trimmed amounts, so an offer has no fee or anchor cost |
| At most `max_accepted_htlcs` of the sender's HTLCs are live | `Limits.maxAccepted` | MO6 and MO8: at most 114; the value is open point 6 |
| The sender's live HTLCs add up to at most `max_htlc_value_in_flight_msat` | `Limits.maxInFlight` | Nothing |

The dust limit bounds no offer: an HTLC below it is trimmed (CT4), not
refused. The BOLT 2 rules in this table are recalled; the spec's own sources
table says BOLT 2 was not read for it.

| Theorem | Statement |
|---|---|
| `conservation` | For every table, reachable or not, the two balances and the locked value add up to the two opening balances. |
| `negative_balance_reachable` | Under the ledger's rules alone there is a reachable state in which a balance is negative: with an opening balance of 0 and HTLCs worth 1, the lesser node adds, signs and receives the revocation, and its balance in the peer's commitment is -1. This is the mutant of `Bounds.lean` with the bound removed. |
| `ReachableA.reachable` | Every state reachable with the bound is reachable by the ledger alone, so every theorem about `Reachable` holds of it. |
| `balance_snoc` | An add that passes the ledger's checks leaves the other party's balance as it was, and a fulfill or a fail lowers neither balance. |
| `nonneg_reachableA` | **No balance is negative** in the node's commitment, its record of the peer's or its in-flight commitment, in every state reachable with the bound. |
| `conserved_reachableA` | **The total is conserved** in those three commitments: the two balances, as natural numbers, and the locked value add up to the opening balances. |
| `refuses_negative`, `refuses_negative_received` | The first step of the run of `negative_balance_reachable` is refused by the bound, sent or received, with no reserve and no minimum. |
| `accepts_add`, `refuses_zero`, `refuses_below_minimum`, `refuses_reserve`, `refuses_count`, `refuses_in_flight` | Each test of `offerOk` refuses an add that the other tests accept. |

The proof follows the ledger's own invariant: `WF` says the turn's updates
passed the ledger's checks (`Valid`), so a fulfill or a fail names an entry
that is live, which is why neither lowers a balance. The bound is a layer
and not part of `Ledger.exec`, so every theorem about the ledger model is
unchanged.

**In the Go ledger.** Since 2026-12-14 package `ledger` applies the bound in
`Add` and in `receiveUpdate`, after the protocol's own checks, as `execA`
applies it after `exec`. `Funding` holds the two opening balances, each
table entry holds its amount, and `Limits` has the four fields of the Lean
`Limits`, each per party, taken as configuration with no value chosen.
`offerOK` states each test on the table before the add, which an add
changes only by one live entry of its amount, reads the sender's balance
through `Funding.Balance` rather than the sums `paid` and `out`, which wrap
after 2^64 millisatoshis of settlement, and compares without forming a
sum, since the peer chooses the amount. A refused local add is a
`*Refusal` and a refused received one a `*Violation`, both with
`ErrCannotAfford`, which is `AmtErr.cannotAfford` here. The differential
check below replays the Go calls against `execA` and compares Go's
`Funding.Balance` with `Funding.balance` for each commitment of each
successful call. The Go arithmetic is in `uint64` and assumes the two
opening balances sum to less than 2^64; `New` does not check it.

### Where the model differs from the Go code

| Go | Lean | Effect |
|---|---|---|
| `Table` is a map from `HtlcKey` to a status, a lock kind and an amount that never stores `Absent`. | Two lists of statuses and two lists of lock kinds, one of each per offerer, indexed by id. A write past the end pads a status list with absent entries and a lock list with `hash`, the Go zero value. | The same finite maps, in another representation. `NextID` counts keys in Go and non-absent entries in Lean. `Keys`, `Len`, `Equal` and `String` are not modelled. |
| `LockKind` is a `uint8`; the ledger does not check it, so a value past `PointLock` would be written into the digest. | Two constructors, `hash` and `point`. | An unknown lock kind cannot be written. No rule reads the lock kind in either. |
| Heights and ids are `uint64`. | Natural numbers. | Overflow is not modelled. |
| `Digest` is a string naming the owner, the height and each held HTLC in node id order, with its status, lock kind and amount. | A structure with the same facts but the amounts: the statuses and the lock kinds of each node are separate lists. | The generator parses the string into the structure and drops the amounts, so a fault in the string's format, or a wrong amount in it, would not be seen. |
| An add carries its amount, and each table entry keeps it. `Funding` holds the opening balances; amounts are `uint64`. | The ledger model has no amounts. `execA` takes a `Funding` whose `amt` gives every key's amount, fixed for the run, and natural numbers. | The recorded calls give every add of a key the same amount, and the generator checks every recorded ledger against the `Funding` it writes. Overflow is not modelled. |
| A failed call returns the unchanged receiver and an error with a command name or the message. | A failed call returns the kind (refusal or violation) and the reason. | The unchanged receiver is implicit. Error text is not modelled. |
| `UpdateKind` is a `uint8`; a received update of an unknown kind is `ErrOutOfTurn`. | Three constructors. | An unknown kind cannot be written. |
| `Restored.Reestablish` is called on the disk. | `Op.reconnect` calls it on `restore` of the ledger. | Equal when every write was carried out (`persist_discipline`). |
| Slices are cloned to avoid aliasing. | Values. | Aliasing is not modelled. |

### The differential check

`gen/main.go` runs two Go ledgers against each other from a fixed seed, 36
channels of 60 actions. Half of the actions deliver a message in flight, one
`commitment_signed` in sixteen with its `Verified` bit cleared. The rest are
local commands, restarts of both nodes, and three kinds of probe that are
recorded and not installed: a message the peer should not send now, an add
with the id the receiver expects, and a `channel_reestablish` with arbitrary
counters. Each call is recorded as the node's `Limits` and `Funding`, the
ledger before, the input, the result and, for a success, Go's balances of the
next ledger's commitments. `Check.lean` runs `execA` on each and requires the
same error, or the same next ledger, the same messages, a write exactly when
Go wrote and the same balances; it also checks the number of calls the bound
refused. The generator itself checks that what Go wrote is the next ledger's
persisted state.

Each channel draws its opening balances and limits, and an amount for each id
each node may offer: mostly 1 to 5,000 millisatoshis, one in sixteen 0, one
in sixteen 1 to 1,000 and one in sixteen 10,000 to 30,000. Two channels in
three are roomy (balances of 500,000 to 1,000,000 and room for 30 to 483
HTLCs), so runs reach deep into the protocol; one in three is tight
(balances up to 20,000, a minimum up to 1,000, a reserve up to 3,000, one to
five HTLCs), so the bound refuses adds. Every add of an id carries that
id's amount, because the Lean `Funding.amt` is a function of the key; the
generator panics if any recorded ledger holds another.

The counts are the generator's own output, from the run that wrote the
committed file:

```text
add                ok  101  error  165  unaffordable   84
fulfill            ok   13  error  157  unaffordable    0
fail               ok   15  error  167  unaffordable    0
sign               ok   55  error  245  unaffordable    0
request            ok   89  error   92  unaffordable    0
receive            ok  473  error    6  unaffordable    0
reconnect          ok  180  error    0  unaffordable    0
strange receive    ok   75  error  198  unaffordable   44
strange reconnect  ok   12  error   94  unaffordable    0
all                ok 1013  total 2137
plan Resume             142
plan Await               27
plan ReplayTurn           8
plan ResendRevocation     4
plan ResendAnswer        11
```

Adds draw their lock kind evenly from hash and point, and the strange
updates draw one too. The model agreed with all 2137 on the run after
amounts were added; the "unaffordable" column counts the calls refused with
`ErrCannotAfford`, 128 in all. No disagreement was found, so
the check has found no bug in either side. What it does not cover: tables with
a gap in their ids, which no run produces; heights above the few a 60 action
run reaches; and any input the generator's distribution does not draw.

### Checks that the checks bite

Each of these was done on a scratch copy of this directory, one change at a
time, with `lake build PqChannels.Vectors.Check` and then
`lake build PqChannels.Ledger.Amounts`, which builds every proof. The rows
after the line were done on 2026-12-14 with `lake build
PqChannels.Ledger.Bounds`.

| Change | Differential check | Proofs |
|---|---|---|
| `removable` ignores an earlier removal in the turn | fails | fail in `removable_ok` |
| `checkSig` accepts an unverified signature | fails | fail in `checkSig_ok` |
| `reestablish`: `has` is off by one with a record in flight | fails | fail in `reestablish_ok` |
| `sign` signs the peer's height plus two | fails | fail in `exec_trans` |
| the digest names the owner the wrong way round | fails | pass |
| a restart from HolderSigned resumes in Building | fails | fail in `reestablish_ok` |
| `add` takes the id after the next | fails | fail in `exec_trans` |
| one recorded result altered | fails | pass |
| a revocation for any height is accepted | fails | fail in `exec_trans` |
| `receiveUpdate` does not check the id of an add | fails | fail in `exec_takeUpdate` |
| an add's lock kind is dropped: `apply1` writes `hash` | fails | pass |
| `offerOk` drops the test that the amount is positive | not run | fail in `refuses_zero` |
| `offerOk` drops the minimum | not run | fail in `refuses_below_minimum` |
| `offerOk` drops the reserve | not run | fail in `nonneg_snoc`, `refuses_negative`, `refuses_negative_received`, `refuses_reserve` |
| `offerOk` drops the count of live HTLCs | not run | fail in `refuses_count` |
| `offerOk` drops the value in flight | not run | fail in `refuses_in_flight` |
| `Case.pass` runs `exec` in place of `execA` | fails | not run |

The rows below change the Go ledger and not the model: on 2026-12-14 each
change was made in `ledger/amounts.go`, the calls were regenerated into a
scratch copy of this directory, and `lake build PqChannels.Vectors.Check`
was run there.

| Change to Go | Differential check |
|---|---|
| `offerOK` drops the test that the amount is positive | fails |
| `offerOK` drops the minimum | fails |
| `offerOK` drops the reserve | fails |
| `offerOK` drops the count of live HTLCs | fails |
| `offerOK` drops the value in flight | fails |
| `Funding.Balance` credits a party with its own fulfilled HTLCs in place of the other party's | fails |

The lemmas named are those under `exec_trans` in `Trans.lean`, where the
model's methods are tied to the list of transitions. A proof that fails after a
change shows the proof depends on the rule. It does not show the property is
false without the rule; no counterexample was built for these. The digest change and the lock change pass the proofs because no theorem
depends on what a digest contains or on a lock kind. For part one the two mutant theorems are the negative
checks, and they do exhibit the reuse. Replacing one proof with `sorry` makes
`Axioms.lean` fail the build, and appending a line to `Data.lean` makes
`make lean` stop with the message that the file is stale.

## Axioms

`Axioms.lean` prints the axioms of every theorem named above and fails the
build if the list changes. Each depends only on some of `propext`, `Quot.sound`
and `Classical.choice`, the three axioms of Lean's own logic, which `simp` and
`omega` use. There is no `sorry` and no added axiom.
