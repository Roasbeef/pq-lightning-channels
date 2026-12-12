# TLA+ model of the turn protocol

`TurnProtocol.tla` is the turn-taking update protocol of
[docs/spec/01-turn-protocol.md](../docs/spec/01-turn-protocol.md), written in
PlusCal (the algorithm is in the comment block) and translated to TLA+ in
the same file. The spec's rule map says which part of the model implements
each rule. The model checks a small bounded instance exhaustively. That is
evidence about the rules, not a proof that they are safe.

## Running it

```sh
make tla            # or: bash tla/check.sh
```

`check.sh` first re-translates the PlusCal into a temporary copy and fails
if the translation in the file is stale. Then it runs TLC on every
configuration. The three good configurations must finish with no error.
The witness and the six mutants must each be refuted with the exact
violation named on the first line of their `.cfg` file. Anything else makes
the script exit non-zero.

Tools: TLC 2.19 from `tla2tools.jar` (TLA+ release v1.7.4, at
`~/.local/share/tlaplus/tla2tools.jar`; override with `TLA2TOOLS`) and a
Java of version 11 or newer (`JAVA`; the script tries Homebrew's openjdk
first). The system Java on the development machine is 1.8, which is too
old. The runs below used OpenJDK 27.0.1.1 with 16 TLC workers.

To translate by hand after editing the algorithm:

```sh
java -cp ~/.local/share/tlaplus/tla2tools.jar pcal.trans -nocfg TurnProtocol.tla
```

## What is modelled

Two nodes, A (the lesser node id) and B, each with a volatile state and a
persisted state, joined by two in-order message queues. Processes:

| Process | Fair | Does |
|---|---|---|
| `proto` (one per node) | weakly | receives messages, signs in its own turn, sends `update_noop` when it wants the turn |
| `user` (one per node) | no | adds and removes HTLCs in its turn, and comes to want the turn |
| `env` | no | cuts the connection, crashes a node, corrupts a `commitment_signed` in flight |
| `link` | weakly | reconnects: both nodes rebuild from disk and apply the reconnection table |

An HTLC or a PTLC is a key with an entry, a status and a lock kind; a
commitment is a height and a table of entries; a signature is a record of signer, owner, height, digest and
the turn's updates. The signer's leaf is the height, so the model keeps no
leaf index of its own. The ECC and PQC halves are one boolean, `ok`,
which `env` can clear. Each add draws its lock kind from the constant
`LockKinds`. No guard or rule reads it: it is in the table, so in the
digest, so two commitments that differ only in a lock kind are different
commitments. The ghost variables `sent`, `revokedBelow` and
`acceptedOK` record every released signature, every revocation and every
accepted commitment, for the properties.

## Properties

| Property | Spec | Kind |
|---|---|---|
| `OneInFlight` | P1 | invariant |
| `Agreement` | P2 | invariant |
| `BothHalves` | P3 | invariant |
| `NoLeafReuse` | P4: no node signs one commitment number, and so one leaf, with two digests. `ExactReplay` implies it | invariant |
| `ExactReplay` | P5 | invariant |
| `TurnExclusive` | P6 | invariant |
| `TurnLiveness` and TLC's deadlock check | P7 | temporal, `wants[n] ~> (Holder(n) \/ failed)` |
| `HonestNeverFails` | P8 | invariant |
| `PersistDiscipline` | the model's own check that disk is the projection of state | invariant |
| `NoRemovalAfterFault` | none: a witness that must be violated | invariant |

## Configurations, bounds and results

`MaxId` is the number of HTLC ids each node may offer, `LockKinds` the
lock kinds an add may carry, `MaxFaults` the number of cuts plus crashes in
a behaviour, and `MaxCorrupt` the number of corrupted signatures.

| Configuration | MaxId | LockKinds | MaxFaults | MaxCorrupt | Checks | Expected |
|---|---:|---|---:|---:|---|---|
| `Safety.cfg` | 2 | hash | 1 | 0 | all invariants, deadlock | holds |
| `Faults.cfg` | 1 | hash, point | 6 | 1 | all invariants, deadlock | holds |
| `Liveness.cfg` | 1 | hash, point | 3 | 1 | `TurnLiveness`, `TurnExclusive`, `HonestNeverFails`, deadlock | holds |
| `Witness.cfg` | 1 | hash, point | 1 | 0 | `NoRemovalAfterFault` | violated |
| `MutOutOfTurnSig.cfg` | 1 | hash, point | 0 | 0 | `OneInFlight` | violated |
| `MutSignBeforePersist.cfg` | 1 | hash, point | 1 | 0 | `NoLeafReuse` | violated |
| `MutReplayNewUpdates.cfg` | 1 | hash, point | 1 | 0 | `ExactReplay` | violated |
| `MutNoTurnBit.cfg` | 1 | hash, point | 1 | 0 | `TurnExclusive` | violated |
| `MutRevokeBeforeVerify.cfg` | 1 | hash, point | 0 | 1 | `BothHalves` | violated |
| `MutNoYield.cfg` | 1 | hash, point | 1 | 0 | `TurnLiveness` | violated |

`Safety.cfg` is the one bound the lock kind changed. With both kinds and
two ids per node, an aborted run had found 40,418,293 distinct states
after 23 minutes at depth 46, against 16,515,010 in all for one kind, with
its queue still growing. `Safety.cfg` therefore keeps hash locks only, and
checks exactly the state space it checked before the lock kind was added.
Every other configuration draws both kinds, so tables that mix an HTLC and
a PTLC, including one of each node, are checked with one id per node.

The mutants, each removing one rule:

| Mutant | Rule removed | What TLC finds |
|---|---|---|
| `MutOutOfTurnSig` | C3, C6: a node waiting for `yield` may sign optimistically, and the holder ignores the signature, as PR 867 allows | both nodes hold a signature for a next commitment at once |
| `MutSignBeforePersist` | S2: the signature is released and the in-flight commitment written in a later step | a crash in between, then a new turn, signs the same commitment number, and so the same leaf, with a different digest |
| `MutReplayNewUpdates` | E3, E8: a holder whose `commitment_signed` the peer never received abandons the turn and builds a new one | two different signatures for the same owner and height |
| `MutNoTurnBit` | E2, E6: `turn_unfinished` is ignored | both nodes hold the turn after reconnection |
| `MutRevokeBeforeVerify` | C7: the PQC half is not checked | a node revokes after accepting a corrupted signature |
| `MutNoYield` | N2: an idle holder never answers `update_noop` | a node that wants the turn never gets it |

The TLC summary lines of the run of `check.sh` started at 2026-12-12
20:44 UTC, after adds gained a lock kind, copied from its output. It took
493 seconds and shared the machine with a P model run.

```text
== Safety (369s)
Model checking completed. No error has been found.
44551033 states generated, 16515010 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 90.
PASS: Safety
== Faults (13s)
Model checking completed. No error has been found.
1063332 states generated, 326977 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 56.
PASS: Faults
== Liveness (96s)
Model checking completed. No error has been found.
501333 states generated, 162724 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 49.
PASS: Liveness
== Witness (2s)
Error: Invariant NoRemovalAfterFault is violated.
7622 states generated, 2907 distinct states found, 563 states left on queue.
The depth of the complete state graph search is 19.
PASS: Witness refuted (NoRemovalAfterFault)
== MutOutOfTurnSig (2s)
Error: Invariant OneInFlight is violated.
200 states generated, 126 distinct states found, 25 states left on queue.
The depth of the complete state graph search is 9.
PASS: MutOutOfTurnSig refuted (OneInFlight)
== MutSignBeforePersist (2s)
Error: Invariant NoLeafReuse is violated.
406 states generated, 193 distinct states found, 65 states left on queue.
The depth of the complete state graph search is 8.
PASS: MutSignBeforePersist refuted (NoLeafReuse)
== MutReplayNewUpdates (1s)
Error: Invariant ExactReplay is violated.
882 states generated, 409 distinct states found, 119 states left on queue.
The depth of the complete state graph search is 12.
PASS: MutReplayNewUpdates refuted (ExactReplay)
== MutNoTurnBit (2s)
Error: Invariant TurnExclusive is violated.
1313 states generated, 612 distinct states found, 201 states left on queue.
The depth of the complete state graph search is 14.
PASS: MutNoTurnBit refuted (TurnExclusive)
== MutRevokeBeforeVerify (1s)
Error: Invariant BothHalves is violated.
252 states generated, 149 distinct states found, 26 states left on queue.
The depth of the complete state graph search is 11.
PASS: MutRevokeBeforeVerify refuted (BothHalves)
== MutNoYield (5s)
Error: Temporal properties were violated.
17717 states generated, 6390 distinct states found, 434 states left on queue.
PASS: MutNoYield refuted (TurnLiveness)
exit 0
```

`Safety` has the same counts as before the lock kind, which is expected:
with hash locks only, every table entry has the same lock, and the
behaviours are the old ones. `Faults` grew from 85,486 to 326,977 distinct
states and `Liveness` from 42,553 to 162,724, from the choice of lock kind
on each add. The depth TLC reports for `Safety` was 90 on this run, as on
the run before it. The mutants' counts change from run to run, since TLC
stops at the first violation its parallel workers find.

## Not modelled

- Amounts, fees, dust, reserves and HTLC limits; only ids, statuses and
  lock kinds. No rule checks a fulfill against its lock kind, as no rule
  checks a preimage.
- Mixed lock kinds with two ids per node (`Safety.cfg` uses hash locks
  only; see above).
- Signatures, keys and transactions. The digest is the owner, height and
  table; the two halves are one boolean.
- A malicious peer. The peer is honest; the only bad input is a corrupted
  signature, and receiver checks against other bad messages are pinned by
  the Go unit tests instead.
- More than `MaxId` HTLCs per node, more than the stated faults, and
  liveness with more than one HTLC per node.
- Forwarding (spec P9), shutdown, splicing and data-loss recovery.
- The real wire format: `channel_reestablish` is reduced to its two
  counters and `turn_unfinished`.
- Separate steps for writing and sending. The model writes and queues
  the messages in one step; a crash right after it is covered, because a
  cut empties the queues and so loses the messages. The opposite order,
  sending before writing, is what `MutSignBeforePersist` models.
