# TLA+ model of the turn protocol

`TurnProtocol.tla` is the turn-taking update protocol of
[docs/spec/turn-protocol.md](../docs/spec/turn-protocol.md), written in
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

An HTLC is a key with a status; a commitment is a height and a table of
statuses; a signature is a record of signer, owner, height, digest and
the turn's updates. The signer's leaf is the height, so the model keeps no
leaf index of its own. The ECC and PQC halves are one boolean, `ok`,
which `env` can clear. The ghost variables `sent`, `revokedBelow` and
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

`MaxId` is the number of HTLC ids each node may offer, `MaxFaults` the
number of cuts plus crashes in a behaviour, and `MaxCorrupt` the number of
corrupted signatures.

| Configuration | MaxId | MaxFaults | MaxCorrupt | Checks | Expected |
|---|---:|---:|---:|---|---|
| `Safety.cfg` | 2 | 1 | 0 | all invariants, deadlock | holds |
| `Faults.cfg` | 1 | 6 | 1 | all invariants, deadlock | holds |
| `Liveness.cfg` | 1 | 3 | 1 | `TurnLiveness`, `TurnExclusive`, `HonestNeverFails`, deadlock | holds |
| `Witness.cfg` | 1 | 1 | 0 | `NoRemovalAfterFault` | violated |
| `MutOutOfTurnSig.cfg` | 1 | 0 | 0 | `OneInFlight` | violated |
| `MutSignBeforePersist.cfg` | 1 | 1 | 0 | `NoLeafReuse` | violated |
| `MutReplayNewUpdates.cfg` | 1 | 1 | 0 | `ExactReplay` | violated |
| `MutNoTurnBit.cfg` | 1 | 1 | 0 | `TurnExclusive` | violated |
| `MutRevokeBeforeVerify.cfg` | 1 | 0 | 1 | `BothHalves` | violated |
| `MutNoYield.cfg` | 1 | 1 | 0 | `TurnLiveness` | violated |

The mutants, each removing one rule:

| Mutant | Rule removed | What TLC finds |
|---|---|---|
| `MutOutOfTurnSig` | C3, C6: a node waiting for `yield` may sign optimistically, and the holder ignores the signature, as PR 867 allows | both nodes hold a signature for a next commitment at once |
| `MutSignBeforePersist` | S2: the signature is released and the in-flight commitment written in a later step | a crash in between, then a new turn, signs the same commitment number, and so the same leaf, with a different digest |
| `MutReplayNewUpdates` | E3, E8: a holder whose `commitment_signed` the peer never received abandons the turn and builds a new one | two different signatures for the same owner and height |
| `MutNoTurnBit` | E2, E6: `turn_unfinished` is ignored | both nodes hold the turn after reconnection |
| `MutRevokeBeforeVerify` | C7: the PQC half is not checked | a node revokes after accepting a corrupted signature |
| `MutNoYield` | N2: an idle holder never answers `update_noop` | a node that wants the turn never gets it |

The TLC summary lines of the run of `check.sh` started at 2026-12-08
03:56 UTC, after the separate leaf index was removed from the model,
copied from its output:

```text
== Safety (452s)
Model checking completed. No error has been found.
44551033 states generated, 16515010 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 90.
PASS: Safety
== Faults (2s)
Model checking completed. No error has been found.
277819 states generated, 85486 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 55.
PASS: Faults
== Liveness (5s)
Model checking completed. No error has been found.
131017 states generated, 42553 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 49.
PASS: Liveness
== Witness (1s)
Error: Invariant NoRemovalAfterFault is violated.
2593 states generated, 1020 distinct states found, 95 states left on queue.
The depth of the complete state graph search is 21.
PASS: Witness refuted (NoRemovalAfterFault)
== MutOutOfTurnSig (0s)
Error: Invariant OneInFlight is violated.
167 states generated, 105 distinct states found, 17 states left on queue.
The depth of the complete state graph search is 11.
PASS: MutOutOfTurnSig refuted (OneInFlight)
== MutSignBeforePersist (1s)
Error: Invariant NoLeafReuse is violated.
1800 states generated, 809 distinct states found, 197 states left on queue.
The depth of the complete state graph search is 18.
PASS: MutSignBeforePersist refuted (NoLeafReuse)
== MutReplayNewUpdates (1s)
Error: Invariant ExactReplay is violated.
1450 states generated, 641 distinct states found, 149 states left on queue.
The depth of the complete state graph search is 17.
PASS: MutReplayNewUpdates refuted (ExactReplay)
== MutNoTurnBit (1s)
Error: Invariant TurnExclusive is violated.
1148 states generated, 498 distinct states found, 124 states left on queue.
The depth of the complete state graph search is 16.
PASS: MutNoTurnBit refuted (TurnExclusive)
== MutRevokeBeforeVerify (1s)
Error: Invariant BothHalves is violated.
319 states generated, 198 distinct states found, 60 states left on queue.
The depth of the complete state graph search is 14.
PASS: MutRevokeBeforeVerify refuted (BothHalves)
== MutNoYield (1s)
Error: Temporal properties were violated.
5417 states generated, 1945 distinct states found, 0 states left on queue.
PASS: MutNoYield refuted (TurnLiveness)
exit 0
```

The good configurations' state counts are the same as before the separate
leaf index was removed, which is expected: it always equalled the height of
the next commitment the node signed. The depth TLC reports for `Safety` was
90 on this run and 91 on an earlier one, and the mutants' counts change
from run to run, since TLC stops at the first violation its parallel
workers find. The Safety run took 452 seconds in this run, which shared
the machine with a `make check`; alone it took 161 seconds on an earlier
run and up to about four minutes on others. The rest take seconds each.

## Not modelled

- Amounts, fees, dust, reserves and HTLC limits; only ids and statuses.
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
