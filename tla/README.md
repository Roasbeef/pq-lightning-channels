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
statuses; a signature is a record of signer, owner, height, digest, leaf
and the turn's updates. The ECC and PQC halves are one boolean, `ok`,
which `env` can clear. The ghost variables `sent`, `revokedBelow` and
`acceptedOK` record every released signature, every revocation and every
accepted commitment, for the properties.

## Properties

| Property | Spec | Kind |
|---|---|---|
| `OneInFlight` | P1 | invariant |
| `Agreement` | P2 | invariant |
| `BothHalves` | P3 | invariant |
| `NoLeafReuse`, `CounterPersisted` | P4 | invariant |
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
| `MutSignBeforePersist` | S2: the signature is released and the counter written in a later step | a crash in between, then a new turn, signs a different commitment with the same leaf |
| `MutReplayNewUpdates` | E3, E8: a holder whose `commitment_signed` the peer never received abandons the turn and builds a new one | two different signatures for the same owner and height |
| `MutNoTurnBit` | E2, E6: `turn_unfinished` is ignored | both nodes hold the turn after reconnection |
| `MutRevokeBeforeVerify` | C7: the PQC half is not checked | a node revokes after accepting a corrupted signature |
| `MutNoYield` | N2: an idle holder never answers `update_noop` | a node that wants the turn never gets it |

The TLC summary lines of the final run of `check.sh` on 2026-12-07, copied
from its output:

```text
== Safety (161s)
Model checking completed. No error has been found.
44551033 states generated, 16515010 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 90.
PASS: Safety
== Faults (1s)
Model checking completed. No error has been found.
277819 states generated, 85486 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 55.
PASS: Faults
== Liveness (6s)
Model checking completed. No error has been found.
131017 states generated, 42553 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 49.
PASS: Liveness
== Witness (1s)
Error: Invariant NoRemovalAfterFault is violated.
3205 states generated, 1212 distinct states found, 126 states left on queue.
The depth of the complete state graph search is 23.
PASS: Witness refuted (NoRemovalAfterFault)
== MutOutOfTurnSig (0s)
Error: Invariant OneInFlight is violated.
174 states generated, 112 distinct states found, 19 states left on queue.
The depth of the complete state graph search is 11.
PASS: MutOutOfTurnSig refuted (OneInFlight)
== MutSignBeforePersist (1s)
Error: Invariant NoLeafReuse is violated.
1407 states generated, 654 distinct states found, 174 states left on queue.
The depth of the complete state graph search is 16.
PASS: MutSignBeforePersist refuted (NoLeafReuse)
== MutReplayNewUpdates (1s)
Error: Invariant ExactReplay is violated.
719 states generated, 358 distinct states found, 91 states left on queue.
The depth of the complete state graph search is 16.
PASS: MutReplayNewUpdates refuted (ExactReplay)
== MutNoTurnBit (1s)
Error: Invariant TurnExclusive is violated.
1242 states generated, 567 distinct states found, 151 states left on queue.
The depth of the complete state graph search is 17.
PASS: MutNoTurnBit refuted (TurnExclusive)
== MutRevokeBeforeVerify (1s)
Error: Invariant BothHalves is violated.
362 states generated, 222 distinct states found, 69 states left on queue.
The depth of the complete state graph search is 14.
PASS: MutRevokeBeforeVerify refuted (BothHalves)
== MutNoYield (1s)
Error: Temporal properties were violated.
5417 states generated, 1945 distinct states found, 0 states left on queue.
PASS: MutNoYield refuted (TurnLiveness)
exit 0
```

The good configurations' state counts are the same on every run. The depth
TLC reports for `Safety` was 90 on one run and 91 on another, and the
mutants' counts change from run to run, since TLC stops at the first
violation its parallel workers find. The Safety run took 161 seconds in
this run and up to about four minutes in others on this machine; the rest take seconds each.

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
