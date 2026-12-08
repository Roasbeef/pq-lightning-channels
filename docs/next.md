# Current handoff

Written 2026-12-07 after applying the three owner rulings (step C1b of
the stack handoff), against `main` at `7ac541e`. Stage one is committed
on `main` and pushed to `origin/main`: the spec, the TLA+ model, the
ledger, the agent guide and this handoff. The rulings' changes to the
spec, the model, the ledger and the design draft are committed on `main`
after that and were not pushed when this was written. `git status` and
`git log origin/main..main` are the check; do not assume.

For the state of the other three repositories and the order of work
across them, see [stack-handoff.md](stack-handoff.md).

## Where it is

Stage one of the reference implementation is done: the turn protocol is
specified, modelled in PlusCal and checked with TLC, and implemented as a
Go value model. The owner's rulings of 2026-12-07 are applied: the
funding tree has three leaves, and the commitment number is the leaf
index of `pq_funding_key`, so the spec, the model and the ledger keep no
separate counter.

| Artifact | Path | State |
|---|---|---|
| Spec | [spec/turn-protocol.md](spec/turn-protocol.md) | rules G, U, C, R, N, S, E with identifiers; reconnection table; properties P1 to P9; nine open points settled; rule map |
| TLA+ model | [../tla/](../tla/README.md) | three good configurations hold, one witness and six mutants are refuted |
| Ledger | `ledger/` | one node's state as an immutable value; `Restored` and `Reestablish` with a sealed `SyncPlan` |
| Design draft | [design.md](design.md) | stage one's edits and the three rulings, listed in [log.md](log.md) |

Nothing else exists yet: no state machine, no simulation test, no P
models, no scripts, signatures or transactions.

## What was verified, and how

- `make check` exits 0: gofmt, `go vet`, and
  `go test -race -count=1 -cover ./...` with `ledger` at 96.6% of
  statements (copied from the run after the rulings were applied; it was
  96.7% before, and the cause of the change was not looked into).
- `tla/check.sh` exits 0 after the rulings were applied, with the witness
  and all six mutants refuted. The summary lines are in
  [tla/README.md](../tla/README.md). The good configurations' state counts
  did not change when the counter was removed. The bounds are small: at most two
  HTLC ids per node with one fault, or one id with six faults, and
  liveness with one id and three faults.
- The property harness (`ledger/harness_test.go`) checks, after every step
  of random workloads with cuts, crashes and corrupted signatures, the same
  invariants as the model under the same names, plus that every step
  persists exactly when the persisted state changes. A last phase checks
  turn liveness. A seeded run of 60 workloads of 3,000 steps logged
  "60 runs: 2729 turns, 6845 reconnections, 10 failed on a corrupted
  signature", the same line before and after the rulings. The same seed gives the same transcript
  (`TestHarnessDeterminism`).
- A hand mutation pass over every rejecting check and every persistence
  point in `ledger/` (50 mutants, `go test ./ledger/` against each): 49
  are caught. The survivor removes the local-table half of the removal
  check; it is equivalent in every reachable phase, since a node removes or
  accepts a removal only when its two current commitments are equal. The
  remote-table half is only caught by a test that builds an unreachable
  ledger by hand. This pass was run before the rulings and not rerun
  after; the mutants that touched the counter no longer apply.
- No independent review of this stage has been done.

Neither TLC nor the harness found a bug in the first draft of the rules.
The one design problem found in this stage, that BOLT 2's counters cannot
tell the other node that a turn is unfinished, was found while writing the
spec and is confirmed by `MutNoTurnBit`.

## Rulings, not to be relitigated without new evidence

- An out-of-turn node sends only `update_noop`; it sends updates and signs
  only once it holds the turn. Out-of-turn `commitment_signed` is a
  violation. (Spec section 9, points 2 and 7.)
- No empty turns. (Point 4.)
- No unsolicited `yield`; an idle holder keeps the turn until asked.
  (Point 5, an interim ruling until latency is measured.)
- `channel_reestablish` carries `turn_unfinished`. (Point 6.)
- A node continues from its persisted state after any disconnection, not
  only after a crash (rule E1), as lnd does.
- The in-flight commitment and its digest, and the turn's updates, are
  written in one write before the `commitment_signed` is released (rule
  S2).
- The funding tree has exactly three leaves: P-521 with MuSig2, SHRINCS
  two-of-two, and a combined leaf that needs both. There is no identity
  leaf. The funding keys sign the channel announcement over the revealed
  leaves; pq-lightning-gossip specifies that. (Owner, 2026-12-07; applied
  in [design.md](design.md).)
- The commitment number is the stateful leaf index of `pq_funding_key`:
  leaf n signs the peer's commitment n, and there is no separate counter.
  The property is restated over commitment numbers: no commitment number
  is ever signed with two different messages (P4, `NoLeafReuse`). (Owner,
  2026-12-07; applied in the spec, the model, the ledger and design.md.)

## Open points

- Latency of turn taking, and whether an idle holder should yield
  unasked. Not measured.
- The end of a tree. A `pq_funding_key` tree covers a fixed number of
  commitments, about a million at depth 20 (design.md, "The funding key's
  budget"), after which the channel splices to fresh keys or signs
  statelessly. Nothing in the spec, the model or the ledger bounds the
  commitment number, and no code handles the limit.
- How the leaf index maps to the commitment number after a splice to fresh
  funding keys, since commitment numbers continue across a splice and a
  fresh tree starts at leaf 0 (design.md, open questions).
- When a channel spends through the combined funding leaf rather than the
  ECC or the PQC leaf. The ruling fixes the leaf; its use is not written
  down (design.md, open questions).
- What is left of the receiver-side leaf check: only whether the verifier
  checks that the leaf index inside the PQC half equals the height, which
  depends on the SHRINCS encoding (spec section 11).
- P4 (`NoLeafReuse`) is now implied by P5 (`ExactReplay`) in both the
  model and the harness, since the signer's leaf is the height of the
  commitment it signs. Both are kept, as the rule map names them; a later
  pass may fold P4 into P5.
- Forwarding (P9): the ledger does not yet say which updates are locked in
  on which transition. Under turn taking the non-holder learns that the
  holder's updates are locked in on the final `revoke_and_ack`.
- Data loss recovery on reconnection: the ledger fails the channel where
  BOLT 2 would use `your_last_per_commitment_secret`.
- Liveness is checked only with one HTLC id per node. A liveness run at
  `MaxId = 2` was not attempted; the safety run at that bound takes about
  four minutes and has 16,515,010 distinct states.
- The base-layer proposal's open items in [design.md](design.md) are
  untouched by this stage.

## What to do next

1. **The protofsm state machine (`chanfsm/`).** States over `ledger.Ledger`
   whose transitions return the next state and effects as values, with a
   transition table the tests enforce, modelled on lnd PR 11271. The
   ledger already gives everything a transition needs: `Step.Persist`
   before `Step.Send`, typed `*Refusal` and `*Violation`, and the sealed
   `SyncPlan`. Exit criterion: every ledger phase and every reconnection
   plan has a listed transition, and a test fails on an unlisted one.
2. **The simulation test.** Both state machines under a deterministic
   scheduler with crashes at every write, reusing the invariant checks in
   `ledger/harness_test.go`. Exit: same seed, same transcript, and every
   mutant of the ledger mutation pass caught.
3. **P models.** Two node machines and a world, with monitors for P1 to
   P8 and one counterexample profile per TLA+ mutant, and a bridge that
   replays recorded runs into the Go state machine. Exit: every profile is
   caught and the bridge replays clean runs without divergence.
4. **Forwarding (P9)** in the ledger, then in the models.

## Hazards

- The scratchpad directory is shared between agents. On 2026-12-07 another
  agent ran this stage's mutation script by mistake while it was running
  here, and a mutation was left in `ledger/ledger.go` until a test caught
  it. The full mutation pass, `make check` and `tla/check.sh` were all run
  again afterwards. Keep scratch files in a directory of your own.
- The system Java is 1.8, too old for TLC 2.19. `tla/check.sh` looks for
  Homebrew's openjdk first.
- `make check` under `-race` took 333 seconds with 200
  long harness runs; with 60 it took 99 seconds on 2026-12-07.
- TLC with several workers reports slightly different depths and, for
  mutants, different counts between runs. Copy numbers from one run and
  say which.
