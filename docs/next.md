# Current handoff

Written 2026-12-07 on the integration branch `c2`, at the head of its
stage-two merges, and brought up to date by the lint pass of 2026-12-09. `c2`
was merged into `main` by fast-forward at `97d223b` and the branch was deleted,
so `main` holds stages one and two. Pull request 25 (`fv2-lean`, the Lean
models) was then merged, and `main` was at `6b5db68` when the lint pass began.
`git status` and `git log origin/main..main` are the check; do not assume.

This replaces the edition written on `c2-docs`. That edition said the
simulation test and the replay bridge were in progress on other branches, that
`pqsig` recomputes the tree on every signature and that `MaxDepth` was 32, and
that the MuSig2 half did not exist. All four are wrong now. For the other three
repositories and the order of work across them, see
[stack-handoff.md](stack-handoff.md), whose channels row is out of date as its
own note says.

## Where it is

Stage one (the spec, the TLA+ model, the ledger) and stage two are merged on
`c2`. Nothing about the channel type's security is proven; the Lean models prove
properties of one node's models and nothing more. Stage two has had one independent review; stage
one has had none.

| Artifact | Path | State |
|---|---|---|
| Spec, turn protocol | [spec/01-turn-protocol.md](spec/01-turn-protocol.md) | rules G, U, C, R, N, S, E; reconnection table; properties P1 to P9; two reconnection gaps as open points |
| Channel spec | [spec/README.md](spec/README.md), split on 2026-12-12 into documents 2 (funding and messages), 3 (transactions and scripts), 4 (PTLCs) and appendices A (sizes) and B (open) | draft of 2026-12-11 with the owner's rulings of that date: keys, two-leaf funding tree, ECC and hybrid leaves of every output, witnesses, message fields; 26 provisional choices and 17 open points; nothing built, and `chansig` and `pqsig` have not followed |
| TLA+ model | [../tla/](../tla/README.md) | three good configurations hold, one witness and six mutants are refuted |
| Ledger | `ledger/` | one node's state as an immutable value; `Restored` and `Reestablish` with a sealed `SyncPlan` |
| State machine | `chanfsm/` | protofsm states over the ledger; a transition table the tests enforce; a `Signer` and `Verifier` seam and an adapter to `chansig` |
| Simulation test | `chanfsm/dst_test.go`, `dst_sig_test.go` | two machines, real keys in all three modes, crashes at every write, failed writes, two byzantine events, the ledger harness's invariants after every step |
| Replay bridge | `chanfsm/pmodel_bridge_test.go` | the P model's recorded traces replayed into the machine, no divergence |
| SHRINCS signing | `pqsig/` | leaf n signs commitment n; signs through the SHRINCS node cache; `MaxDepth` is 30 |
| Commitment signature | `chansig/` | ECC (secp256k1 Schnorr standing in for P-521), PQC and Hybrid modes; the MuSig2 form of the ECC half in `musig.go`, not wired into `Signer` or `Verifier` |
| P model | `pmodel/` | a monitor per property, a profile per TLA+ mutant, recorded honest traces |
| Lean models | [formal/lean/README.md](formal/lean/README.md) | leaf-reuse theorems for a counter signer and a record-based signer, a hand-written ledger model with `wf_reachable`, `no_settle_and_fail` and `ledger_no_leaf_reuse` proved for one node, and a differential check against 1738 recorded Go ledger calls; `make lean`, not in `make check` |
| Lean package on btclean | [formal/chain/README.md](formal/chain/README.md) | codecs of every TLV and TLV set of the channel spec with round-trip and canonical-decoding laws, and the `commitment_signed` size and capacity theorems; the output trees, the transactions and what every accepted spend contains; the channel's life as a state machine over those transactions and the ledger model, with no model of knowledge, forgery, the chain or the network; `make chain`, not in `make check` |
| Design draft | [design.md](design.md) | "Signature modes" and the measured signing times |
| Wiki | [index.md](index.md) | overview, open questions (every entry has an issue), concepts, implementation and source pages, raw pointers |

Not in the tree: any transaction, script, link or wallet code; forwarding
(P9); data loss recovery; a rule for the end of the tree.

## What was verified, and how

Run by the agent that wrote this edition, on 2026-12-07, on branch `c2`, except
where a line says 2026-12-09.

- `make check` exits 0. Its output, with the elapsed times of the run made
  after the `Disconnect` event was removed (issue 23). The same command was run
  again on 2026-12-09 on `main` at `6b5db68` with the documentation edits of the
  lint pass, and also exited 0 with the same coverage figures:

  ```text
  go vet ./...
  go test -race -count=1 -cover ./...
  ok  	github.com/roasbeef/pq-lightning-channels/chanfsm	20.919s	coverage: 97.6% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/chansig	24.280s	coverage: 95.7% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/ledger	102.503s	coverage: 96.6% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/pqsig	5.981s	coverage: 95.5% of statements
  doc-check: ok
  ```

- `tla/check.sh` was rerun on `c2` at 0eab907 and exited 0: Safety 16,515,010
  distinct states, Faults 85,486, Liveness 42,553, the same counts as before
  stage two; the witness and all six mutants refuted.
- `pmodel/check.sh` was rerun on `c2` at 0eab907 and exited 0: the three honest
  cases found 0 bugs in 2,000 schedules each, all six mutant profiles fired
  their monitor, and the three traces recorded the same on a second recording.
- The replay bridge reads the committed traces and ran in `make check`: 4162
  lines, 2066 inputs, 56 completed turns, all five reconnection plans seen.
- The simulation's counts for one run are in
  [chanfsm/README.md](../chanfsm/README.md) (for example, PQC mode: 88 failed
  writes, 76 of the 126 table entries taken). `TestSimulationLastLeaf` pins the one behaviour it
  found: at the last leaf the channel neither advances nor fails.
- The new signing numbers are one run each on one machine, in
  [pqsig/README.md](../pqsig/README.md); the `shrincs` module's own depth 12, 16
  and 20 figures are quoted there with their provenance. I reran none of them.
- The mutation pass over the ledger (50 mutants, 49 caught) was run before the
  rulings and not rerun after. The `chansig` README records that each rejecting
  check in that package and in `musig.go` was removed in turn and a test failed;
  I did not rerun either.
- The Lean models were built on a clean tree on 2026-12-08 and `make lean`
  exited 0 (30 jobs, no warning), as the [Lean README](formal/lean/README.md)
  records; the axiom audit shows only `propext`, `Quot.sound` and
  `Classical.choice`. The theorems are about one node and about models
  written by hand from the Go source. The model agreed with all 1625
  recorded calls on its first run, which is evidence that it was transcribed
  correctly and not a proof. Nothing is proved about two nodes, a signature
  scheme, SHRINCS, `chanfsm`, the driver, `chansig` or `pqsig`, and P2
  between nodes, P6 to P9 are not stated in Lean.
- The MuSig2 nonce flow on the [chansig page](wiki/implementation/chansig.md) is
  argued from lnd's code and the spec's rules. It was not model checked.
- One independent review of stage two has been done (see the log). It found no
  defect under the driver contract and one gap in the contract, issue 23. No
  independent review of stage one has been done.

Neither TLC nor the harness found a bug in the first draft of the rules. The one
design problem found in stage one, that BOLT 2's counters cannot tell the other
node that a turn is unfinished, is confirmed by `MutNoTurnBit` in both models.
The simulation found one behaviour the spec does not rule on, the last leaf.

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
- `chanfsm` has no `Disconnect` event. A driver handles a lost connection and
  a failed write exactly as a crash: it discards the machine and continues
  from `Restart` with its disk, so no reconnection state is built from memory.
  (Owner, 2026-12-07, issue 23.)
- The in-flight commitment and its digest, and the turn's updates, are
  written in one write before the `commitment_signed` is released (rule S2).
- The funding tree has exactly two leaves: P-521 with MuSig2, and a hybrid
  leaf that needs the MuSig2 signature and a SHRINCS signature from each node.
  No output has a leaf spent by SHRINCS signatures alone. (Owner, 2026-12-11,
  replacing the tree of 2026-12-07, which had a third, SHRINCS two-of-two
  leaf.) There is no identity leaf.
  The funding keys sign the channel announcement over the revealed leaves;
  pq-lightning-gossip specifies that. (Owner, 2026-12-07.)
- The commitment number is the stateful leaf index of `pq_funding_key`: leaf n
  signs the peer's commitment n, and there is no separate counter. No
  commitment number is ever signed with two different messages (P4,
  `NoLeafReuse`). (Owner, 2026-12-07.)
- Both sets of signatures, for the ECC leaves and for the hybrid leaves, are
  exchanged on every update and for every closing transaction, and the nodes
  expect to publish only the ECC-leaf ones.
- PTLCs are an option while ECC leaves are enabled (owner, 2026-12-12): a
  point lock by P-521 adaptor signature in both kinds of leaf, only as
  strong as P-521, and no PTLC is offered once ECC leaves are disabled. The
  ledger and the models record each entry's lock kind in the digest, with
  `HashLock` as the zero value. [Spec document 4](spec/04-ptlcs.md). Only pure ECC leaves are expected to be disabled, after which the
  channel keeps exchanging the hybrid ones. The top 1,024 leaves of each
  funding key (provisional) are a reserve for closing signatures and a node's
  own commitment at broadcast. Past the last usable leaf a channel may splice
  or sign statelessly, and a node that lost its counter signs statelessly at
  its own cost. (Owner, 2026-12-11; in [design.md](design.md) and
  [the spec](spec/README.md). Not applied to the code.)
- Signature modes in `chansig`, which the rulings of 2026-12-11 overtook and
  the package has not followed: hybrid, ECC-only and PQC-only, matching the
  funding leaves of 2026-12-07. The mode is not signed, so each half of a
  hybrid signature stands alone. The ECC half is a stand-in (secp256k1 for P-521, single-signer
  Schnorr for a MuSig2 partial signature). (Owner, 2026-12-07; stated in
  [design.md](design.md), "Signature modes".)

## Open points

Seven contradictions in the spec were resolved on 2026-12-12 and await the
owner's review: [appendix B, section
4](spec/appendix-open.md#4-resolutions-of-2026-12-12) gives each resolution,
its reasons, the alternatives and what undoing it takes. They are not
rulings. They cover the leaf rule against stateless signing, the sighash
flags of SHRINCS signatures, the fields of the closing messages, the size of
a stateful signature (854 bytes at depth 20, 644 at depth 7), the depth of
the owner's HTLC key, the type of `turn_unfinished` and a citation in rule
U4.

Every open question is on [wiki/open-questions.md](wiki/open-questions.md),
with what it blocks and the issue that tracks it (issues 1 to 22, 24 and 26; issue 23
is closed and has no entry, and 25 is a pull request). The ones
that gate the next steps:

- Issue 8: the MuSig2 ECC half. Which leaf one partial signature serves, whether
  the aggregate key is tweaked, where outgoing signature bytes are persisted, and
  where the next verification nonce travels.
- Issue 3: the end of the tree. The simulation shows the channel stalls at the
  last leaf.
- Issue 22: the unmerged dependencies, lnd pull request 11229 (`protofsm`) and
  btcd pull request 2707 (SHRINCS).

Two findings from the Lean work are open (see the
[open-questions page](wiki/open-questions.md)):

- Issue 26: `pqsig.Signer` holds no state, and `Sign` takes the leaf index as
  an argument, so persist-before-sign is enforced by no production code. It
  is a duty of the driver, checked only by the simulation's test signer. The
  Lean record model shows the leaf reuse that follows when the duty is not
  met.
- The Go ledger has no amounts. `conservation` and
  `negative_balance_reachable` are theorems about the Lean model's
  extension (`Amounts.lean`), not about the code, and the second shows that
  no rule bounds what a node offers.

Owner call, not mine to make: whether to vendor `protofsm` or keep the lnd
import (issue 22).

## What to do next

0. **Decide issue 26.** Whether `pqsig.Signer` or `chansig` should take a
   record of persistence, so that signing without a prior write is a type
   or run-time error. Exit: a ruling, and either code and a test that fails
   when the check is removed, or a note in the spec that the duty stays
   with the driver. Rerun `make lean` after any change to `ledger/` or to
   `docs/formal/lean/gen`, and run `make lean-vectors` on purpose if the
   ledger changed.
1. **Done: the failed-write gap the review found (issue 23).** The
   `Disconnect` event is removed, the simulation has a failed-write step, and
   a driver variant that keeps its machine after a failed write fails the
   simulation on `PersistDiscipline` (on a scratch copy; the variant is not in
   the tree, and the details are in the chanfsm README). The issue is closed
   on GitHub. An independent review of `ledger/` and `pmodel/`, which
   the stage two review did not cover, is still owed.
2. **Wire the MuSig2 half.** Needs the rulings on issue 8 first. Then the spec
   (rules for the stored signature and the owner's one-signature-per-height
   invariant), `ledger`'s in-flight record, `chanfsm.Seal`, the models, and
   `Signer` and `Verifier`. Exit: the models catch a mutant that re-signs on
   retransmission, and the simulation runs the MuSig2 half in ECC and Hybrid
   modes.
3. **A rule for the end of the tree (issue 3).** Splice, sign statelessly, or
   fail the channel, and who decides. Exit: the spec states it, the machine does
   it, and `TestSimulationLastLeaf` changes to match.
4. **Forwarding (P9)** in the ledger, then in the models.

## Hazards

- The scratchpad directory is shared between agents. On 2026-12-07 another
  agent ran stage one's mutation script by mistake while it was running here,
  and a mutation was left in `ledger/ledger.go` until a test caught it. Keep
  scratch files in a directory of your own.
- The system Java is 1.8, too old for TLC 2.19. `tla/check.sh` looks for
  Homebrew's openjdk first.
- `make check` took 99 seconds under `-race` on 2026-12-09 (about two and a half
  minutes on 2026-12-07), most of it the ledger harness. `tla/check.sh` takes about four minutes, most of it the
  `Safety` run. `pmodel/check.sh` takes about ten minutes and needs P 3.0.4.
- TLC with several workers reports slightly different depths and, for
  mutants, different counts between runs. Copy numbers from one run and say
  which.
- `go.mod` replaces `github.com/btcsuite/btcd/shrincs` with the author's fork
  because the pull request's commit does not resolve through the base
  repository; drop it when pull request 2707 merges. `go`, `git fetch` and
  `gh` can fail with TLS errors inside a sandbox; rerun the one command
  outside it.
