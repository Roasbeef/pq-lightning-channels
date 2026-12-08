# Current handoff

Written 2026-12-07 on branch `c2-docs`, which starts from branch `c2` at
`958c781` (the merge of the four stage-two branches). Neither branch is
pushed or merged to `main`, and `main` is at `6abf75c`, which holds stage one
only. `git status` and `git log main..c2-docs` are the check; do not assume.

This replaces the edition written after the owner's three rulings. That
edition said "Nothing else exists yet: no state machine, no simulation test,
no P models, no scripts, signatures or transactions". It was true when written
and is wrong now: the state machine, the signature packages and the P model
exist. It also gave the ledger's coverage as 96.6%; the figure below is from a
fresh run. For the other three repositories and the order of work across them,
see [stack-handoff.md](stack-handoff.md) (its channels row is out of date, as
its own note says).

## Where it is

Stage one (the spec, the TLA+ model, the ledger) and four stage-two packages
are done as far as their own tests go. Nothing here is proven, and no stage has
had an independent review.

| Artifact | Path | State |
|---|---|---|
| Spec | [spec/turn-protocol.md](spec/turn-protocol.md) | rules G, U, C, R, N, S, E; reconnection table; properties P1 to P9; two reconnection gaps added as open points |
| TLA+ model | [../tla/](../tla/README.md) | three good configurations hold, one witness and six mutants are refuted |
| Ledger | `ledger/` | one node's state as an immutable value; `Restored` and `Reestablish` with a sealed `SyncPlan` |
| State machine | `chanfsm/` | protofsm states over the ledger; a transition table the tests enforce; a `Signer` and `Verifier` seam |
| SHRINCS signing | `pqsig/` | leaf n signs commitment n, on btcd pull request 2707; a leaf check in `Verify` |
| Commitment signature | `chansig/` | ECC (secp256k1 Schnorr standing in for P-521), PQC and Hybrid modes |
| P model | `pmodel/` | a monitor per property, a profile per TLA+ mutant, recorded honest traces |
| Design draft | [design.md](design.md) | adds "Signature modes" and the measured signing times |
| Wiki | [index.md](index.md) | overview, open questions, concepts, implementation and source pages, raw pointers |

Not in the tree: the deterministic simulation test and the bridge that replays
P traces into the Go state machine, both in progress on other branches; any
transaction, script, link or wallet code; forwarding (P9); data loss recovery.

## What was verified, and how

Run by the agent that wrote this edition, on 2026-12-07, on branch `c2-docs`.

- `make check` exits 0. Its output, with the elapsed times of that run:

  ```text
  go vet ./...
  go test -race -count=1 -cover ./...
  ok  	github.com/roasbeef/pq-lightning-channels/chanfsm	9.071s	coverage: 97.6% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/chansig	21.638s	coverage: 98.3% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/ledger	206.264s	coverage: 96.6% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/pqsig	21.786s	coverage: 95.5% of statements
  doc-check: ok
  ```

  The ledger ran slower than the 161.8 s of an earlier run the same day because
  another job shared the machine. The documentation check was added to `make
  check` in this edition; it fails on a broken relative link, on a wiki page
  without frontmatter and on a document that [index.md](index.md) does not list.
- `tla/check.sh` was rerun by me, after the comment fix in
  `tla/TurnProtocol.tla`, and exits 0: the translation is current, `Safety`,
  `Faults` and `Liveness` finish with no error, and the witness and all six
  mutants are refuted. `Safety` took 374 seconds on the run quoted here, with
  `check.sh` the only TLC job of mine on a machine that was in use. Its state
  counts and the bounds are in [tla/README.md](../tla/README.md), whose run is
  from before this edition; the mutants' counts differ between runs (see
  hazards).
- `pmodel/check.sh` was **not** rerun by me. The run quoted in
  [pmodel/README.md](../pmodel/README.md) (exit 0, 9 minutes 30 seconds, every
  mutant caught by its named monitor) is the author's, and I have not
  re-verified it.
- The mutation pass over the ledger (50 mutants, 49 caught) was run before the
  rulings and not rerun after; the mutants that touched the leaf counter no
  longer apply. The `chansig` README records that each rejecting check in that
  package was removed in turn and a test failed, with one exception it names. I
  did not rerun either.
- The ledger's harness line, "60 runs: 2729 turns, 6845 reconnections, 10
  failed on a corrupted signature", and `TestHarnessDeterminism` are from stage
  one and were not re-extracted this time. `chanfsm`'s `TestTableConformance`
  line is in its README.
- The measured signing times are one run each on one machine (see
  [cost of signing](wiki/concepts/cost-of-signing.md)). I reran none of them.
- No independent review of stage two has been done, and none of stage one.

Neither TLC nor the harness found a bug in the first draft of the rules. The one design problem found in stage one, that BOLT 2's counters cannot
tell the other node that a turn is unfinished, is confirmed by `MutNoTurnBit` in
both models. The two reconnection gaps the implementations had to fill are in
spec section 11 as open points.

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
  written in one write before the `commitment_signed` is released (rule S2).
- The funding tree has exactly three leaves: P-521 with MuSig2, SHRINCS
  two-of-two, and a combined leaf that needs both. There is no identity leaf.
  The funding keys sign the channel announcement over the revealed leaves;
  pq-lightning-gossip specifies that. (Owner, 2026-12-07.)
- The commitment number is the stateful leaf index of `pq_funding_key`: leaf n
  signs the peer's commitment n, and there is no separate counter. No
  commitment number is ever signed with two different messages (P4,
  `NoLeafReuse`). (Owner, 2026-12-07.)
- Signature modes: a channel can rely on the ECC signature at every level and
  also carry SHRINCS signatures so that it can fall back to them (hybrid), with
  ECC-only and PQC-only as the other two modes, matching the three funding
  leaves. The mode is not signed, so each half of a hybrid signature stands
  alone. The ECC half is a stand-in (secp256k1 for P-521, single-signer
  Schnorr for a MuSig2 partial signature). (Owner, 2026-12-07; stated in
  [design.md](design.md), "Signature modes".)

## Open points

Every open question is on [wiki/open-questions.md](wiki/open-questions.md),
with what it blocks and, for seven of them, the issue that tracks it. In
short:

- Tracked as issues 1 to 7: how a stateful funding key signs a channel
  announcement; the leaf index after a splice; the end of a tree; stateful
  signing that recomputes the tree; when the combined leaf is used; a lost
  write before an unreceived `commitment_signed`; whether to fold P4 into P5.
- Not yet filed: the two reconnection gaps, what remains of the leaf check,
  latency of turn taking, forwarding and data loss recovery, liveness at more
  than one HTLC id, the MuSig2 ECC half and P-521, how a mode is negotiated,
  the signed-message tag, stateless component reuse, the missing BIP text,
  fee bumping, `max_accepted_htlcs`, the feature bit, and the two unmerged
  dependencies (lnd pull request 11229, btcd pull request 2707).
- Depth 20 is not usable until the tree is cached: one run measured 55.2 s for
  one signature ([cost of signing](wiki/concepts/cost-of-signing.md)), above
  the 30 s `pqsig/README.md` extrapolated.

## What to do next

1. **The deterministic simulation test and the replay bridge (in progress on
   other branches).** Both state machines under a deterministic scheduler with
   crashes at every write, reusing the invariant checks in
   `ledger/harness_test.go`; and a bridge that replays the recorded P traces in
   `pmodel/traces/` into `chanfsm`. Exit: same seed, same transcript; every
   mutant of the ledger mutation pass caught; every recorded honest run
   replays without divergence. When they land, update the wiki's
   [verification layers](wiki/concepts/verification-layers.md) and
   [pmodel](wiki/implementation/pmodel.md) pages and the log.
2. **An independent review of stage two.** One fresh reader on `ledger/`,
   `chanfsm/`, `pqsig/`, `chansig/` and `pmodel/`, report only, then
   disposition. Include the two reconnection gaps and the leaf check.
3. **Forwarding (P9)** in the ledger, then in the models.

The owner files the unfiled open questions as issues; each entry on the
open-questions page is written to be filed as it stands.

## Hazards

- The scratchpad directory is shared between agents. On 2026-12-07 another
  agent ran stage one's mutation script by mistake while it was running here,
  and a mutation was left in `ledger/ledger.go` until a test caught it. Keep
  scratch files in a directory of your own.
- The system Java is 1.8, too old for TLC 2.19. `tla/check.sh` looks for
  Homebrew's openjdk first.
- `make check` takes about two and a half minutes under `-race`, most of it the
  ledger harness. `tla/check.sh` takes about four minutes, most of it the
  `Safety` run. `pmodel/check.sh` takes about ten minutes and needs P 3.0.4.
- TLC with several workers reports slightly different depths and, for
  mutants, different counts between runs. Copy numbers from one run and say
  which.
- `go.mod` replaces `github.com/btcsuite/btcd/shrincs` with the author's fork
  because the pull request's commit does not resolve through the base
  repository; drop it when pull request 2707 merges. `go`, `git fetch` and
  `gh` can fail with TLS errors inside a sandbox; rerun the one command
  outside it.
