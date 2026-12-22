# Log

Append-only. Newest entries at the bottom. Entry headings follow
`## [YYYY-MM-DD] kind | Title`, with kind one of `ingest`, `query`, `lint`
or `change`. `grep "^## \[" docs/log.md | tail -5` shows the last five.

## [2026-12-07] ingest | BOLTs PR 867, option_simplified_update

Read the full diff with `gh pr diff 867 -R lightning/bolts` and the review
thread (one comment, from the author, asking for a revival). Read BOLT 2's
`channel_reestablish` counters for the reconnection rules, and the lnd
`chanfsm` ledger on branch `chanfsm-ledger` (`ledger.go`, `restore.go`,
`reestablish.go`, `ledger_test.go`) and the package README on
`chanfsm-actor` for the shape of the code. Found that PR 867's reconnection
test, read with BOLT 2's definitions, is true for both nodes at rest, and
that BOLT 2's counters cannot tell the other node that a turn is
unfinished when the holder's `commitment_signed` was never received.

## [2026-12-07] change | Stage one: turn protocol spec, TLA+ model, ledger

Added `docs/spec/turn-protocol.md` (rules G, U, C, R, N, S, E; properties
P1 to P9; nine open points settled; a rule map), `tla/` (the PlusCal model,
three good configurations, six mutants, one witness, `check.sh`) and the Go
package `ledger/` with unit tests, a rapid property harness and a
determinism test. Added `go.mod`, `Makefile`, `LICENSE`, `AGENTS.md` and
`docs/next.md`.

Changed `docs/design.md` in four places: the out-of-turn rule now says an
out-of-turn node sends only `update_noop` (it first allowed updates before
`yield`); a paragraph records the third change to PR 867, the
`turn_unfinished` field of `channel_reestablish`; the verification section
names the settled state list and what stage one built; and the open
question on idle-turn handback records the interim ruling. The numbers
from TLC and from the Go tools are in `tla/README.md` and `docs/next.md`.

## [2026-12-07] change | Record three owner rulings as not yet applied

Added a section to `docs/next.md` for three rulings made after stage one
was written: a three-leaf funding tree with no identity leaf, the
commitment number as the stateful leaf index with no separate counter,
and the matching rewrite of the stateful-signing text in `docs/design.md`.
None is applied to the spec, the model or the ledger yet.

## [2026-12-07] change | Add the handoff for the whole stack

Added `docs/stack-handoff.md`: where each of the four repositories is,
the owner rulings, the order of the next steps across repositories, the
open owner decisions and the gates. Linked from `docs/next.md`.

## [2026-12-07] change | Apply the three owner rulings

Applied the rulings that `docs/next.md` listed as not yet applied. The
funding tree in `docs/design.md` has exactly three leaves (ECC with
MuSig2, SHRINCS two-of-two, and a combined leaf), with no identity leaf;
the announcement proof is left to pq-lightning-gossip. The commitment
number is now the leaf index of `pq_funding_key`: the separate counter is
gone from the spec (rules G1, C4, S1, S2, section 4 and the figures), the
TLA+ model (the `leaf` and `pl` fields, the `leaf` field of messages and
signature records, and `CounterPersisted`) and the ledger (`nextLeaf`,
`NextLeaf`, and the `Leaf` fields of `CommitmentSigned` and `InFlight`).
P4 `NoLeafReuse` is restated over commitment numbers in the spec, the
model and the harness; it is now implied by P5 `ExactReplay`.
`MutSignBeforePersist` is still refuted by `NoLeafReuse`. The
stateful-signing text in design.md says that a tree's leaves are all
generated up front and then run out; the spec's open point on checking
the peer's leaf indexes is reduced to whether the verifier checks the
index inside the PQC half. TLC's results in `tla/README.md` and the
coverage figure in `docs/next.md` are from fresh runs after the change.

## [2026-12-07] change | Stage two: the state machine, `chanfsm/`

Added package `chanfsm`: the state machine of one node on lnd's protofsm API
(pull request 11229, pinned in `go.mod`), over `ledger`. Seven working states,
`Disconnected`, `Reestablishing` and a terminal `Failed`; a transition table
that the tests enforce, rendered into `chanfsm/README.md` and checked by
`TestReadmeTable`; and a signature seam of two interfaces, `Signer` and
`Verifier`, over a height and a digest. The README records two behaviours
the spec does not state: while reestablishing, a local command is refused and a
peer message other than `channel_reestablish` fails the channel. The
simulation test is not here. Pages: wiki/implementation/chanfsm.md,
wiki/concepts/reconnection.md, wiki/sources/lnd-chanfsm-stack.md.

## [2026-12-07] change | Stage two: the SHRINCS signature, `pqsig/`

Added package `pqsig` on btcd pull request 2707 (commit `fb1633bf72b1`, reached
through a `replace` to the author's fork): leaf n of `pq_funding_key` signs
commitment number n, and `Verify` checks that the depth and the leaf index in a
stateful signature equal the expected depth and the height. Measured once on
one machine, signing took 7.1 ms at depth 8, 28 ms at depth 10 and 127 ms at
depth 12; the implementation recomputes the tree on every signature. Pages:
wiki/implementation/pqsig.md, wiki/concepts/cost-of-signing.md,
wiki/sources/btcd-pr-2707.md.

## [2026-12-07] change | Stage two: the commitment signature, `chansig/`

Added package `chansig`: the commitment signature in three modes (ECC, PQC,
Hybrid) behind one signer and one verifier, matching the three funding leaves.
The ECC half is single-signer secp256k1 Schnorr standing in for a P-521 MuSig2
partial signature; MuSig2 is not built. The mode is not signed, so each half of
a hybrid signature stands alone. Pages: wiki/implementation/chansig.md,
wiki/concepts/signature-modes.md.

## [2026-12-07] change | Stage two: the P model, `pmodel/`

Added `pmodel/`: two node machines, a world with cuts, crashes and corrupted
signatures, one monitor per property P1 to P8, one counterexample profile per
TLA+ mutant, `check.sh` and recorded honest traces. The README's recorded run
exited 0 in 9 minutes 30 seconds with every mutant caught by its named monitor.
The bridge that replays the traces into the Go state machine is in progress
elsewhere. Pages: wiki/implementation/pmodel.md.

## [2026-12-07] change | Restructure the docs as a wiki, record stage two

Brought the documents to the wiki layout of pq-sphinx. Added `docs/index.md`,
`docs/raw/` (eight pointer files for the external sources the documents rely
on), `docs/wiki/` (an overview, an open-questions page, seven concept pages,
six implementation pages and eight source pages), `scripts/doc_check.sh` and the
`doc-check` and `pmodel` Makefile targets, and the wiki schema in `AGENTS.md`.
`make check` now fails on a broken link, on a wiki page without frontmatter and
on a document that `docs/index.md` does not list.

Rewrote `docs/next.md` for the state after the four packages. Added a section
on signature modes to `docs/design.md` (the owner's direction of 2026-12-07:
hybrid, ECC-only and PQC-only, matching the three funding leaves), recorded the
measured signing times in the funding key's budget, and updated the text that
said the state machine and P models were not started. In
`docs/spec/turn-protocol.md` section 11 the receiver-side leaf check is
recorded as done in `pqsig.Verify`, and two reconnection gaps the
implementations had to fill are added as open points, with no rule changed. In
`tla/TurnProtocol.tla` two comments labelled `HonestNeverFails` as P7 and
`TurnLiveness` as P8; they are now P8 and P7, as in the spec. Added a note to
`docs/stack-handoff.md` and updated `README.md`.

## [2026-12-07] lint | The wiki layout and stage two

Checked the new pages against the existing documents. Ran `make check`, which
now includes `scripts/doc_check.sh`, and `tla/check.sh` after the comment fix;
both exited 0 (the numbers are in `docs/next.md`). `pmodel/check.sh` was not
rerun. Checked every wiki page for frontmatter, an inbound link and an entry in
`docs/index.md`, and every relative link; the script found none broken. Checked
by hand that no document says the state machine, the P models or signatures do
not exist: found it in `docs/design.md` (the verification section, the layout and
the open question on signing times), `docs/next.md`, `docs/stack-handoff.md` and
`README.md`, and updated each. Contradictions left standing and recorded in
`docs/wiki/open-questions.md`: `pqsig/README.md` extrapolates about 30 seconds
for a depth-20 signature and a later run measured 55.2 seconds, and the
Delving topic is dated 2026-12-08 in a document dated 2026-12-07. Concepts
mentioned without a page: none found beyond the open questions. Not done: the
bridge and the simulation test are not in this tree, so nothing here describes
them as done.

## [2026-12-07] change | Replay bridge into the Go state machine

Merged `chanfsm/pmodel_bridge_test.go` and the section of `pmodel/README.md`
that describes it. `TestPModelBridge` replays every recorded P trace into the
machine and compares what it emits with what the model's node printed; three
differences are by design and mapped. One run replayed 4162 lines and 2066
inputs with no divergence. Updated `chanfsm/README.md`, the pmodel page and the
verification-layers page, which had said the bridge was in progress. Pages:
wiki/implementation/pmodel.md, wiki/implementation/chanfsm.md,
wiki/concepts/verification-layers.md.

## [2026-12-07] change | Deterministic simulation test and signature adapter

Merged `chanfsm/dst_test.go`, `dst_sig_test.go` and `sigadapter.go`: two
machines under a seeded scheduler with real chansig keys in all three modes,
crashes before a write, between a write and its send and mid-send, and two
byzantine events. One run took 83 or 84 of the 135 table entries. It found that
at the last leaf the channel neither advances nor fails (`TestSimulationLastLeaf`
pins it); recorded on issue 3 in the open-questions page. Described in
`chanfsm/README.md`, including what the simulation does not reach. Pages:
wiki/implementation/chanfsm.md.

## [2026-12-07] change | The MuSig2 form of the ECC half

Merged `chansig/musig.go` and its tests: two-party key aggregation, a
verification nonce per height, a 98-byte partial signature with its nonce, and
completion at broadcast, on secp256k1. It is not wired into `Signer` or
`Verifier`. Corrected two comments in `chansig/chansig.go` and `chansig/ecc.go`
that said MuSig2 was left out and that `ecc.go` was the only file importing an
elliptic-curve library. Summarized the nonce flow proposed in the design note
on the chansig page, marked as argued from lnd's code and the spec and not model
checked, with its open points on issue 8. Pages: wiki/implementation/chansig.md,
wiki/concepts/signature-modes.md.

## [2026-12-07] change | Sign through the SHRINCS node cache

`pqsig` now generates every key with the node cache in the btcd pull request
2707 commit `8434cb598be7` and `MaxDepth` is 30. Replaced the cost table and the
depth-20 extrapolation in `pqsig/README.md` with the cached numbers, keeping the
uncached ones as the before columns; the first signature in each 1,024-leaf
bottom subtree rebuilds it. Updated the cost-of-signing, pqsig and btcd source
pages, the design draft's depth-20 sentence, and noted in `chansig/README.md`
that its signing times predate the cache. Issue 4's first option is done in the
pull request. The numbers are one run each on one machine; I reran none of them.
Pages: wiki/concepts/cost-of-signing.md, wiki/implementation/pqsig.md.

## [2026-12-07] lint | The wiki after the merged stage two

Matched every entry of the open-questions page to its issue (8 to 22), merged
its two sections into one list, and removed the contradiction about the 30
second extrapolation, which `pqsig/README.md` no longer carries. Searched the
documents for statements the merges made stale and fixed them in the overview,
the index, the stack handoff and the design draft. Contradictions left
standing: `docs/raw/2026-12-07-btcd-pr-2707-shrincs.md` still names the earlier
commit `fb1633bf72b1` (raw sources are not edited; the wiki page says so), and
the chansig README's cost table was not rerun after the cache. Ran `make check`;
its lines are in `docs/next.md`. `tla/check.sh` and `pmodel/check.sh` were not
rerun.

## [2026-12-07] change | Independent review of stage two

One adversarial pass over `chanfsm`, `pqsig`, `chansig` and the MuSig2 code,
by a reader with no part in writing them. It found no case where a driver
that follows the contract breaks leaf uniqueness, persist before send, or
the both-halves rule. It found one gap in the contract: a failed write
followed by a disconnect can sign a leaf the disk has no record of. The
`Persist` comment and the `chanfsm` README now state what a driver does after
a failed write, and the question of removing the case is issue 23. Two
possible simplifications are issue 24. A stale comment in `pqsig` about
recomputing the tree was corrected. The review read the code and ran a few
targeted tests; it did not run `make check`.

## [2026-12-07] change | Remove the Disconnect event (issue 23)

On the owner's decision, `chanfsm` no longer has a `Disconnect` event. A
driver handles a lost connection exactly as a crash or a failed write: it
discards the machine and continues from `Restart` with its disk, which is
now the only way into `Disconnected`, so no path builds the reconnection
state from the ledger in memory. The table lost nine entries, one per
working state, one from `Reestablishing` and one `Failed` dropped, and now
has 126. A failed channel still has no way back; it is still not persisted
(issue 13). `TestDisconnectKeepsDisk` was deleted, since it covered only
the rebuild from memory. The test driver, the simulation and the replay
bridge restart a node from its disk on a cut; the bridge replays a cut in a
P trace as it replays a crash, and every committed trace still replays with
no divergence. The P model and the TLA+ model are unchanged, and neither
`tla/check.sh` nor `pmodel/check.sh` was rerun.

The simulation gained a failed-write step: at a `Persist` the scheduler may
fail the write, and the driver carries out no later effect, discards the
machine, restarts from its unchanged disk and drops the connection. One run
of 100 seeds per mode had 88 failed writes in PQC mode, and the test
requires at least one per mode. On a scratch copy, a driver that keeps its
machine after a failed write failed every mode on `PersistDiscipline`; on
the tree before the change the same variant, with the disk checks turned
off, reproduced the leaf reuse of issue 23 (`NoLeafReuse`, seed 107). The
details are in `chanfsm/README.md`. Pages: chanfsm/README.md,
wiki/implementation/chanfsm.md, wiki/open-questions.md,
wiki/concepts/verification-layers.md, pmodel/README.md, next.md.

## [2026-12-07] change | Expand README.md

Rewrote `README.md` to the shape of pq-sphinx's: what and why, the turn
taking, the commitment number as the leaf index and the three signature
modes with their sizes and costs, a hybrid signing example (compiled and run
once as a test, then removed), what has and has not been checked, a guide to
`docs/`, the layout, the gates and the sibling repositories. `make check`
exited 0 in the same change. The model checking figures in it are quoted from
`docs/next.md` and `tla/README.md`; `tla/check.sh` and `pmodel/check.sh` were
not rerun. `docs/next.md` said `main` held stage one only and that stage two
was unmerged on `c2`; the merge and push happened after it was written, and
its opening paragraph, its issue range and its list of owner calls were
corrected in this change.

## [2026-12-08] change | Lean models of the leaf-reuse rule and the ledger

Added `docs/formal/lean/`: two models of the leaf-reuse rule (a counter signer
and a record-based signer) with trace theorems and mutants, a hand-written
model of the `ledger` package with `wf_reachable`, `no_settle_and_fail` and
`ledger_no_leaf_reuse` proved for one node, an `Amounts.lean` extension with
`conservation` and `negative_balance_reachable`, and a differential check of the
ledger model against 1625 recorded calls of the Go ledger. `make lean` builds
it. Two findings are recorded as open: `pqsig.Signer` holds no state, so
persist-before-sign is enforced by no production code (issue 26), and the Go
ledger has no amounts, so the two amount theorems are about the model's
extension. Updated `docs/next.md`, the open-questions page, the verification
layers page, `AGENTS.md` and `README.md`. The index entry for the Lean models
was added earlier. The theorems are about one node and about models written by
hand; none is a proof about the Go code or the channel type's security.

## [2026-12-09] lint | After the Lean models merged

Checked every page against the tree and against `docs/formal/lean/README.md`
after pull request 25. The 1625 recorded Go calls, the 30-job build and the
scope of the theorems (one node, hand-written models, nothing about security)
read the same in the README, `docs/next.md`, `docs/index.md`, the verification
layers page, the open-questions page and the log. Fixed: the verification
layers page said no independent review of stage two had been done, against
`docs/next.md`; `docs/next.md` said issue 23 was not closed, and the tracker
shows it closed; its baseline paragraph stopped at `97d223b` and now names the
merge of pull request 25 and `6b5db68`; the overview had no row for the Lean
models, and the `ledger` and `pqsig` pages did not mention them (the `pqsig`
page now says persist-before-sign is the driver's duty, issue 26). The
open-questions entry for issue 23 was removed, since the issue is closed and the
answer is on the `chanfsm` page and README; the Amounts entry now cites issue
26, which covers it. Every open issue except 23 and the pull request 25 has an
entry, including 3, 8, 22, 24 and 26, all still open on the tracker. The two
`make check` timings quoted (four minutes, two and a half) were replaced by the
measured 99 seconds. `make check` exited 0 before and after. Left alone: the
dated baseline of `docs/stack-handoff.md`, and the spec's property table, which
has no Lean column.

## [2026-12-10] change | Diagrams for the funding tree and a turn

Added a mermaid flowchart of the three-leaf funding tree to the funding tree
page and a mermaid sequence diagram of one turn, with the `update_noop` and
`yield` request, to the turn taking page. Both were drawn from the pages'
own text and from sections 2 to 5 of the turn protocol spec, and both render
with `mmdc`. No rule, size or claim changed.

## [2026-12-11] change | Witness sizes for every spend

Added a subsection to the force close section of `docs/design.md` with three
tables: the witness of each funding spend, each HTLC spend and each revocation
spend, through ECC and PQC leaves. The figures are arithmetic from the sizes
the draft already assumes, and they agree with its three earlier rows (about
1.9 KB, 0.7 KB and 1.4 KB). The HTLC scripts were read from the diff of BOLTs
pull request 1330 on 2026-12-11, version 3 forms. Nothing was built or
measured, and the depth of the HTLC tree is an assumption.

## [2026-12-11] change | MuSig2 on P-521 has a draft; a second-level variant sketched

The design draft and the open-questions page said MuSig2 on P-521 does not
exist. An experimental draft is in the libp521 repository
(`docs/wiki/specs/musig2.md`, read 2026-12-11), so both now say that, with its
sizes: a 66-byte key, a 134-byte nonce pair, a 66-byte partial signature. The
draft's key is one byte shorter than the 67 this design's size tables assume;
the tables were not recomputed. Added a variant to the design draft, marked as
a sketch and not adopted: MuSig2 for the second-level HTLC transactions in the
ECC half, with the nonce flow, the per-turn cost and the sighash question. Its
figures are arithmetic. Issue 8 is unchanged on the tracker.

## [2026-12-11] change | Two spec diagrams did not render on GitHub

Figures 2 and 3 of `docs/spec/turn-protocol.md` had a semicolon inside a
note, which GitHub's mermaid parser reads as the end of the statement. The
two notes now use a comma. The local `mmdc` accepted the old text, so a pass
there does not show that a diagram renders on GitHub. All ten mermaid blocks
in the repository render with `mmdc` after the change, and none has a
semicolon inside a statement.

## [2026-12-11] change | A spec of the channel: keys, outputs, transactions, messages

Added `docs/spec/channel.md`, a BOLT-style description of the channel type
laid out like the simple taproot channels extension BOLT: the assumed
base-layer forms, the two key sets, the three-leaf funding tree, the
commitment and second-level transactions with every leaf script and tree
shape, the witness of every spend, the fields of each channel message with
sender and receiver requirements, what is signed and verified on each update
tied to the turn protocol's rules, the commitment number as the leaf index,
closing, fee bumping and the three signature modes. It transcribes
`docs/design.md` and cites the turn protocol for the update rules. Where the
design draft is silent the text picks the form nearest BOLTs pull request 1330
and marks it provisional; section 16 lists 18 such choices and section 17 lists
18 open points with their issues. Sources read for it: the saved diff of pull
request 1330 up to its test vectors, pull request 995's diff compared against
it, and the key and size statements of the libp521 drafts at `7dc20ce`.
Nothing was built: no script, transaction or message code exists, and the
sizes are the design draft's arithmetic. The five mermaid blocks render with
`mmdc` and none has a semicolon. The index and the overview link the new page.

Writing it found points the design draft does not settle and that have no
issue: how the signer learns the owner's `per_commitment_hash` and the owner's
own HTLC key, what the per-commitment HTLC key's derivation hashes given that
the transactions it signs depend on the key, which leaf of that key signs the
remote node's direct spend of an HTLC output, and which leaf of
`pq_funding_key` signs a closing transaction or a node's own commitment at
broadcast. They are in section 17 of the new spec and were not added to the
open-questions page.

## [2026-12-11] change | The owner's rulings of 2026-12-11: hybrid leaves, a two-leaf funding tree, a reserve

Applied seven rulings the owner made after reading the first draft of
`docs/spec/channel.md`, recorded in `docs/raw/2026-12-11-owner-rulings.md`. No
output has a leaf spent by SHRINCS signatures alone: every tree has ECC leaves
and hybrid leaves, where a hybrid leaf follows each key check with the matching
SHRINCS key check. The funding tree has two leaves, the MuSig2 leaf and the
hybrid leaf, in place of the three of 2026-12-07. Both sets of signatures are
exchanged on every update. Only ECC leaves are expected to be disabled, after
which the channel keeps the hybrid signatures, so P-521 and MuSig2 stay for its
life. The top 1,024 leaves of each funding key, a provisional number, are a
reserve for closing signatures and a node's own commitment at broadcast. Past
the last usable leaf a channel may splice or sign statelessly, and a node that
lost its counter signs statelessly at its own cost.

Changed: `docs/design.md` (the paragraph, funding output, keys, commitment
outputs, what is signed, the budget, message size, signature modes, force
close, the size tables, when ECC leaves are disabled, variants, open
questions), `docs/spec/channel.md` (rewritten throughout; 26 provisional
choices, 17 open points), the funding tree, signature modes, commitment number,
overview, chansig, open questions, owner direction and Delving pages, the
index, `README.md`, `chansig/README.md` (a note only), `docs/next.md` and a note
in `docs/stack-handoff.md`. The three signature modes became two states of one
channel, ECC leaves enabled and disabled. Five gaps of the spec draft got
provisional rules: the derivation of `pq_htlc_key` from the commitment's
contents without the keys, the remote node's direct HTLC spends signed by its
fixed `pq_payment_key`, the owner's own per-commitment HTLC key, the revocation
hash travelling with the per-commitment point, and the reserve for a node's own
commitment and for closing.

A signature is assumed to commit to its leaf, so each commitment now has two
MuSig2 partial signatures with two nonce pairs, and each HTLC two P-521
signatures and one SHRINCS signature. The witness size tables were recomputed
by a script kept outside the repository, with a 66-byte P-521 key and the
spec's tree shapes, and every row for a leaf spent by SHRINCS alone became a
hybrid row. By the same script one `commitment_signed` holds 70 HTLCs with
stateful HTLC signatures and 10 with stateless ones, where the earlier figures
were roughly 80 and 11. All of it is arithmetic and nothing was built.

Not changed: Go code, the TLA+, P and Lean models, and
`docs/spec/turn-protocol.md`. `chansig` still has three modes and `pqsig` has
no reserve, and each page that describes them now says so. The turn protocol
still speaks of the ECC half and the PQC half of `commitment_signed`, which the
channel spec maps to its ECC-leaf fields and hybrid-leaf fields.
pq-lightning-gossip's funding-key proof is stated against three leaves and was
not touched. Every mermaid block in the repository's documents renders with
`mmdc` and none has a semicolon.

## [2026-12-11] change | A diagram for every output, and the stateless spend sizes

The channel spec had tree diagrams for the funding output, `to_local` and one
generic HTLC output. It now has one for each output: `to_remote`, the offered
and the received HTLC output with the keys of each leaf and who spends it, and
the second-level output. Section 9.4 of the spec and the design draft's size
tables gain a table of the hybrid spends made by a node that has lost a fixed
key's counter, each with one stateless signature. Every such input is over
1,000 virtual bytes (arithmetic), so a restored node cannot use `to_remote` to
pay for a version 3 commitment while only hybrid leaves work. No rule changed.

## [2026-12-11] change | The turn spec and the turn taking page name the two signature sets

The turn protocol spec and the turn taking page still called the two parts of
`commitment_signed` the ECC half and the PQC half. Since the rulings of
2026-12-11 the second part is the hybrid-leaf signatures, which include P-521
signatures. Rules C4 and C7, the message table, figure 3, property P3's
description and section 11 now say ECC-leaf signatures and hybrid-leaf
signatures, and point at the channel spec for their contents. No rule changed
in meaning: C4 still binds the SHRINCS funding signature to leaf *n*, and C7
still requires every signature to verify. The property's name and the model
names `BothHalves` are unchanged.

## [2026-12-11] change | Whole-transaction sizes in the channel spec

Added section 9.5 to the channel spec: the size in virtual bytes of the
funding transaction, a cooperative close, the commitment, its fee-paying child
and the two balance sweeps, through ECC leaves, through hybrid leaves with
stateful signatures and through hybrid leaves with stateless ones, and their
totals for an open followed by a cooperative close (494, 1,248 and 6,324) or a
force close (1,019, 2,224 and 11,223). All arithmetic from section 9.4's
witness sizes, with a wallet input assumed to have `to_remote`'s tree. The
design draft does not carry these tables.

## [2026-12-11] change | Hybrid-leaf signatures are exchanged at close too

The owner ruled on 2026-12-11 that the hybrid-leaf signatures are exchanged
for closing transactions as they are for updates, and kept off chain unless
needed. The channel spec's rule CL2 said the opposite, provisionally. CL2 now
has each closing message carry a second MuSig2 partial signature for
`funding_hybrid` and a SHRINCS signature beside the ECC-leaf one, CL3 drops
the ECC-leaf set once ECC leaves are disabled, and CL4 says every close
spends reserved leaves. Provisional rows 15 and 25, the design draft's
section on disabled ECC leaves and the handoff follow. The fields have no
type numbers and no sizes were computed.

## [2026-12-12] change | PTLCs in the channel spec, design and wiki

The owner asked for PTLCs and ruled that they are an option while ECC leaves
are enabled, with the same point lock in both kinds of leaf, and that the
ledger and models record a lock kind. The channel spec gains section 19
(rules PT1 to PT21): the lock held by a P-521 adaptor signature, the offered
and received PTLC trees, the PTLC-claim transaction, witnesses, sizes,
message fields, the argument for why turn taking lets `commitment_signed`
carry the claim pre-signatures, and a walk through one forwarded PTLC. The
design draft gains a PTLCs section and a variant that was not adopted, a hash
beside the point. New wiki page `concepts/ptlcs.md`, and notes on the turn
taking, overview, open questions and owner's direction pages and in the turn
protocol's terms. Sizes are arithmetic: a claim of an offered PTLC is 502
witness bytes through the ECC leaf and 1,103 through the hybrid leaf, and a
`commitment_signed` holds 54 to 70 PTLCs. Not done: the lock kind in the Go
ledger and the models, and the adaptor signature in libp521, which is an
unmerged draft. `make doc-check` passes and the diagrams render locally.

## [2026-12-12] change | A lock kind in the ledger and the models, and the adaptor encodings

The Go ledger now records the kind of lock of each entry: `ledger.LockKind`,
`HashLock` or `PointLock`, carried by an add, kept by the table, and written
into the canonical string and so the digest, as `offerer/id=status:lock`.
`HashLock` is the zero value. `chanfsm` carries it in `AddHTLC.Lock`. The
TLA+, P and Lean models record it too, and the Lean vectors were regenerated
on purpose: 1738 recorded calls. No transition depends on the kind, and a
value past `PointLock` is not rejected by the ledger. `tla/Safety.cfg` checks
hash locks only, at its earlier state count, because both kinds with two ids
per node did not finish; every other configuration checks both kinds. The P
traces were re-recorded with seed 2.

Rerun on the merge with the PTLC documents: `make check` exit 0, `make lean`
exit 0 (30 jobs), `make tla` exit 0 with Safety 16,515,010 distinct states,
Faults 326,977 and Liveness 162,724 and the witness and six mutants refuted.
`make pmodel` exit 0: the three honest cases found 0 bugs in 2,000 schedules
each, all six mutant profiles fired their monitor, and the three traces
recorded the same on a second recording. The run changed no tracked file.

The PTLC text now quotes the encodings of the libp521 adaptor draft (pull
request 2 there, unmerged): a 133-byte pre-signature, a 67-byte adaptor point
and a 66-byte secret. A PTLC the sender offered therefore adds 913 bytes and
266 more to `commitment_signed`, and the counts of 54 and 70 are unchanged.
The pages that said the code recorded no lock kind were corrected, and the
pages that quoted 1625 recorded calls as the current count now say 1738.

## [2026-12-12] change | The libp521 adaptor draft merged

libp521 pull request 2 merged (merge commit `30167dc`), with a second
completion method that checks its result, `AdaptVerified`. The pages that
called the adaptor signature an unmerged draft now say it is a merged draft
with no security proof. The encodings are unchanged.

## [2026-12-12] change | A Lean package on btclean, with the message codecs

Added `docs/formal/chain`, a second Lake package (library `PqChain`, Lean
4.34.1) that requires btclean at `57cb0a0`. It holds codecs of the spec's
primitive encodings, BOLT 1's TLV stream (recalled, not re-read), every TLV
of types 2 to 72 and the TLV sets of six messages, each with round-trip and
canonical-decoding laws, and the size of a whole `commitment_signed`. `make
chain` builds it (845 jobs, exit 0 on a rerun) with an axiom audit, and is
not part of `make check`. `doc-check` and `fmt-check` now skip `.lake`
directories. The existing dependency-free Lean project is unchanged.

The counts of 70, 10 and 54 are now theorems. Lean's sizes corrected two
statements of the spec, which were hand arithmetic: 1,423 + 911n holds only
from the second HTLC on (1,417 bytes with none, 2,330 with one), and a
message with b sender-offered PTLCs is 1,431 + 1,179b, since the two claim
fields carry 8 bytes of type and length that the spec left out. Sections 13
and 19.7 now quote the computed figures. Open: the spec says the commitment
signature is "about 855" bytes in places and uses 853 in the size tables.
The package's README lists what the spec left unsaid about the wire format
and what the model chose.

## [2026-12-12] change | The spec split into four documents and two appendices

`docs/spec/channel.md` (1,997 lines) and `docs/spec/turn-protocol.md` (609
lines) were replaced by `docs/spec/README.md` and six documents:
`01-turn-protocol.md` (the turn protocol, with its section numbers kept),
`02-funding-and-messages.md` (feature bit, keys, the funding key's leaves,
TLVs, establishment, `commitment_signed`, `revoke_and_ack`, reestablish,
closing), `03-transactions-and-scripts.md` (base layer, trees, transactions,
witnesses, what is signed, force close, ECC leaves enabled and disabled),
`04-ptlcs.md` (section 19, restated as changes to the other three), and
appendices `appendix-sizes.md` and `appendix-open.md`. The two old paths are
stubs that map each old section to its new place, since Go, TLA+, P and Lean
comments and the raw sources name them.

Every rule identifier kept its text: a script extracted the 181 rule and
property identifiers from both trees and found the same set, with 143 bodies
identical after whitespace normalization and the rest differing only in
cross-references (section numbers, and "open point 17.*n*", which is now
"open point *n*") and in the new Lean column of the properties table.

Each rule or section now names the formal artifact that covers it, with the
name of the invariant, monitor or theorem, every name checked with `grep`:
the TLA+ and P names and mutants for document 1, the Lean ledger and leaf
theorems for P1 to P5, S2 and LF1 to LF2, and the Lean package on btclean's
field codecs, schemas and size theorems for the TLVs and appendix A. Sections
with nothing formal say "no formal model yet": all of document 3, the key
derivations, the reserve, the funding flow and closing. The README states the
standing of each kind of evidence.

The reasons for the nine points the turn protocol settles moved to the design
draft as "Points the turn protocol settles"; the PTLC replay argument was
added to its PTLC section. The hash-beside-the-point variant, the leaf-reuse
argument and the notes on `chansig`'s modes were cut from the spec, since the
design draft already has them. Inbound links in the wiki, the index, the
handoff, the design draft, the README, AGENTS.md and the package READMEs now
point at the new files; anchors were checked by a script, since `make
doc-check` does not check them. All 15 mermaid diagrams render with `mmdc`.
The READMEs and comments under `docs/formal/` and in the code still cite old
section numbers of `channel.md` and were not changed.

## [2026-12-12] change | Seven contradictions in the spec resolved, pending review

The owner asked that seven contradictions in the spec be resolved and the
reasons written down for review. Each resolution is provisional and none is a
ruling. [Appendix B, section 4](spec/appendix-open.md#4-resolutions-of-2026-12-12)
has an entry for each: the contradiction, the resolution, the reasons, the
alternatives, what changed and what undoing it takes.

In short. Rules C4 and MC3 bind a stateful signature to leaf *n* and name
rules LF7 and LF8 as the cases in which the signature is stateless. Rule BL6
assumes a SHRINCS signature takes the sighash flags of a P-521 signature,
which MC5 and HT6 rely on. The closing messages have their own TLV tables in
document 2, section 4.1, with a hybrid set for each closing transaction in
types 45 to 47 and the second session's nonces in types 48 and 62.
`turn_unfinished` is type 74 of `channel_reestablish`, a flag with no value.
Rule U4 cites the fragment of BOLTs pull request 867 it replaces, whose diff
was fetched again with `gh pr diff 867 -R lightning/bolts`; pull request
1330's diff was fetched the same way for the closing fields.

Two resolutions changed sizes. A stateful SHRINCS signature of a balanced
tree of depth d is 531 + ceil(d/8) + 16d bytes, where the design draft had
533 + 16d: 854 at depth 20 and 644 at depth 7, where the documents had 853,
"about 855" and 645. The formula is the one `TestSignatureSize` in `pqsig`
checks, and one run on 2026-12-12 on an Apple M4 Max with Go 1.27.3, with a
test that was not kept, measured 548, 564, 644, 660, 677, 789, 806 and 854
bytes at depths 1, 2, 7, 8, 9, 16, 17 and 20. The witness tables take the
owner's HTLC signature at depth 7, 644 bytes, where they had 565. The witness
and transaction tables of appendix A and of the design draft were recomputed
by a script that first reproduced every figure of the earlier tables from the
earlier sizes; it is not in the repository. A second-level witness through
the hybrid leaf is 1,896 bytes for HTLC-timeout and 1,970 for HTLC-success,
and a funding spend through the hybrid leaf 2,051.

The Lean package on btclean follows. Its size theorems are restated for 854
and 644: a `commitment_signed` is 1,424 + 910 n bytes from two HTLCs on and
holds 70, 10 with stateless HTLC signatures, and 54 PTLCs the sender offered
(`csLen_htlcs`, `htlc_capacity`, `stateless_capacity`,
`sender_ptlc_capacity`). `csLen_htlcs_855` and `htlc_capacity_855` are
removed. It gains a flag value, the two hybrid closing sets, the schemas
`ShutdownTlvs`, `ClosingCompleteTlvs` and `ClosingSigTlvs`, and the flag in
`ChannelReestablishTlvs`, with examples and audit entries. `make chain` exits
0, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.

The rule identifiers are the same 181 as before, by the script of the spec
split, which reports fifteen more bodies as changed than it did before (BL6,
C4, CL1, CL2, CL3, E2, HT6, KY10, LF6, LF8, MC3, MC5, ME2, SG2, U4); LF7
changed as well and was already counted for a cross-reference. No Go code and no TLA+, P or Lean
ledger model changed. `make check` exits 0. No mermaid diagram changed.

## [2026-12-12] change | Every output tree and transaction in Lean

The Lean package on btclean now states every output tree of the channel
(`PqChain.Script`) and every transaction (`PqChain.Tx`) on the base-layer
model that merged into btclean (pinned at `ada695c`). Each tree has a
theorem saying exactly which spends the model's rule accepts, under a
binding hypothesis on the tree's hashes, and one for the rule with ECC leaves
disabled. `make chain` exits 0 (2133 jobs) and `make check` exits 0 on a
rerun. Nothing in it is about security.

Every script and proof length of the spec matches. Lean reproduces every row
of the witness and transaction tables from the sizes the appendix assumes.
The sizes of the transactions the model builds are larger by one byte for
each SHRINCS signature (a sighash byte, rule BL6) and one byte for each
P-521 signature with a non-default sighash flag (rules HT6 and PT13).
Appendix A says so and keeps its tables, and document 3 now says what the
Lean package covers. Found while building: the anchor rule CT9 does not say
what happens to a trimmed sum above 240 satoshi, and the spec gives no
version, lock time or sequence for the funding, closing and sweep
transactions. Every theorem that mentions the base-layer rule inherits one
`bv_decide` certificate axiom from btclean's `CompactSize`, which the audit
lists.

## [2026-12-12] change | The channel's on-chain properties in Lean

The Lean package on btclean has a third layer, `PqChain.Props`, on top of
the spend theorem of each output. It states whose signatures every accepted
spend of each output carries, by role, the owner's delay, revocation, the preimage and the expiry of an HTLC,
what a signature of hash type `0x83` fixes, that a PTLC claim reveals the
adaptor scalar, and the forms with ECC leaves disabled. Every theorem says
what an accepted witness contains. None says who can produce one, and
nothing in it is about security: unforgeability, hash resistance and the
hardness of discrete logarithms appear only as named hypotheses and in the
README's column of what a reader must add.

`make chain` exits 0 (2144 jobs). The audit module fixes the axioms of 83
names: Lean's three and the one `bv_decide` certificate inherited from
btclean. The adaptor signature scheme is an interface whose two laws are
hypotheses, compared field by field with libp521's Lean theorems in the
README. Not done: a model of knowledge, key derivation, the chain's
enforcement of lock times, a SHRINCS signature made in advance, and a proof
that libp521's byte-level functions satisfy the interface. The README lists
six points the properties showed about the specification, among them that
the timeout of an offered HTLC is locked only by the remote node's
signature, and that the trees do not bound `to_self_delay` to 16 bits.

## [2026-12-12] change | Review fixes to the channel's on-chain properties in Lean

An independent review of the statements of `PqChain.Props` found one
hypothesis that no real signature scheme satisfies, and three places where
a statement or its wording claimed more than it proved. All are fixed.

`OnlySigned`, the hypothesis of second-level binding, said that no
signature at all verifies under the remote node's HTLC key on another
message of the spend. A Schnorr signature exists for every message, so the
hypothesis was false of the real scheme and the four theorems under it were
vacuous. It is now a statement about the items of the witness at hand, and
a `#guard` on the toy channel shows it holds of an HTLC-timeout transaction
with a fee input added, with one item that does verify, and fails against a
different transaction. The three theorems about built transactions
concluded the output's whole list of paths, which holds of any accepted
witness. They now conclude the one path the builder takes, from the leaf
index it chose, through a new module `Props/Built.lean`. `RevealsScalar` is
equivalent to `VerifiesP521` for every adaptor interface, which is now a
theorem (`revealsScalar_iff`) and is said in the README, and a new theorem
`VerifiesP521.reveals_presigned` names the hash type `0x83`, the pre-signed
transaction and the point. Titles that said "who can take" an output or
"waits for the expiry" now say what the theorems state. The README says
that `Output.Binding` is strictly false of a 256-bit hash and stands for
"no collision is found".

`make chain` exits 0 and `make check` exits 0. The audit fixes the axioms of
89 names: Lean's three and the one `bv_decide` certificate inherited from
btclean.

## [2026-12-12] change | The output trees as merkleroot blocks

The Lean package on btclean now writes every output tree in btclean's
surface syntax for a base-layer output, the `merkleroot` command, which
btclean merged in pull request 60. The pin moved to
`bb31a2a2dfe7d7f73dbbe341cc937ac28e31d2cb`. `PqChain/Script/Trees.lean` is
seven blocks: `funding`, `toLocal` and `offeredHtlc` are btclean's, used by
import, and `toRemote`, `receivedHtlc`, `offeredPtlc` and `receivedPtlc`
are the package's, with the specification's leaf names. The second-level
output is the `toLocal` block and the PTLC-claim output the `toRemote`
block. The scripts of each block's leaves are printed by `#script` and
checked by `#guard_msgs`.

The received success leaves use a hash check that btclean's `sha256` word
does not produce when it is not last (btclean issue 61). The package's own
fragment became a word of the vocabulary, `sha256EqualVerify`, so no tree
was left in core form.

The new module `PqChain/Script/Core.lean` applies the blocks to the key
records and keeps every earlier name, each with a lemma by `rfl` that it is
the term in core constructors the package had, so no script changed and
every theorem of `Script`, `Tx` and `Props` is stated as before, with four
exceptions that follow from one change. A six-leaf block builds
`branch(revoke, branch(timeout, success))` in each half where the earlier
term was `branch(branch(timeout, success), revoke)`. Two new theorems,
`htlcTree_root_eq_spec` and `htlcTree_mem_proofs_iff_spec`, show the root
and each leaf's proof are those of the earlier shape. The order of the
leaves in the tree is the block's, so `htlcTree_proofs`, `offeredHtlc_leaf`
and `offeredPtlc_leaf` are stated in the new order, and `secondLevelLeaf`,
`ptlcClaimTx` and the tests name the leaves by their new indices.

The key types are btclean's `P521Key`, `ShrincsKey`, `Hash256` and
`LockValue`. `PqKey`, `Digest` and `LockTime` are abbreviations, used only
in `PqChain.Props`.

`make chain` exits 0 (2192 jobs) and `make check` exits 0. The audit of
`PqChain/Script/Axioms.lean` fixes 135 names, 50 of them new: the four
blocks, their generated theorems, the new word and the lemmas of
`Core.lean`. Each list is Lean's three, with the one `bv_decide`
certificate inherited from btclean where the theorem mentions the rule.
The theorems the command generates for each block are not yet used by the
package's own spend theorems. Nothing here says the channel is secure.

## [2026-12-12] change | The channel as a state machine in Lean

The Lean package on btclean has a fifth layer, `PqChain.Flow`: the
channel's life as a state machine. Its states are `unfunded`, `funded`,
`closed` and `published`, and its thirteen steps are `fund`, `update`,
`close`, `forceClose`, `publishRevoked`, `sweepLocal`, `sweepRemote`,
`secondLevel`, `remoteSuccess`, `remoteTimeout`, `ptlcClaim`, `punish` and
`bump`. Every step that publishes a transaction is labelled by the function
of `PqChain.Tx` that builds it. `PqChain/Flow/Machine.lean` is the file to
read.

Proved, for every run from `unfunded`: each transaction's inputs name
outputs that an earlier transaction of the run created, with the same tree
and amount, and the base-layer rule accepts the built witness
(`Run.accepted`); no step creates value, and a whole life from funding to
a closed or resolved channel balances (`Run.value`, `Run.whole`); every
unspent output is an output of a transaction of the run (`Run.lineage`).
Each resolution step's witness takes the path of `PqChain.Props` the step
is for (`fire_path`), and any accepted spend of a channel output is on one
of that output's paths (`Kind.paths`, with `funding_paths` for the funding
output, which `PqChain.Props` did not cover). The revocation hand-off is
stated as data (`update_hands_over`, `publishRevoked_secret`,
`punish_needs`).

The layer imports the ledger model of `docs/formal/lean`. That package
pins Lean 4.36.0 and this one Lean 4.34.1, btclean's pin, so
`docs/formal/chain/lakefile.toml` declares a second library whose sources
are the ledger model's, which compile unchanged under 4.34.1. Nothing
under `docs/formal/lean` changed. `ofLedger` gives each party's commitment
from a ledger, with the amounts, payment hashes and expiries the Go ledger
does not hold taken as terms. The outputs of the commitment transaction
are the ledger's balances and live entries (`outputs_iff`), the commitment
number in the transaction is the ledger's height (`commitmentNumber_tx`),
and the outputs and the fee add up to the funding amount
(`outputs_conserved`) under the hypothesis that no balance is negative,
which no ledger rule gives.

Four runs on the toy channel are `#guard`s, through ECC leaves and through
hybrid leaves: a cooperative life, a unilateral close by each node with
every output resolved, and a revoked commitment published and punished.
Ten more checks are steps the machine refuses.

Choices where the specification is silent, recorded in the README: the
version, lock time and sequence of the funding, closing and sweep
transactions stay fields of the action, since the Go code builds no
transaction; the fee of a commitment transaction is a dust balance and the
trimmed amounts beyond the anchor's cap; `close` requires that no entry is
pending; `update` is one whole turn.

Not done: no model of what a party knows, no unforgeability, no chain, no
time and no network. No theorem says a step exists for each output of a
published commitment. The message flows are not modelled. The states
inside a turn, and the tie between the two nodes' ledgers, are not here.

`make chain` exits 0 (2208 jobs) and `make check` exits 0. The audit of
`PqChain/Flow/Axioms.lean` fixes 22 names. Each list is Lean's three, with
the one `bv_decide` certificate inherited from btclean where the theorem
mentions the rule. Nothing here says the channel is secure.

## [2026-12-12] change | Review fixes to the channel's state machine in Lean

An independent review of `PqChain.Flow` found four problems, fixed here.

The machine could spend one outpoint twice. A fee-paying child could take
an unspent channel output, or the anchor's own outpoint, as its wallet
coin, and a funding transaction could spend one coin twice; the value
identity then counted an amount twice. A state is now a phase and the
list of outpoints spent so far, and a step is refused when two of its
inputs name one outpoint, when an input was spent before, or when a
wallet coin names an unspent channel output (`Move.Fresh`).
`Run.no_double_spend` says the inputs of all the transactions of a run
are pairwise distinct outpoints, with no hypothesis.

An `update` could install again the commitments it revoked, or go back in
commitment number, so a current commitment could be published and
punished with a secret the channel held. `update` now requires each
commitment number to advance by one, as the Go ledger does
(`ErrWrongHeight`), and each new `per_commitment_hash` to be unused.
`Run.current_unrevoked` and `forceClose_unrevoked` say no secret the
channel holds hashes to a current commitment's `per_commitment_hash`.

`Active` was false of the toy rule, because the toy SHRINCS scheme
accepted the empty signature under the empty key. The scheme now refuses
a signature under 49 bytes, `PqChain.Tx.Tests.active` proves `Active` for
the toy rule with every flag set, and no earlier check changed. The
README now lists which hypotheses the runs instantiate and says that a
tree's binding hypothesis is not one of them.

The two nodes' commitments could disagree. `fund` and `update` now
require `Mirror`: mirrored balances and the same entries with the
direction flipped, before dust and trimming. `mirror_ofLedger_idle`
shows the two commitments of a ledger between turns satisfy it, from the
ledger model's invariant. The closing amounts are still not tied to the
balances, and the step table says so in the row, with the rule citation
narrowed.

The reviewer's counterexamples are refused steps in
`PqChain/Flow/Tests.lean`, which now has nineteen. `make chain` exits 0
(2208 jobs), `make check` exits 0 and `make lean` exits 0. The audit of
`PqChain/Flow/Axioms.lean` fixes 31 names. Nothing here says the channel
is secure.

## [2026-12-12] change | An entry page for the formal work, and references brought in line with the split spec

Added `docs/formal/README.md`, the page a newcomer is sent to. It has a
table and a diagram of the layers (the prose spec, the base-layer rule and
LeanScript in btclean, the wire codecs, the output trees, the transactions,
the witness-content properties, the state machine, the ledger model with
the calls recorded from Go, the TLA+ model, the P model and the Go code),
with what each checks, how it is tied to its neighbours and the command that
checks it; four files to read in order, each with an excerpt copied from the
source; a table of the headline results with their hypotheses and kinds; a
table of what no layer covers; and the commands. A script compared each
excerpt with its source file and found each one verbatim, and the diagram was
rendered with `mmdc`. The page is linked from the top README, the index, the
spec README, the overview, the verification layers page and the handoff.

References left from before the spec was split on 2026-12-12 were fixed, each
after its target was read. In comments: `docs/spec/turn-protocol.md` became
`docs/spec/01-turn-protocol.md` in `ledger`, `chanfsm`, `chansig`,
`tla/TurnProtocol.tla` and the P model; in `PqChain/Wire/Prim.lean` section
4.4 of `channel.md` became the "Encodings" section of the spec README and
section 19.2 became document 4, section 2; in
`PqChain/Wire/CommitmentSigned.lean` `channel.md` became document 2 and
section 10.1 its section 4; in `Amounts.lean` "section 11" names its
document. In pages: the chain README's "sections 6, 7, 8 and 19" became
document 3, sections 3 to 5, and document 4, section 5, and its bare section
numbers name their document; the Lean README, the stack handoff and four
wiki pages (pqsig, reconnection, turn taking, open questions) link the
section they cite. No definition, theorem, rule or model logic changed. Left
as they are: the `sources:` lines of the spec documents, which name
`channel.md` and `turn-protocol.md` as what each was split from; the raw
pointers, which are never edited; and earlier entries of this log.

Pages that described the Lean package on btclean as partial were corrected:
the chain README's opening, which said the package held one layer and built
no transaction, and its layout table; the spec README, which said nothing
formal covered document 3 and that scripts, transactions and flows were not
started, and which now has a row for each of the three later layers; the
coverage table and one sentence of document 4, which said the PTLC scripts
and transactions had no formal model; the index's line for document 3; the
overview; `AGENTS.md`'s layout; and the comments at the top of the `chain`
target and of `lakefile.toml`. No rule of the spec changed.

Figures corrected, each from the page or run named. The top README's TLC
counts for `Faults` and `Liveness` were those of before the lock kind
(85,486 and 42,553) and are now 326,977 and 162,724, from `tla/README.md`;
its replay figures (4162 lines, 2066 inputs, 56 turns) are now 4220, 2109 and
54, from a run of `TestPModelBridge` on this branch; its count of recorded
calls was 1625 and is 1738; its `ledger` coverage was 96.6% and is 96.7%,
from this branch's `make check`. The P model's wiki page had the same older
replay figures. The handoff said 26 provisional choices and 17 open points
where the spec README gives 34 and 18.

`docs/next.md` has a new opening, a rewritten "Where it is" and a record of
this branch's runs. Run on this branch on arm64 macOS: `make check` exits 0,
`make chain` exits 0 (2208 jobs), `make lean` exits 0 (30 jobs), `make tla`
exits 0 with the three counts above for the good configurations and
16,515,010 for `Safety`, and `make pmodel` exits 0 with 0 bugs in 2,000 schedules of each honest case
and every mutant caught. Nothing here says the
channel or the base layer is secure.

## [2026-12-13] change | A wiki page on keys, their derivation and what is exchanged

New page `docs/wiki/concepts/keys-per-state.md`, linked from the overview and
the index. It gathers rules KY1 to KY13 and the message requirements of
document 2 into one account: the fixed keys sent at open, the four values an
owner sends for each of its commitments, the two per-commitment SHRINCS HTLC
keys and why their derivations differ, and a table of what each message
carries. No rule changed. The page adds one measurement, a run of
`pqsig.GenerateKey` on 2026-12-13 on an Apple M4 Max with `GOMAXPROCS` 1:
15.5 ms at depth 1, 19.0 ms at depth 7 and 22.5 ms at depth 8. The benchmark
is not in the repository. That the constant 15.5 ms is the stateless root is
read from the library and was not checked against the SHRINCS specification.

## [2026-12-13] change | Closing leaves near the root, as a proposal in pqsig

Issue 37 proposes a layout of `pq_funding_key` in which a few closing leaves
sit on a short chain under the root, so that a closing signature is smaller
than a commitment signature. This change adds it to `pqsig` beside the
balanced layout: `GenerateKeyWithClosing`, `SignClosing`, `VerifyWithClosing`,
`VerifyClosing` and two size functions, in `pqsig/closing.go`, with tests.
Nothing else in the repository uses it, and no rule of the spec changed:
LF3 to LF5 still describe the reserve at the top of a balanced tree.

`go.mod` now pins the SHRINCS library at `b089adf4ddc2`, two commits above the
head of btcd pull request 2707, which adds the typed tree layouts
(Roasbeef/btcd pull request 40). `GenerateKey` moved to that API with no
change in the keys it makes, which the package's existing tests check.

New page `docs/wiki/concepts/closing-leaves.md`, with an entry in the index
and in the open questions. Sizes on it are printed by the new size functions:
at depth 20 with 8 closing leaves a commitment signature is 870 bytes and
closing signatures run from 564 to 660, against 854 in the balanced tree. The
saving on a cooperative close through the hybrid leaf, 145 virtual bytes, is
arithmetic from those sizes and from appendix A's 651, and was not measured on
a transaction. The benchmark tables in `pqsig/README.md` were taken at the
earlier commit and were not repeated. Nothing here says a joined layout is
secure: the SHRINCS specification prescribes only its two shapes.

## [2026-12-13] change | Pin SHRINCS at the head of btcd pull request 2707

Roasbeef/btcd pull requests 40, 41 and 42 merged into the branch of btcd pull
request 2707, whose head is now `9cb41d9b5878`. `go.mod` pins the library
there, which brings in the optimization pass and the keys with one path
disabled. Nothing in this repository uses either yet, and no code here
changed. `pqsig/README.md` and the source page for pull request 2707 now name
the new commit. The benchmark tables in `pqsig/README.md` and the keygen cost
on the cost-of-signing page were taken before the optimization pass and were
not repeated, so they overstate the cost now.

## [2026-12-14] change | SHRINCS in the Lean package: signer, sizes, closing leaves, vectors and a real run

The row "SHRINCS itself" of `docs/formal/README.md` said no layer modelled
SHRINCS. btclean pull request 64 adds a transcription of btcd's SHRINCS
signer for its `Join` layouts and one-sided keys, with a proof that the
reference's `shrincsVerify` accepts every signature it makes, and the
signature sizes. `docs/formal/chain` now pins btclean at the head of that
pull request, `79d6c2a6`, and adds `PqChain/Shrincs`:

- `Schemes`: the base-layer rule with `shrincsVerify` as its SHRINCS check,
  under a context string given as an argument; the run uses `pqsig`'s
  placeholder. This is a choice of this package, recorded in the chain
  README.
- `Sizes`: 531 + ceil(d/8) + 16 d and 5,777 proved of the signer's
  signatures, so `htlc_capacity_signed` states the bound of 70 HTLCs with no
  size assumed. With closing leaves the commitment signature is 870 bytes at
  depth 20 and the bound is still 70 (`htlc_capacity_closing`). Appendix A
  is unchanged.
- `Closing`: `pqsig`'s closing-leaf checks, with theorems that a closing
  signature is never accepted as a commitment signature and the reverse.
- `Vectors` and `gen/shrincs`: 43 signatures from 10 keys made by btcd's Go,
  which `lake exe pqchain-shrincs` reproduces byte for byte.
- `Run`: the channel's transactions with real SHRINCS signatures, 27 checks.

The last run of `lake exe pqchain-shrincs` printed 43 vectors with 0
failures and 27 channel checks with 0 failures, in 89 seconds of wall time.
`make chain` now runs it and fails on stale vectors; `make chain-vectors`
rewrites them. P-521 is still a toy scheme, the other layers still take
signature verification as a parameter, and nothing here says anything about
the security of SHRINCS or of joined layouts. `docs/formal/README.md`,
`docs/formal/chain/README.md`, the closing-leaves, pqsig, overview and
verification-layers pages are updated.

## [2026-12-14] change | P-521 from libp521 in the Lean package: verification, adaptor laws, MuSig2 and keys

Added libp521's Lean package as a Lake dependency of `docs/formal/chain`,
pinned to commit `b14f9b7194f038236ec570092e85e9f7ea1f81bc` of its `main`.
Its toolchain (`v4.34.1`) and mathlib commit equal the package's, so no
toolchain change and no fork of either project was needed; the sync rule is
in the chain README. Added the layer `PqChain.Ecc`:

- `Verify`: libp521's verifier as the rule's `verifyP521`.
- `Points`, `Adaptor`, `Ptlc`: libp521's adaptor scheme as an instance of
  `PqChain.Props.Adaptor` with its three laws proved, which checks the step
  from libp521's group identities to its byte-level `preVerify` and
  `verify` that libp521 argues in prose, and the PTLC claim and success
  theorems for it.
- `Derive`: KY1 to KY3 with the hash to a scalar as the parameter
  `HashToScalar`, the revocation private key from both secrets, conditions
  under which two keys of a tree differ, `commitKeys`, and BOLT 3's
  shachain with `generate_derive`.
- `MuSig`: the funding key as libp521's MuSig2 aggregate (FO1, FO2) and the
  nonce flow of KY12 and KY13 over libp521's session functions, for one
  node, with the nonce seed derivation as a parameter. Not model checked.
- `Tests`: 30 `#guard` checks, among them BOLT 3's five shachain vectors
  (read from lightning/bolts at `191462825ae341f0a27098765c075f01ca9bc6c2`)
  and one channel with derived keys and real P-521 signatures, with
  refusals of changed witnesses.
- `Axioms`: the audit of 39 theorems and definitions; no new axiom.

`make chain` passed with 3227 jobs and `make check` passed. Updated
`docs/formal/README.md`, `docs/formal/chain/README.md`, the rule maps of
spec documents 2 and 3 and the spec README's table of formal artifacts, the
wiki pages on PTLCs, keys, the funding tree, open questions and the
overview, and added the implementation page
`docs/wiki/implementation/p521-lean.md`. Nothing here says the channel is
secure: libp521's constructions are drafts with no security proof.
## [2026-12-14] ingest | BIP 431 and BIP 433

Read BIP 431 (TRUC transactions, Draft) and BIP 433 (pay to anchor,
Deployed) at commit `c1adae92e056679a24d0849d46a9909e5f3cbf93` of
bitcoin/bips. New pointer `docs/raw/2026-12-14-bip-431-433-truc-p2a.md` and
source page `docs/wiki/sources/bip-431-433.md`, both in the index. The open
question on fee bumping said the 1,000 virtual byte child limit was
recalled and not re-read; rule 5 of BIP 431 gives 1,000 at this revision,
and the page now cites it. No claim of the repository contradicted either
text.

## [2026-12-14] change | The channel on a chain: blocks, timing and relay

New layer `PqChain.Chain` in `docs/formal/chain`, which closes most of the
row "The chain and time" of `docs/formal/README.md`. It connects the
channel's transactions to btclean's consensus model at the pinned commit;
no change to btclean was needed.

- `Block.lean`: the base-layer rule as a soft fork on `BlockConnects`
  (`PqBlockConnects`, `PqValidChain`, the checker `checkPqValidChain` and
  `checkPqValidChain_iff`), what one block says (BIP68, `IsFinalTx`, the
  base-layer rule, and `coin_height_le`), and `ValidChain.spend_unique`.
- `Timing.lean`: `toLocal_confirms_after_delay`, `revocation_first`, the
  HTLC windows (`receivedHtlc_timeout_after_expiry`,
  `htlcTimeoutTx_after_expiry`, `htlcSuccessTx_final`) and
  `funding_spent_once`. Miner inclusion and which coin a spend reads are
  the named hypotheses `IncludedWithin` and `ToLocalAt`.
- `Policy.lean`: fees and BIP 431's rules 3 to 6, and
  `stateless_input_over_child_limit`, the 1,444 virtual bytes of a
  stateless SHRINCS signature against the 1,000 virtual byte child limit.
- `Life.lean`: run 4 of the state machine on a chain of 112 blocks after
  genesis that the checker accepts, with the delayed sweep refused by BIP68
  1 and 143 blocks after the commitment and accepted at 144, a conflicting
  commitment refused, and a bad base-layer witness that Core's rules accept
  and the soft fork refuses.
- `Axioms.lean`: the audit of 27 theorems. The theorems about blocks carry a
  second `bv_decide` certificate of btclean's CompactSize codec,
  `encode_head`, through btclean's transaction codec. btclean's audit
  admits it, and this package adds no axiom.

Pages changed: `docs/formal/README.md` (the layers, the diagram, the
headline results, the row of what is not covered and the axiom sentence),
`docs/formal/chain/README.md` (a new section and the bullets that said
there were no blocks), the overview, the verification layers page, the open
questions and the index. Run on arm64 macOS on 2026-12-14: `make chain`
exits 0 with 2301 jobs. Nothing here says the channel or the base layer is
secure.
## [2026-12-14] change | chansig on P-521 MuSig2, without modes

`chansig` now makes the signatures of section 7 of document 3 for the two
leaves of the funding tree. `Node.Sign` makes a MuSig2 partial signature with
its nonce for `funding_ecc` and for `funding_hybrid`, over two messages the
caller passes, and a SHRINCS signature of leaf n over the `funding_hybrid`
message. `Verify` checks all three and `Complete` also returns the two
completed 132-byte signatures under P_agg. The P-521 arithmetic is libp521's,
pinned at b14f9b7. The three modes (ECC, PQC, Hybrid) and the secp256k1
stand-in are gone. In `chanfsm`, `SignerOf`, `VerifierOf` and
`DigestMessages` replace the old adapter, and the simulation runs one
configuration; under the race detector it runs 32 seeds instead of 100, and
`chansig`'s `TestRapidRoundTrip` is skipped there.

Nonces are derived, never drawn. The owner's verification nonce for a height
and a leaf comes from its seed, the height and the leaf (rule KY13). The
signer's signing nonce also takes its key, the message and the owner's nonce,
which is BIP 327's deterministic signing for the last signer. KY13 and MC2 as
worded forbid a derived signing nonce; the `chansig` README records this as a
choice that has not been ruled on. The tags of the nonce hashes and of
`DigestMessages` are placeholders.

The pages that described the three modes were updated: the index, the
handoff's table and rulings, the rule maps of documents 2 and 3, the paragraph
after SG4, appendix B's point 9 and the formal README. From `make check` on
the branch, on an Apple M4 Max under outside load: `chansig` 98.3% coverage
(95.7% before) and `chanfsm` 97.8% (97.6% before), exit 0.

## [2026-12-14] change | Go builders for the wire, the trees and the transactions, with vectors from Lean

Three new Go packages follow the Lean package on btclean. `pqwire` encodes
and decodes the TLVs of the nine messages `PqChain.Wire` covers, with a strict
decoder that accepts one canonical form and a lenient one that drops unknown
odd types. `pqscript` builds every output tree's leaf scripts, control-block
proofs and Merkle root. `pqtx` builds every transaction `PqChain.Tx` builds,
computes the BIP 341 signature hash with the leaf extension, and assembles
witnesses with a satisfier that follows btclean's. Unlike Lean's, the
satisfier does not verify the signatures its signer returns and does not
check the 1,000-item stack bound; `pqtx/doc.go` says so.

A Lean executable, `docs/formal/chain/Vectors`, writes the vectors the Go
tests read: `wire.json` (616 TLV inputs, of which 57 the strict decoder and
95 the lenient one accept, and 20 whole `commitment_signed` messages, 4
accepted), `script.json` (13 cases, 117 trees, 494 leaves) and `tx.json` (9
scenarios, 161 builder calls, 123 built and 38 refused). The toy channel of
the Lean tests is one case of each; the rest come from fixed seeds. The Go
tests reproduce every vector byte for byte and refuse exactly the inputs and
builder calls Lean refuses. `make vectors` rewrites the files, and
`make vectors-check`, which `make chain` now runs last, fails if they are
stale. A run with one vector edited exited 2, and 0 after it was restored.
No Lean definition changed.

Every rejecting check in the three packages was replaced in turn by a false
condition and a test failed, except checks that only pass on an error from a
call; unit tests were added for the checks the vectors did not reach. New
wiki pages cover the three packages and the vectors, and the formal README,
the rule maps of documents 2, 3 and 4 and the handoff name them. Nothing ties
the builders to the state machine yet.
## [2026-12-14] change | Signature reductions in VCVio, and the two rows they close

New Lean workspace `docs/formal/vcvio`, on VCVio at commit `a67dc14a` and
libp521 at commit `b14f9b71`, with its own toolchain pin (Lean 4.36.0) and a
`make vcvio` target that is not part of `make check`. It states the channel's
unforgeability results as reductions with bounds, each with its model:
P-521 EUF-CMA imported from libp521 at `qS = updates * perUpdate + extra`;
SHRINCS's stateful path (WOTS+C under a balanced FXMSS tree) as an instance
of VCVio's GXMSS, standard model; its stateless path as SLH-DSA in the
random oracle model; the binding of each path to the other's root; and a
channel game (`channel_reduction`, `channel_ecc`, `channel_pq`) in which a
winner yields a forger or a SHA-256 collision. The collision term replaces
the `Output.Binding` hypothesis within the game; the chain package's
theorems still take it. An axiom audit checks 38 theorems. Vectors: 8
SHRINCS reference signatures from btclean and 4 BIP 341 trees, 86 `#guard`s
in all. `docs/formal/README.md` gains the layer, three headline rows and the
command, and its rows "Knowledge and unforgeability", "The Binding
hypothesis" and "SHRINCS itself" are rewritten. What remains open is listed
in `docs/formal/vcvio/README.md`: one key per game, the stateful path not
composed into the channel game, three independent oracles where SHRINCS uses
one SHA-256, GXMSS's signer randomness, the balanced tree only, and the
definitions restated from btclean and the ledger. The run of `make vcvio`
made for this change used an existing build directory and built 8262 jobs;
a fresh build was not timed.

## [2026-12-14] change | Reconcile pages after merging the wave-1 pull requests

Pull requests 38, 40 to 49 were merged together. Each was written against
main as it stood, so the merges combined their rows in `docs/formal/README.md`,
`docs/formal/chain/README.md`, the overview, the index, the verification
layers page and the spec's coverage tables. Three statements that one pull
request made stale for another were corrected: the README's limits now say
that `pqscript` and `pqtx` build the trees and transactions and that the ECC
half is P-521 MuSig2; the PTLC page no longer says no Go code builds a
script; and the comment of `PqChain/Ecc/Verify.lean` no longer says no layer
models SHRINCS. The `make vectors-check` and `make vectors` rows, which
pull request 43 had put in the layer table, are in the table of gates.

## [2026-12-14] change | Build the Vectors emitter from a clean tree, and move the SHRINCS vectors

After the wave-1 merge, `make vectors-check`, the last step of `make chain`,
failed in a fresh worktree with a missing object file for `Vectors.Wire`.
The `Vectors` library named only `Vectors.Main` as a root, and Lake builds
only the modules a library claims, so the modules it imports were never
built; the worktree pull request 41 was tested in still had their object
files from an earlier build. The library now has `globs = ["Vectors.+"]`.

Separately, pull request 48 put `vectors/shrincs.csv` in the Lean package and
pull request 41 put the modules `Vectors/*.lean` there: two directories that
differ only in case, which a case-insensitive file system holds as one. The
SHRINCS file is now `docs/formal/chain/data/shrincs.csv`, its contents
unchanged, and the Makefile, `ShrincsMain.lean`, the module comments and the
READMEs name the new path.

## [2026-12-14] change | Bound what a node offers, and tie the amounts to the transactions

The "Amounts" row of the gap table in `docs/formal/README.md` said that the
Go ledger holds no amounts, that the Lean model proves a negative balance
reachable, and that the state machine has whole satoshis, no reserve and
closing amounts tied to nothing.

The Lean ledger model gains `PqChannels/Ledger/Bounds.lean`: BOLT 2's bounds
on `update_add_htlc` (a positive amount, `htlc_minimum_msat`, the reserve at
a fee rate of 0, `max_accepted_htlcs` and `max_htlc_value_in_flight_msat`)
as a layer over the ledger's steps, each value a field of `Limits` because
the spec leaves amounts out. `nonneg_reachableA` and `conserved_reachableA`
prove that in every state reachable with the bound no balance of the node's
commitment, its record of the peer's or its in-flight commitment is
negative, and that the total is conserved. `negative_balance_reachable`
stays as the mutant with the bound removed. Removing each test of the
bound in turn fails the build (lean README, "Checks that the checks bite").

In the chain package, `PqChain/Flow/Ledger.lean` reads the model's amounts in
millisatoshis and rounds them down to satoshis, with conservation, the
shortfall rounding leaves (less than the number of entries plus two
satoshis) and dust trimming as theorems, and `solvent_of_reachableA`
derives the conservation theorems' hypothesis from the bound.
`Channel.Admits` now takes a total at most the funding amount, and `close`
checks `ClosePays`: the closee is paid its balance and the closer at most
its own. The rounded-off millisatoshis go to the miner, not to the anchor
CT9 describes, and the closing split is BOLT 2's simple close as recalled;
both are recorded as choices in the chain README. The Go ledger is
unchanged and the recorded calls were not regenerated: the bound is not in
`Ledger.exec`. `make lean` and `make chain` exit 0.

## [2026-12-14] change | Both SHRINCS paths and several keys in the VCVio channel game

`docs/formal/vcvio` gained six modules. `Channel/Commute.lean` proves that an
ordinary signing oracle and VCVio's synchronized signing oracle commute.
`Channel/TwoPath.lean` states the channel game for a holder with an ordinary
scheme and a synchronized one, and `channel_reduction_two` bounds it by the
two forgers' advantages and the collision finder's probability, given the
hypothesis `KeygenSwap`. `Channel/RomSync.lean` removes the random oracles
from a forger against a synchronized scheme over uniform sampling, so that
the standard-model `fxmss_bound` applies to it. `Channel/Budget.lean` carries
the query budgets. `Channel/Shrincs.lean` proves `KeygenSwap` in the random
oracle model when one key is drawn without the oracle (`keygenSwap_rom`) and
`channel_shrincs`: with both SHRINCS paths in the game and the synchronized
oracle answering only the first request at each leaf (LF1), the advantage is
at most `securityBound params.params (256 ^ 16) 2 1 qh qs` plus
`fxmssTerm d K qf (romSim (reductionY X r adv))` plus the collision term.

`Channel/Keys.lean` defines the product `power X N` of `N` independent keys
and proves, in the random oracle model and given the hypothesis `Resample`,
`unforgeableAdvantage_power_le` (the advantage against the product is at most
the sum over `i` of the advantages of `embed X i adv`) and `channel_power`.
Keys derived by public tweaks (KY1, KY2) are in no game. The one-oracle step
for SHRINCS's stateless hashes is not taken: VCVio's `RandomOracleEncoding`
and `RandomOracleRouting.evalDist_route_sum` need each typed oracle to be one
query of the single oracle, and `H_msg` (MGF1) and `PRF_msg` (HMAC) are not;
the vcvio README now states what the step assumes. The axiom audit checks 52
theorems. `lake build` in `docs/formal/vcvio` built 8274 jobs on an existing
build directory. The vcvio README, the formal README, the verification-layers
page and the module comment of `Channel/Instances.lean` were updated.

## [2026-12-14] change | What each party knows, and that a step exists

New layer `PqChain.Know` in the Lean package on btclean, eight modules
under `docs/formal/chain/PqChain/Know`. A party's view (`View`) is what it
holds (P-521 secrets, SHRINCS secrets as a seed and layout, revocation
basepoint secrets, preimages, adaptor scalars) and what it has received
(signatures, pre-signatures, per-commitment secrets, preimages), and
`View.material` computes the state machine's signing material from it with
libp521's P-521 signer and btclean's reference SHRINCS signer. `Who.lean`
proves, for every output of a published commitment, which party has a step
that `fire` takes and whose witness the rule with the real verifiers
accepts: `toLocal_owner`, `toLocal_revoked`, `toRemote_remote`,
`entry_revoked`, `offeredHtlc_remote`, `receivedEntry_remote`,
`secondLevel_owner` and `offeredPtlc_remote`; each asks the signer to sign
only the step's own signature hash (`StepSighash`), since libp521's and
SHRINCS's signers refuse some messages. For the anchor, `bump_exists` says
only that the step function returns a move. `Exclusive.lean` states who else can have signed an accepted spend
(`toLocal_taken`, `toRemote_taken`, `entry_taken` and `_pq` forms) under the
named hypotheses `NoForgeryP521` and `NoForgeryShrincs`, tied by hand to
`channel_ecc`, `channel_pq` and `channel_reduction` of `docs/formal/vcvio`.
Other named hypotheses: `SignsP521`, `SignsShrincs`, `Countersigned`, the
outpoint not spent before, lock conditions on the spending transaction, and
the hash to a scalar as a parameter. `Run.lean` runs the state machine with
real P-521 signatures from each party's view: 13 transactions for the honest
resolution of a commitment with six entries, 9 after a revocation, and four
steps refused for want of material, all by `#guard`; no SHRINCS leaf is
spent there. An axiom audit checks 29 theorems. `docs/formal/README.md`
rewrites the rows "That a step exists" and "Knowledge and unforgeability",
and gains a layer, three headline rows and diagram edges;
`docs/formal/chain/README.md` gains a section; `docs/next.md`,
`docs/wiki/overview.md` and `docs/wiki/concepts/verification-layers.md`
are updated. `make chain` exited 0 in 3 minutes 16 seconds on arm64 macOS
with a warm build directory (3357 jobs).

## [2026-12-14] change | Two nodes in Lean, the message flows on the wire codecs, and the MuSig2 exchange

The chain package has a new layer, `PqChain.Pair`, which closes three rows of
the gap table in `docs/formal/README.md`. It puts two ledger models of
`docs/formal/lean` side by side, unchanged, over a network that delivers each
direction in order, interleaves the two, drops everything in flight on a
disconnection or crash, and reconnects through `channel_reestablish`. The
states inside a turn are states of this world. Over every behaviour, with no
bound on its length, Lean proves `agreement` (P2), `one_holder` (P6) and
`never_fails` (P8), and `liveness` (P7) under the named hypothesis `Fair`:
weak fairness of each node's receive and sign, of the waiting node's request
and of reconnection, with finitely many disconnections. No step corrupts a
message, so P8 is about honest nodes; P9 stays open, since the spec leaves
forwarding out of the turn protocol.

The same world runs on bytes: each message is a typed TLV stream encoded by
`PqChain.Wire`, and `wreach_sim` proves that every world it reaches is the
encoding of one the message-level world reaches, under the parameter
`Material` with its law `Material.Opens` and the 2^64 bound `Msg.Fits`. The
funding and closing flows run on bytes (`fund_agrees`, `close_agrees`), and
`PqChain.Pair.Nonces` runs both nodes' sides of the MuSig2 nonce exchange
over libp521's session functions (`same_pairs`, and `exchange_verifies`,
which holds by libp521's checking `combine`), with
the nonce seed derivation kept as the parameter `NonceSeed`. The axiom audit
fixes the axioms of 19 theorems, each a subset of Lean's three, and 13
`#guard` runs check concrete turns, a reconnection mid-turn, both flows and
the exchange with libp521 keys.

Updated: the gap rows, the layer table and the headline results of
`docs/formal/README.md`; a new section "Two nodes" and the MuSig2 limits in
`docs/formal/chain/README.md`; "Not proved" in `docs/formal/lean/README.md`;
the Lean column of the properties table in `docs/spec/01-turn-protocol.md`;
the overview, the verification layers page, the P-521 page, the index and
the handoff.

One independent review was run before the pull request. It found that
`Material.Opens` as first stated asked the receiver to read back any height
from a finite message, which no material can do, so the byte-level theorems
held vacuously. The law now covers signatures at their digest's height,
which every signature a ledger accepts is (`SigOk`), and
`testMaterial_opens` proves a material that meets it. It also found that
the pages overstated `Fair` against the TLA+ hypothesis, `exchange_verifies`,
and the funding and closing flows; the pages now say what each proves, and
`fund_opens`, which proved only that the world starts at `World.init`, was
removed.

## [2026-12-14] change | Reconcile pages after merging the wave-2 pull requests

Pull requests 50 to 53 were merged together. The merges combined their rows
in `docs/formal/README.md`, `docs/formal/chain/README.md`, `docs/next.md`,
the overview and the verification layers page. The handoff's row for the
Lean package no longer says `Ecc` is on a branch, and it names the
`Shrincs` and `Pair` layers.


## [2026-12-14] change | Amounts and the bound on offers in the Go ledger

The Go ledger now carries an amount in millisatoshis on each add
(`Update.Amount`), keeps it on each table entry through its removal, and
writes it into the digest as `offerer/id=status:lock:amount`. A ledger holds
the channel's opening balances (`Funding`) and the limits on what each
party offers (`Limits`, with the Lean model's fields `Reserve`, `Minimum`,
`MaxAccepted` and `MaxInFlight`, each per party), from its own point of
view; `New` takes both, and the persisted state carries them. `offerOK` is
the Lean model's `offerOk`, applied after the protocol's checks in `Add` and
`receiveUpdate`, as `execA` applies it after `exec`, and refuses or fails
with `ErrCannotAfford`. No value of the bound is chosen: the spec leaves
amounts out, and the values stay owner calls.

`chanfsm.AddHTLC` carries the amount and `chanfsm.New` takes the funding and
limits. The P model has no amounts, so the replay bridge gives every add one
amount and maps digests between the two forms; it replayed 4220 lines, 2109
inputs and 54 completed turns with no divergence, as before.

The Lean replay now runs `execA` on each recorded call with the recording
node's `Limits` and `Funding`, and compares Go's balances with
`Funding.balance`. `make lean-vectors` was run on purpose: the recorded file
now holds 2137 calls, 1013 successful and 128 refused by the bound, from 36
channels. Removing each test of the Go bound in turn, and crediting the
wrong party in Go's balance, each makes the regenerated replay fail; so does
a replay that runs `exec` in place of `execA`. Each test of the bound also
has a Go unit test that fails when the test is removed, checked by removing
each in turn, and the two-node harness checks non-negative balances and
conservation after every step, over random small channels with rapid.

Updated: the "Amounts" gap row and the recorded-call counts of
`docs/formal/README.md`; the amounts section, the differences table, the
differential check and its counts, and the checks that bite in
`docs/formal/lean/README.md`; the module docs of `Amounts.lean` and
`Bounds.lean`; the ledger and chanfsm pages, the open question on amounts
(now only the bound's values), the overview, the verification layers page,
the root README, the handoff and `docs/formal/chain/README.md` with the
comment in `PqChain/Flow/Ledger.lean` that said the Go ledger has no
amounts.

One independent review was run before the pull request. It found no
disagreement between `offerOK` and `offerOk`. It found the module docs of
`Amounts.lean` and `Bounds.lean` stale, no test that a commitment differing
only in an amount has a different digest, and a harness comment that
claimed its draws reach every test of the bound, which nothing checks; all
three are fixed.

## [2026-12-14] change | SHRINCS keys of KY3 to KY11, and the leaf rule tied to a signer

Two rows of "What is not covered" in `docs/formal/README.md` said that the
SHRINCS keys' generation and counters, KY4 to KY11, were not modelled, and
that LF1 was modelled in the ledger with nothing tying it to a signer, while
the real-SHRINCS run's keys reused leaves. Four modules under
`docs/formal/chain/PqChain/Shrincs` close the SHRINCS part of both.

`Leaves.lean` says what a one-time leaf is in btclean's model of btcd's
signer, the inputs of its WOTS+C secret (`LeafId`), and proves that a valid
layout maps distinct counters to distinct leaves (`leafId_injective`).
`Signer.lean` runs a funding-key signer beside the ledger model of
`docs/formal/lean`, imported as `PqChain.Flow` imports it; the signer holds
no counter and signs each released `commitment_signed` at its height with
`LayoutKey.sign`. `funding_no_leaf_reuse` proves from
`ledger_no_leaf_reuse` that in every reachable state no leaf signs two
commitment messages (closing signatures and the reserve are outside its
log), and `same_leaf` that two signatures at one leaf are the same
bytes. `Game.lean` proves of that signer's log the `NoReuse` that the VCVio
game's `history_of_noReuse` takes as its hypothesis (`game_hypothesis`).
The two workspaces are on Lean v4.34.1 and v4.36.0, so the predicate is not
shared as a term: the definitions are matched by hand, and `noReuse_def`
states the text both have.

`Keys.lean` generates every SHRINCS key with `LayoutKey.generate`. The
derivations the spec leaves open are fields of `Params`, named parameters:
the fixed keys' seeds, KY9's hash and derivation, KY10's derivation, the
layouts, the bound `maxHtlcs` and the HTLC keys' mode. The theorems are
`fixed_no_leaf_reuse` and `lost_stateless` (KY5), `signer_leaves`,
`signerKey_of_hash` and `signer_no_leaf_reuse` (KY8, KY9, under the named
hypotheses `HashSeparates` and `SignerSeparates`), `own_unique`, from the
ledger model's `both_halves`, and `owner_leaves` and `owner_no_leaf_reuse`
(KY10, under `OwnerSeparates`), and `commitKeysOf_keys` (KY11). One finding,
reported and not decided: a layout with one leaf has no stateful leaf
(`one_leaf_stateless`), so KY8's "exactly one leaf for each second-level
transaction" cannot hold for one HTLC output; the model asks for at least
as many leaves as outputs. `KeyTests.lean` gives one value of `Params`, so
it is inhabited (the separation hypotheses are not shown to hold with it),
and `KeyAxioms.lean` fixes the axioms of the
22 new theorems.

`Run.lean` now signs each key at successive leaves from a schedule, `uses`,
and `#guard` checks that no key has a counter at two places, that each
key's counters are successive and select leaves of its layout. Two mutated
copies, one with a wallet counter repeated and one with the payment key's
chain one leaf short, each failed two guards. On arm64 macOS the binary
printed `43 vectors from btcd, 0 failures, 52188 ms` and `28 channel checks
with real SHRINCS signatures, 0 failures, 9713 ms`, in 64.82 seconds of wall
time, one run.

Updated: the two gap rows, the SHRINCS layer row, the VCVio row, the
diagram and the headline results of `docs/formal/README.md`; the SHRINCS
section, the layer table and three "not modelled" notes of
`docs/formal/chain/README.md`; section 2 and the rule map rows KY3 to KY7,
KY8 to KY11 and LF1 to LF10 of document 2 of the spec, and the formal
artifacts table of the spec README; the keys page, the P-521 page, the
`pqsig` page, the verification layers page, the overview and the handoff.

One independent review was run before the pull request. It found no error
in the theorems or the run's schedule. Its findings acted on: the pages
said "two messages" where the signer's log holds commitment signatures
only; they said the key model's example makes the theorems non-vacuous,
where it shows only that `Params` is inhabited; and two notes called LF7
open where the owner allowed both options and only how the nodes agree is
open. The pages now also say that the run's guards check the schedule, not
which place each transaction is built with, and that nothing rules out a
collision across key families.

## [2026-12-14] change | Resample proved, derived P-521 keys in the channel game

Branch `vcvio-game-keys`, cut from `main` at `3901308`. The aim was to
narrow the "Knowledge and unforgeability" row of `docs/formal/README.md`.

`PqVcv.Channel.Keys` now proves `Resample`, the hypothesis `channel_power`
carried, for every scheme in the random oracle model (`resample_rom`). The
proof uses two facts about VCVio's lazily sampled oracle: two computations
simulated against it commute (`rom_swap`, built on VCVio's
`randomOracle.evalDist_run_bind_run_swap`), and a computation whose result
is discarded can be dropped (`rom_drop`). Neither needs the key generation
to avoid the oracle, so the result covers SHRINCS's stateless path, whose
key generation queries it, as well as P-521. `channel_power` and
`unforgeableAdvantage_power_le` no longer take the hypothesis.
`resample_ecc` and `resample_pq` state the two instances.

The new module `PqVcv.Channel.Derived` covers the P-521 keys KY1 derives
by adding a public tweak to a basepoint. `TweakLaws` states the laws of the
tweak for a Schnorr Σ-protocol, and `tweakLaws_normalized` and
`tweakLaws_p521` prove them for libp521's, here and not in libp521, which is
unchanged. `advantage_untweak` proves that the EUF-CMA advantage against
the derived-key scheme equals that of the named forger `untweak adv`
against the basepoint, in the random oracle model, and
`signHashQueryBound_untweak` that the forger makes at most `qH + qS + 1`
hash queries. `channel_derived` composes this with the channel game and
libp521's reduction to discrete logarithm, and `channel_power_derived`
sums it over independent basepoints. The derived-key scheme reads the
tweak from the basepoint and the signed message, which stands for a
challenge that hashes the key; that is argued, not proved. The revocation
key, a multiplicative tweak, is in no game, and the module says why.

Not done, and still listed as gaps: the shared `pk_seed` of the two SHRINCS
paths in `channel_shrincs`, and the step from three independent oracles to
one SHA-256 in the stateless bound. A shared Lean statement for
`NoForgeryP521` and `NoForgeryShrincs` and these games was looked at and
not made: the two packages are on Lean 4.34.1 and 4.36.0, neither can
import the other, and a toolchain-neutral file could share only the shape
of the hypothesis, not the verifiers it is about. The vcvio README's new
row "The tie to `PqChain.Know`" gives the reasons.

The axiom audit now covers 68 theorems. Updated: the vcvio README (modules,
bounds, what is not covered), the gap row and the headline results of
`docs/formal/README.md`, the `PqChain.Know` section of the chain README,
the verification layers page and the index.

Gates, run on this branch: `make vcvio` exits 0, `Build completed
successfully (8276 jobs).`; `make check` exits 0, with `doc-check: ok`.

## [2026-12-14] change | Goose proofs of the pqwire decoders and the pqscript tree root

`make goose` is a new gate, outside `make check` and `make chain`. It checks
that the Goose snapshot of `pqwire`, `pqscript` and `pqtx` under
`docs/formal/chain/PqGoose` matches the Go source (`gen/goose`, built from
the Perennial commit btclean pins), builds the `PqGoose` library of the Lean
package on btclean, and fails on a `sorry` in it or on an axiom outside
`propext`, `Classical.choice` and `Quot.sound` (`PqGoose/Audit.lean`).

Proved, as Go triples checked by the package's kernel: `pqwire.ReadBigSize`,
`ReadRecord` and `DecodeStream` against `PqChain.Wire`'s decoders;
`pqscript.taggedHash` and `TapBranchHash` against btclean's hashes; and
`pqscript.Tree.subtree` and `Tree.Root` against `rootRange`, which
`rootRange_balanced` shows is the root of btclean's balanced tree. Named
hypotheses: `ErrorfContract`, `Sum256Contract` and `LeafHashSpec`. Not
proved: the `pqwire` encoders and message codecs, `TapLeafHash`, the leaf
scripts, `Tree.Proof` and all of `pqtx`.

Two Go functions were rewritten with their bytes unchanged, each in its own
commit: `taggedHash` in `pqscript` and `pqtx` hashes one concatenation with
`sha256.Sum256`, and `TapBranchHash` appends its children to a slice. The
proof of `Tree.Root` found that the Go function recurses without end on a
tree with no leaves; `wpRoot` assumes at least one, and the change to the
Go is left to the owner.

Pages changed: the gap row "The Go code", a headline row and the gates
table in `docs/formal/README.md`; the section "The Go code" and the note on
Perennial in `docs/formal/chain/README.md`; `AGENTS.md`; the root README;
the overview, the verification layers page, the chain vectors page and the
`pqwire`, `pqscript` and `pqtx` pages; and the handoff.

One independent review was run before the pull request. It found that two
named hypotheses, as first stated with the precondition `True`, could not
hold of the translated Go, so the theorems that took them held vacuously:
`fmt.Errorf` reads its arguments' slice and its package's globals, and
`Tree.LeafHash` reads the leaves from the heap. `ErrorfContract` now asks
for `fmt`'s initialisation and the arguments' slice, which the `pqwire`
proofs supply, and `LeafHashSpec` is given a resource `P` that `wpSubtree`
and `wpRoot` take under `□`. It also found that the README said Perennial
has no model of `fmt`, which is false, that `wpSubtree`'s target was
described as outside the range where the theorem asks for a negative one,
and that `make goose` ran the generator before Lake had fetched Perennial.
All were fixed.

## [2026-12-14] change | Goose proof that Go offerOK refines the Lean offerOk

Package `ledger` joins the Goose snapshot; it translated with no Go
rewritten. `PqGoose/Ledger/Abs.lean` fixes the abstraction `TableRel` from
a Go table's map to a Lean table and the amounts of `Funding`, and proves
that the Go writes of an add and a removal keep it (`TableRel.add`,
`TableRel.with`), that it holds of a new ledger (`TableRel.empty`), that a
sum over the map's keys in any order is the Lean column sum (`keys_sum`),
that `offerOk` of a fresh add is five tests on the table before it
(`offerOk_add`), and that a valid turn meets the preconditions `RemOk` and
freshness (`remOk_of_valid`, `fresh_of_okUpd`). `Ledger/Table.lean` proves
Go triples for `Table.sum`, `liveCount`, `NextID`, `set`, `with`, `apply`
and `Party.Other`; `Ledger/Offer.lean` for `covers`, `paid`, `out`,
`locked`, `PerParty.Of`, `Funding.Init` and `Ledger.offerOK`, which
`wpOfferOK` and `wpOfferOK_valid` show returns `offerOk lim f p t us u`.

The proof takes as a precondition that the Go sums `offerOK` forms do not
wrap past 2^64. That is not true of every reachable state: a table keeps
its fulfilled entries, so `paid` and `out` grow with everything the channel
has settled. The comment on `Funding` in `ledger/amounts.go`, which said no
sum over a reachable table overflows, is corrected; the code is not
changed, and whether to change it is left to the owner. Argued in prose,
not proved: after a wrap Go only refuses adds the model accepts. Not proved: `Add`,
`receiveUpdate`, the turn steps, the digest, `Restore` and `Reestablish`.

Gates on 2026-12-14: `make goose` exited 0 after 141 seconds with
Perennial's build output deleted (`Build completed successfully (3606
jobs).`) and after 13 seconds with nothing changed; the audit failed the
build when `wpOfferOK_valid` was replaced by `sorry`. `make check`,
`make chain` and `make lean` exited 0.

Pages changed: the headline row, the gap rows "The Go code" and "Amounts"
and the gates table in `docs/formal/README.md`; the section "The Go code"
in `docs/formal/chain/README.md`; the handoff's Goose row and item 7; the
verification layers page, the overview and the ledger page.

One independent review was run before the pull request. It found no
overstated theorem and no unsatisfiable precondition. It found that the
`wpOfferOK` row omitted `RemOk`, that the `wpSet` row described the old map
as unchanged where the triple only keeps read access to it, that the
no-wrap row called the hypothesis true of a new ledger when it is about the
table after the turn's earlier adds, and that the comment called `Balance`
right modulo 2^64 where it is exact. All were fixed.

## [2026-12-15] lint | The layers table after the Goose proofs

The rows of "What is not covered" in `docs/formal/README.md` were read
against the merged tree at d4eb8e0, after waves 1 to 3b of the work to
close the formal gaps. Each row already states what closed it and the named
hypotheses that remain, so no gap row changed. The layers table and its
diagram still described the Go code as tied to the Lean layers by vectors
only. The rows for the ledger model and the Go code now name the Goose
theorems and `make goose`, and the diagram has three solid arrows into the
Go code: the decoders from the wire codecs, the hashes and tree root from
the base layer, and `offerOK` from the ledger model.

## [2026-12-15] lint | Review of the formal gap rows

One independent review read the rows of `docs/formal/README.md` against the
Lean statements they name, at 3f1079c. It found no theorem stated wrongly
and no axiom or `sorry` behind a cited theorem. It found hypotheses the top
page left out, each stated in a lower page or the Lean source but not here:
`NoForgeryP521` and `NoForgeryShrincs` are false of any real scheme as
statements about every signature (`PqChain/Know/Exclusive.lean`), and what
VCVio bounds is the chance of a counterexample; each HTLC's amount is one
value for the run (`Funding.amt`), so an id the Go ledger re-offers at
another amount after a dropped turn is outside the amount theorems; no game
covers a forgery under the MuSig2 key `P_agg`; `wpOfferOK_valid` takes a
`Valid` turn over a `Clean` table, proved of the model and not of Go, and
every Goose triple is relative to Perennial's semantics and the packages'
`Assumptions` classes; no behaviour meeting `Fair` is constructed. Each is
now in the headline table or the gap rows, and `make goose` is in the
"Check it yourself" block. Three suggested trims of the longest rows were
not applied, since they move detail rather than correct it.

## [2026-12-15] change | offerOK reads the sender's balance, not the sums

Go `Ledger.offerOK` tested the reserve as
`covers(Init(sender) + paid(other), out(sender), amt, reserve)`. A table
keeps every fulfilled HTLC, so `paid` and `out` grow with everything the
channel has settled and wrap past 2^64 millisatoshis, not necessarily
together, and once one had wrapped the test could refuse an add the sender
could afford. It now tests `covers(Balance(t, sender), 0, amt, reserve)`.
`Funding.Balance` forms the same sum in uint64, so it is the Lean balance
modulo 2^64 and exact whenever the true balance is in [0, 2^64), however
far its parts have wrapped. The Lean model's `offerOk` already tests the
balance, so the model did not change, and the recorded calls did not
change: `make lean` found `Data.lean` current. `TestOfferBoundWrappedSums`
builds a table where `paid` has wrapped and `out` has not, with a true
balance of 11, and checks that an add of 5 against a reserve of 6 passes
and an add of 6 does not; it failed against the old test (tested by
restoring the old expression) and passes against the new.

The Goose proof was repaired. `wpBalance` shows Go `Funding.Balance`
returns `BitVec.ofInt 64` of the Lean balance, through `balance_w64`.
`wpOfferOK` and `wpOfferOK_valid` now ask, for an add, that the sender's
balance in the table before it be in [0, 2^64) and that what it has locked
in live HTLCs and their number each be below 2^64. The bound on what is
locked used to follow from the bound on `out` and is now named. Before,
they asked that `Init(p) + paid` and `out` not wrap. `fit_of_nonneg` proves
that the upper bounds on the balance and on what is locked follow, by
`conservation`, from both balances being not negative and the opening
balances summing to less than 2^64. Non-negativity is what
`nonneg_reachableA` proves of the model's reachable states; none of these
bounds is proved of the Go ledger's states, and `New` does not check the
sum of the opening balances. The three new theorems are in
`PqGoose/Audit.lean`'s list.

What remains: from a table whose true balance is negative, which the model
proves unreachable, Go's `Balance` wraps to a large value and `offerOK`
would accept an add the model refuses. Before the change, the reverse held
after a wrap of the sums: Go could refuse an add the model accepts.

Gates: `make check` exited 0; `make lean` exited 0 (`Build completed
successfully (32 jobs).`); `make goose` exited 0 (`Build completed
successfully (3606 jobs).`); `make chain` exited 0 (`28 channel checks with
real SHRINCS signatures, 0 failures`). `make vcvio` was not run, since it
reads none of these files.

Pages changed: the headline Goose row, the ledger model row of the layers
table and the gap rows "The Go code" and "Amounts" in
`docs/formal/README.md`; the theorem table and the precondition row, now
`hfit`, in `docs/formal/chain/README.md`; the paragraph on `offerOK` in
`docs/formal/lean/README.md`; the handoff's Goose row and item 7; the
ledger page, the overview and the verification layers page.

## [2026-12-15] change | The revocation key and the shared pk_seed in the VCVio channel game

Two limits of the channel game in `docs/formal/vcvio` are now reductions.
`channel_shrincs` builds both SHRINCS paths from one `pk_seed`: the two-path
game takes each path's key generation as a function of the other path's
public key, under the hypothesis `KeygenCouple`, which
`keygenCouple_shared` proves for SHRINCS in the random oracle model, so the
bound is unchanged. The new module `PqVcv/Channel/Revocation.lean` covers
BOLT 3's revocation key as an affine tweak of its basepoint:
`advantage_unaffine` is an equality between the adversary's advantage and
that of a forger that relabels the challenge oracle by the multiplicative
tweak, and `channel_revocation` composes it with libp521's reduction to
discrete logarithm at `qH + qS + 1` hash queries. The forger computes the
additive tweak, which needs the per-commitment secret, so the bound means
something only for spends after revocation, an argued reading stated in the
gap row with the unit `h1`.
Three limits were not closed and each now has a row that says why: the
closing `Join` layout (GXMSS covers complete trees only), one SHA-256 for
the stateless oracles (the hypothesis is named precisely: disjoint inputs
across five kinds of call, nested `H_msg` and keyed HMAC as random oracles),
and MuSig2 under `P_agg` (libp521 has no unforgeability reduction; the
two-signer hypothesis is named). The axiom audit covers 87 theorems, and
`make vcvio` built 8284 jobs. Pages changed: `formal/vcvio/README.md`, the
unforgeability rows of `formal/README.md`, `next.md` item 6 and
`wiki/concepts/verification-layers.md`.

## [2026-12-15] change | Goose proofs of the ledger's steps

The Goose proofs now relate the whole Go `Ledger` to the Lean model's
`Ledger`. `PqGoose/Ledger/Rel.lean` defines `LedgerRel enc lim f gl l`:
the same `lesser`, the limits and opening balances under `LimRel` and
`FundRel`, both commitments with equal heights below 2^64 and tables under
`TableRel`, and the turn in the same phase with its updates under
`UpdRel`, an in-flight commitment related the same way and its digest
`enc` of the Lean digest. `enc` is a parameter, and every theorem holds for
any `enc`. `wpNew` shows the relation of `New`'s result and `Ledger.new`,
for any Go limits and balances once the Lean ones are read off them
(`LimRel.of`, `FundRel.of`).

Proved against `execA`, the model's step with the bound on offers, each
returning the model's reason on failure with the ledger unchanged and
keeping the relation on success: `wpAdd`, `wpFulfill`, `wpFail`,
`wpReceiveUpdate` and `wpReceiveRevocation`, with specs of
`holderUpdates`, `appendUpdate`, `removable`, `Table.Status`, `refuse`,
`violate`, `InFlight`, `Restore` and `persisted` on the way. The steps
take the package's error variables' values as a hypothesis (`ErrVars`),
in place of proving the package's initialisation; `wpAdd` and
`wpReceiveUpdate` also take the model's `WF` and, for an add, the amount
bounds of `wpOfferOK` and a next id below 2^64. All are in
`PqGoose/Audit.lean`'s list. No Go was changed.

Not proved: `Sign` and `receiveSig`, which compute the digest with
`fmt.Sprintf` over keys sorted by `slices.SortFunc` and joined by
`strings.Join`; no spec ties that string to `enc` of the Lean digest.
`Receive`, `RequestTurn`, `receiveNoop`, `receiveYield` and `Reestablish`
were not reached. An independent review of the statements found that the
amount condition of `UpdRel` and of `wpAdd`'s hypothesis binds refused adds
too, so a refused `Add` retried at another amount, and a received add
replaying a held id at another amount, are outside the theorems; the
chain README says so, and a lemma that `f` may be chosen again away from
held keys is listed as next work.

Pages changed: `formal/README.md` (the ledger model, Go code and Goose
rows, the Go code and Amounts gap rows, the diagram), `formal/chain/README.md`
("The Go code"), `next.md` (the Goose row and item 7),
`wiki/implementation/ledger.md` and `wiki/concepts/verification-layers.md`.

## [2026-12-15] change | Goose proofs of the pqwire encoders, pqscript leaves and pqtx serializers

`PqGoose` now proves, against `PqChain.Wire` and btclean: the `pqwire`
encoders `AppendBigSize`, `AppendRecord` and `EncodeStream`, and the stream
round trip through the two Go functions (`wpEncodeDecodeStream`);
`pqscript.appendCompactSize`, `TapLeafHash`, `Leaf.Script` (against
`leafScript`, a token list in `PqGoose/Script/LeafPure.lean`),
`Tree.LeafHash`, which discharges the `LeafHashSpec` hypothesis, and
`Tree.Proof` against btclean's `MerkleProof.encode` and `TapTree.paths`;
and `pqtx`'s `appendCompactSize`, `appendVarBytes`, `appendOutPoint`,
`appendTxOut`, `appendBody`, `SerializeNoWitness`, `Serialize`, `TxID`,
`Weight` and `VSize` against btclean's transaction codecs and txid and
`PqChain.Tx`'s weight and virtual size. Not proved: the `pqwire` message
codecs, the tie from `leafScript` to `PqChain.Script`'s leaves, the
builders of `trees.go`, `pqtx.SigHash` and the `pqtx` builders. The `pqtx`
theorems' audit admits the two `bv_decide` certificates of btclean's
CompactSize codec that `PqChain.Chain` already carries. No Go source
changed. One independent review read the statements against the Go code;
it found no vacuous or wrong statement, and four docstrings that overstated
or under-listed, now corrected. Updated `docs/formal/README.md`,
`docs/formal/chain/README.md`, `docs/next.md`, the `lakefile.toml` comment,
and the wiki pages `overview`, `verification-layers`, `pqwire`,
`pqscript` and `pqtx`.

## [2026-12-15] lint | Review of wave 4

One independent review read the four wave 4 pull requests (62 to 65) and
the docs rows merged by hand between them, at 6b044a8. It found no theorem
stated wrongly, no axiom outside its audit list, and no caveat lost in a
merge. It found that the non-negativity in `hfit` was credited to
`nonneg_reachableA`, which covers the commitment tables only; the table
`hfit` names is the one in the middle of a turn, whose non-negativity is
the turn clause of `AInv`, proved by `ainv_reachableA`. The citation is
corrected in `formal/README.md`, `formal/chain/README.md`, `next.md`,
`PqGoose/Ledger/Offer.lean` and two comments in `ledger/amounts.go`. It
also found the named-hypotheses table missing `isPkgInit` of
`encoding/binary`, which the encoder, leaf and `pqtx` triples take, now
added; the `pqtx` size results stated without their SegWit restriction in
four summaries, now qualified; the revocation row missing that the hash is
never zero is unproved, now added; and `wiki/implementation/chain-vectors.md`
stale on what Goose proves, now current. Suggested trims of the longest
rows and moving three helper lemmas to the first audit list were not
applied.

## [2026-12-15] change | Goose proofs of the pqscript tree builders

`PqGoose/Script/LeavesPure.lean` proves, by `rfl`, that `leafScript` of the
requirements each Go builder puts in a leaf is the script of the matching
`PqChain.Script` leaf, for all 18 leaf shapes, and that each builder's
leaves give its PqChain output's leaves in order with the balanced tree
over them. `PqGoose/Script/Builders.lean` proves a Goose triple for every
builder of `pqscript/trees.go`, and `PqGoose/Script/TreeRep.lean` defines
`TreeRep` and proves that `Tree.Root` and `Tree.ScriptPubKey` of a tree
that is a PqChain output return its root and output script. The new
headline theorems are in `PqGoose/Audit.lean`. `Tree.Proof` is not restated
through `TreeRep`, and the vectors remain the tie for it. Updated
`formal/README.md`, `formal/chain/README.md` and
`wiki/implementation/pqscript.md`. No Go code changed.

## [2026-12-15] change | Goose proofs of the pqtx transaction builders

`PqGoose/Tx/Build.lean`, `Assemble.lean`, `AssemblePure.lean`,
`Spend.lean` and `TreeAssume.lean` prove that `pqtx.TxOutFor`,
`SpendPlan`, `Assemble`, `Coin.Plan`, `SpendTx`, `FundingOut` and
`FundingTx` return what btclean's `assemble` and `PqChain.Tx`'s `txOut`,
`spendPlan`, `Coin.plan`, `spendTx`, `fundingOut` and `fundingTx` return.
What a tree's `ScriptPubKey` and `FundingKeys.Tree` return, and what a
plan's witnesser returns, are named hypotheses (`TreeAssume`,
`FundingTreeSpec`, `WitnesserSpec`). `wpScriptPubKeyTreeRep` gives the
`ScriptPubKey` fact `TreeAssume` needs for a tree under `TreeRep`, but the
join is not yet stated as a theorem. `WitnesserSpec` is not proved of
`LeafSpend`: Go's `LeafWitness` does not refuse an ECC leaf under a rule
that disables ECC and has no 1,000-item stack check, so it is not the Lean
`leafWitness`. The commitment's methods, `LeafWitness`, `SigHash` and the
anchor, second-level, claim, closing, sweep and fee-child builders are not
proved and stay tied by the vectors only. The seven theorems are in the
`pqtx` audit list. Updated `formal/README.md`, `formal/chain/README.md`,
the lakefile comment and `wiki/implementation/pqtx.md`.

## [2026-12-15] change | Goose proof of pqtx.SigHash

`PqGoose/Tx/SigHash.lean` proves `wpSigHash`: for a `Tx` held by
`TxBodyRep` and spent outputs held by `SpentRep`, Go's `SigHash` returns
the value held in `ErrSigHash` exactly when `sigHashPreimage` is `none`, and otherwise the nil
error and btclean's `taggedHash "TapSighash"` of its bytes.
`sigHashPreimage` (`PqGoose/Tx/SigHashPure.lean`) is btclean's
`Sighash.Taproot.preimage` with no annex and the BIP 342 extension of the
leaf hash, key version 0 and code separator position 0xffffffff, and is
`none` for a negative index. The theorem covers all seven hash types; the
vectors carry two. Its steps are `wpTxTaggedHash` and `wpValidHashType`.
It takes the `Sum256Contract` hypothesis, the value of `ErrSigHash` as a
persistent points-to fact (not assumed non-nil; `errors.New` makes it so,
by the package initialisation the proofs do not cover), and that every spent output's script is under
2^62 bytes. The proof found no case where Go and btclean disagree. No Go
source changed. The audit lists the new theorems with the `pqtx` ones.
Updated `docs/formal/README.md`, `docs/formal/chain/README.md`, the
`lakefile.toml` comment, `Tx/Serialize.lean`'s docstring, `docs/next.md`
and the wiki pages `overview`, `verification-layers`, `pqtx` and `chain-vectors`.

## [2026-12-15] change | Goose proofs of the pqwire TLV set helpers and shutdown

`make goose` now proves the shared steps of the `pqwire` message decoders
and the `shutdown` set end to end. `wpReadSet` ties `readSet` to the stream
decoder and the lenient filter, `wpCheckCanonical` and `wpSameRecords` the
canonical check, and `wpDecodeWith` the whole of `decodeWith` to
`PqChain.Wire`'s `Schema.decode` and `Schema.decodeLenient`, given a
contract for the set's `fromRecords` closure. For `shutdown`,
`wpShutdownEncode` shows `Encode` returns `ShutdownTlvs.schema.encode`,
and `wpDecodeShutdownTlvs` and `wpDecodeShutdownTlvsLenient` that the two
decoders return what the schema's decoders return. `wpChannelReadyEncode`
proves `channel_ready`'s encoder. New named hypotheses: `SprintfContract`,
`WireEnv` (the eight error variables and the package inits) and
`ShutdownKnownVar`. Not proved: `channel_ready`'s decoders, whose
`fromRecords` copies fields in a loop over aliasing destinations, the
other seven sets and the value codecs of `values.go`; the vectors remain
their only tie. No Go source changed. Updated `docs/formal/README.md`,
`docs/formal/chain/README.md` and the wiki page `pqwire`.

## [2026-12-15] change | Goose proofs of six pqwire TLV sets and their value codecs

Extended the Goose proofs of `pqwire` from `shutdown` to five more sets:
`channel_ready` (its decoders), `revoke_and_ack`, `open_channel` (shared
with `accept_channel`), `funding_created` (shared with `funding_signed`)
and `channel_reestablish`. For each, `Encode` returns the schema's
encoding and the strict and lenient decoders return what `Schema.decode`
and `Schema.decodeLenient` return. Underneath them, the value codecs of
`PartialSigWithNonce`, `P521ChannelKeys` and `PqChannelKeys`, the funding
nonce list codec, `ValidShrincsLen` and `NewShrincsSig` are proved against
the `PqChain.Wire` codecs. `channel_ready` and `revoke_and_ack` read their
fields in a loop over aliasing destinations; their `fromRecords` was
unrolled into one block per field with the same behaviour, and the Goose
snapshot regenerated. `WireEnv` now also says `ErrTooMany` is non-nil. Not
proved: `closing_complete`, `closing_sig`, `commitment_signed` and the
value codecs only they use; the vectors remain their only tie. Updated
`docs/formal/README.md`, `docs/formal/chain/README.md` and the wiki page
`pqwire`.

## [2026-12-15] change | Goose proofs of the pqwire closing sets

Proved `closing_complete` and `closing_sig` end to end: `Encode` returns
the schema's encoding and the strict and lenient decoders return what
`Schema.decode` and `Schema.decodeLenient` return. The optional fields go
through triples for the readers `optPartialSigWithNonce`,
`optHybridCloserSig`, `optPartialSig` and `optHybridCloseeSig` against
`Field.lookupOpt`, and for new append helpers against `Field.recordOpt`.
Two Go changes, each with the same behaviour and a regenerated snapshot:
the sets' field loops were unrolled into one call per field, with
`appendPartialSigWithNonce`, `appendHybridCloserSig`, `appendPartialSig`,
`appendHybridCloseeSig` and `encode` methods on the two hybrid sets; and
the closee readers copy the 66-byte partial signature into an array where
they had converted a slice to an array, which Perennial's semantics does
not model. Not proved: `commitment_signed` and the value codecs only it
uses. Updated `docs/formal/README.md`, `docs/formal/chain/README.md` and
the wiki page `pqwire`.

## [2026-12-15] change | Rebase of the pqwire Goose proofs onto the tree, pqtx and SigHash proofs

Rebased the `pqwire` TLV set proofs onto main after the `pqscript` tree
builder, `pqtx` builder and `pqtx.SigHash` proofs. Merged the rows of
`docs/formal/README.md` and `docs/formal/chain/README.md` from both sides,
kept every theorem of the four changes in `PqGoose/Audit.lean`, and
regenerated the Goose snapshot from the merged source. Updated
`docs/next.md` and the wiki pages `overview`, `verification-layers` and
`chain-vectors`, which still said the message codecs were not proved: the
encoders and strict and lenient decoders of eight of the nine TLV sets are
proved, and `commitment_signed` and the value codecs only it uses
(pre-signatures, the P-521 HTLC signature list by shape, the SHRINCS
signature list) are tied by the vectors only.

## [2026-12-15] change | A page of the channel's Lean definitions

Added `docs/formal/definitions.md`, one page to link to for the formal form
of the channel: the key bundles and their derivation, all seven output trees
as `merkleroot` blocks with the script of every leaf as `#script` prints it,
the commitment's `Entry` and `Commitment`, and the nine TLV sets, each with
a link to its file. Three of the blocks are btclean's worked examples and
are linked at the pinned revision `79d6c2a`; the other four are in
`PqChain/Script/Trees.lean`. The leaf listings are copied from the
`#guard_msgs` blocks of those files, which the build checks. Linked from
the formal README's table of where to go next and from the index.

## [2026-12-15] change | Goose: tree hypotheses discharged, commitment numbers

`PqGoose/Tx/Join.lean` joins PR 67's tree proofs to the `pqtx` builders.
`treeAssume_of_treeRep` proves `TreeAssume` for a Go tree under `TreeRep`
and a rule under `RuleRep`, given the `Sum256` contract, `bytes` and
`encoding/binary` initialised, and fewer than 2^62 leaves with scripts
shorter than 2^62 bytes; `fundingTreeSpec_of` proves `FundingTreeSpec`
for funding keys under `FundingKeysRep`. `FundingTreeSpec` now takes a
persistent resource and returns one, and the tree hypotheses of
`wpSpendTx` and `wpFundingTx` share the witnessers' resource, so that
`wpTxOutForRep`, `wpSpendTxRep` and `wpFundingTxRep` state the builders
with `TreeRep` and `FundingKeysRep` in place of the two hypotheses.
`WitnesserSpec` stays a hypothesis. `PqGoose/Tx/Commit.lean` proves
`Commitment.LockTime`, `Sequence`, `trimmed` and `AnchorValue` against
PqChain's, the last for a dust limit at most 2^64 - 240. The doc comment
of `pqtx.LeafWitness`, which said it is the Lean `leafWitness`, now names
the three differences and says the refinement is not proved; the Goose
snapshot is regenerated. Not done: the `LeafWitness` refinement (it needs
a Go-side satisfier over a leaf's `Reqs` tied to btclean's `Leaf.satisfy`;
`wpSigHash` gives the signature hash it reads), the
commitment's `Ordered`, `ObscuringFactor`, `Outputs`, `IndexOf` and `Tx`,
`Entry.Tree`, and the anchor, second-level, claim, closing, sweep and
fee-child builders. The nine new theorems are in the `pqtx` audit list.
Updated `formal/README.md`, `formal/chain/README.md`, the lakefile comment
and `wiki/implementation/pqtx.md`.

## [2026-12-15] change | Goose proofs of commitment_signed

Proved the last of the nine `pqwire` TLV sets and the whole
`commitment_signed` against `PqChain.Wire`, in
`PqGoose/Wire/Sigs.lean` and `PqGoose/Wire/CommitmentSigned.lean`. The
value codecs first: `PreSig.encode` and `decodePreSig`, `encodePreSigs`
and `decodePreSigs`, `encodeShrincsSigs` and `decodeShrincsSigs`, and
`encodeSigs`, `decodeSigs` and `checkShape` by shape, with each loop
proved as written under an invariant; no Go code changed. Then the set
for a shape (`wpCsigRecords`, `wpCsigEncode`, `wpCsigFromRecords`, the
strict and lenient decoders), with the two claim lists left out when
empty and read as empty when absent, and the whole message
(`wpCsMsgEncode`, `wpDecodeCommitmentSigned`) against `toWire`, `ofWire`
and the header codec. The encoder takes that the whole encoding is
shorter than 2^63 bytes. Renamed the HTLC kind byte to `htlcKindByte`,
since `PqGoose.Script.TreeRep` has a `kindByte`. Added the theorems to
the first allowlist of `PqGoose/Audit.lean`. Updated
`docs/formal/README.md`, `docs/formal/chain/README.md`, `docs/next.md`
and the wiki pages `pqwire`, `overview`, `verification-layers` and
`chain-vectors`, which said `commitment_signed` was tied by the vectors
only.

## [2026-12-15] change | Lean 4 code fences

Retagged the Lean code blocks of `docs/formal/definitions.md`,
`docs/formal/README.md` and `docs/formal/chain/README.md` from `lean` to
`lean4`. In GitHub's linguist registry `lean` selects the Lean 3 grammar
(`source.lean`) and `lean4` the Lean 4 grammar (`source.lean4`), so the
blocks were highlighted with the wrong grammar.

## [2026-12-15] change | The definitions page: updates, payment hash, breaches

Added three sections to `docs/formal/definitions.md`. The first quotes the
ledger model's statuses, update kinds, `Table.apply1`, `Ledger.add`,
`Ledger.remove`, `Ledger.removable` and the balance functions. The second
says where the payment hash enters: the ledger and the pair model carry no
hash or preimage, `Terms` and `entryOf` give a commitment's entries their
hashes, and `RemoteSuccess` and `RevealsPreimage32` are where a preimage is
checked, on chain. The third quotes the on-chain machine's `Channel`,
`Revoked`, `Phase`, the action table, `Reveals` and `Revocation`, and lists
the breach theorems with their files.

## [2026-12-15] lint | Wave 5 review: stale claims and Go comments

A review of wave 5 (64a20df to 2163196) found no claim of proof without a
theorem and no vacuous headline triple. Fixed what it found: the
verification-layers, overview, chain-vectors and next pages still said the
leaf-script tie and the `pqtx` builders were not proved; the `wpSpendTx`
row now says `WitnesserSpec` is unproved of `LeafSpend` and false of it
under `eccDisabled`; the chain README records the three `pqwire` edits of
2026-12-15; the `ErrorfContract` and `SprintfContract` rows name every set
that uses them; `SigHash` returns `ErrSigHash` "when", not "exactly when",
the preimage is undefined, since the theorem does not assume that value is
non-nil; `ToRemote` and the revocation helpers are no longer said to return
a `TreeRep` tree; and `definitions.md` cites `script_lengths` in
`Outputs.lean`, quotes two doc comments as written and gives the `ch.Wf`
hypothesis. Three Go comments that named a Lean function as equal to the Go
one were corrected: `pqscript.Rule` (no `eccDisabled`), the `pqtx` package
comment (three unchecked differences, not two) and `SigHash` (stated
against `Sighash.Taproot.preimage`, as `wpSigHash` is). The snapshot was
regenerated. Left as follow-ups: the Lean simplifications the review
listed (one `slice_arrayIndexRef_zero` lemma, one `KnownVar`, `DecodeOut`
by `DecodeResult`, `funding_sizes` from `funding_small`).

## [2026-12-15] change | LeafWitness: the owner's ruling

The owner ruled that `pqtx.LeafWitness` keeps its behaviour, with no
`eccDisabled` refusal, stack check or signature verification added to Go,
and that it is to be proved a one-way refinement of
`PqChain.Tx.leafWitness`. The chain README and the `pqtx` page called this
a provisional ruling; they now record it as the owner's.

## [2026-12-15] change | The definitions page: close, second level, on chain, breaches

Split the page's on-chain section into the machine's overview, with its
transition table and the run theorems, and four sections: the cooperative
close (`closingTx`, `closeSplit`, `ClosePays`, `Channel.closed`,
`ClosingCompleteTlvs`, `closePays_le`, `funding_spent_once`); the
second-level HTLC and PTLC transactions (`secondLevelLeaf`,
`secondLevelTx`, `ptlcClaimTx`, `TwoKey`, `Claim` and their timing and
presigning theorems); the other on-chain spends (the sweeps, the fee child,
`Delayed`, `RemoteTimeout` and the delay and expiry theorems); and breach
handling (`punish`, `Channel.Reveals`, `Revocation` and the breach
theorems). Every quoted Lean line was checked by script against the
sources.

## [2026-12-16] change | Goose proofs of the remaining pqtx builders

`make goose` now proves, in `PqGoose/Tx/Builders2.lean`,
`Builders2Tx.lean` and `Commit2.lean`, that `AnchorOut`, `AnchorPlan`,
`Entry.Tree`, `ObscuringFactor`, `SecondLevelTx`, `PtlcClaimTx`,
`ClosingTx`, `ToLocalSweep`, `ToRemoteSweep` and `FeeChild` return what
PqChain's builders of the same name return. The transaction builders are
stated through btclean's `assemble` with trees under `TreeRep`. The
anchor's witnesser is proved to meet `WitnesserSpec`; the leaf spends take
it as the new named hypothesis `LeafSpendSpec`, which is not proved, for
the reasons `WitnesserSpec` is not proved of `LeafSpend`. Two other new
hypotheses relate Go values to Lean ones: `EntryRep` for an entry and
`AnchorRes` for the package variable `AnchorScript`. The commitment's
`Ordered`, `Outputs`, `IndexOf` and `Tx` are still tied only by the
vectors: `Ordered` sorts with `slices.SortStableFunc`, which Perennial
does not specify. The chain README, the verification-layers table and the
`pqtx` page record this.

## [2026-12-16] change | Goose refinement of pqtx's LeafWitness

`make goose` now proves that Go's `pqtx.LeafWitness` and
`LeafSpend.Witness` return the witness `PqChain.Tx.leafWitness` returns,
with Go's behaviour unchanged, as the owner ruled. `PqGoose/Tx/WitnessPure.lean`
states Go's loop as the pure walk `goLeafWitness` and proves
`leafWitness_go`, the one-way refinement, and `leafWitness_eq_go`, equality
for a sound keyring (`KeyringSound`) and a leaf that is not an ECC leaf
under a rule that disables ECC. `Witness.lean` proves `checkLockTime`,
`checkSequence`, `findPreimage` and `sigItem`, `WitnessLeaf.lean` proves
`wpLeafWitness`, and `WitnessSpend.lean` proves
`leafSpend_witnesserSpecOn` and `coin_witnesserSpecOn`. `WitnesserSpec` is
stated for every spend and Go panics on an input index out of range, so
`Assemble.lean` adds `WitnesserSpecOn` and `wpAssembleOn`, and `Spend.lean`
and `Join.lean` add `On` forms of the four transaction theorems; the old
statements are unchanged and follow from the new ones. `spendOk_plans`
proves `SpendOk` of every spend `assemble` makes of coin plans.
`LeafSpendSpec` of the Builders2 theorems is not discharged: it asks for
every spend and for any tree under `TreeRep`. New named hypotheses:
`ArrayEq32Contract`, `SignerSpec`, `KeyringSound`, and `SatAgree`, which is
proved for the eight output builders' requirement lists. The doc comment
of `LeafWitness` now names the theorem, and the Goose snapshot was
regenerated. Updated the formal README, the chain README, the `pqtx` page
and the handoff.

## [2026-12-16] lint | Wave 6 review: refinement wording and stale pages

An independent review of PRs 77 to 79 found no misstated theorem and no
vacuous hypothesis. It found wording to correct, done here. The
`LeafWitness` comment in `pqtx/witness.go` and the header of
`WitnessSpend.lean` now separate the one-way refinement (`wpLeafWitness`
with `leafWitness_go`) from the equality under a sound signer
(`leafSpend_witnesserSpecOn`). The chain README and the pqtx page no longer
say Go panics on an out-of-range index for the channel's leaves: every
channel leaf has a signature requirement before any lock, and `SigHash`
returns `ErrSigHash` first; the obstacles to `LeafSpendSpec` are the
2^62-byte script bound, whose status off `SpendOk` is not established, and
its quantifier over any tree. The `SignerSpec` row says the signer must be
deterministic per key and hash. The `wpLeafWitness` row says a non-nil
error, not `ErrNoLeaf`, for a bad leaf index. On the definitions page,
`funding_spent_once` names `Fresh`, the timeout rows the height bound, and
the preimage row its premises. The overview, verification layers, chain
vectors and next pages now list PR 78's builders and PR 79's refinement.

## [2026-12-18] change | Gossip's funding proof and `funding_hybrid`

pq-lightning-gossip accepted its ADR-004, which publishes no P-521 funding
key in gossip. Under the two-leaf tree of FO3 that needs `funding_hybrid` to
commit to `SHA256(P_agg)` rather than `P_agg`, since gossip must reveal that
leaf to recompute the root. Filed as issue 83 with the reserved announcement
leaves (issue 1) and fresh P-521 keys after a spend through `funding_ecc`.
Open point 13 and the handoff now point to it. No script, code or model
changed.

## [2026-12-21] change | `funding_hybrid` commits to the hash of `P_agg`

The owner ruled on part 1 of issue 83: `funding_hybrid` is `OP_DUP OP_SHA256
<SHA256(P_agg)> OP_EQUALVERIFY OP_CHECKSIGVERIFY <pq_funding_1>
OP_CHECKSIGVERIFY <pq_funding_2> OP_CHECKSIG`, and the witness is
`<pq_sig_2> <pq_sig_1> <musig2_hybrid_sig> <P_agg>` before the script and the
proof. A gossip announcement reveals this leaf, and `P_agg` must not be
published while the channel is open. `funding_ecc` and the two SHRINCS keys in
the clear are unchanged. The script is 137 bytes, was 168. The hybrid funding
witness is 2,087 bytes with stateful signatures, was 2,051; 7,010 with one
node stateless, was 6,974; and 11,933 with both, was 11,897, 36 more in each
case, as computed by `PqChain.Script.Sizes`. A cooperative close through the
leaf is 660 vB, was 651, and the commitment 673, was 664.

Changed together: FO1, FO3, FO5, BL3 and the witness table of document 3, with
a note on what a gossip verifier rebuilds; appendix A; open point 13; the
design draft; `pqscript` (`ReqSigByHash`) and `pqtx`; `testdata/vectors`; and
the Lean packages. The funding block is now this package's, with a new word
`sigByHash` (`Frag.sigByHash`), since btclean has no word for a key given by
its hash; btclean is unchanged. The statements about the hybrid leaf now say
the witness holds a non-empty key with the SHA-256 of `P_agg` and a signature
for that key (`FundingKeys.spend_iff`, `disabled_spend_iff`, `funding_paths`),
and `disabled_spend_agg` and `Funding.agg` recover `P_agg` under
`KeyHashBinding`, a named hypothesis that is not proved.
`FundingKeys.root_of_hash` backs the gossip note. The Goose triples of
`FundingKeys.Tree` now take `Sum256Contract`. Parts 2 and 3 of issue 83 are
open, and part 3 now asks about every splice, since either leaf publishes
`P_agg`. The random funding cases of `script.json` now have their SHRINCS keys
in FO2's order. Six of thirteen did not, so a verifier that sorts the keys, as
gossip's does, would have computed another root.
