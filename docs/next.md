# Current handoff

Rewritten in part on 2026-12-12 on the branch `formal-front-door`, cut from
`main` at `6fa6981`, the merge of pull request 34. Since the edition of
2026-12-09, which described `main` at `6b5db68`, these were merged: pull
requests 27 (a documentation pass), 28 (PTLCs and the lock kind), 29 (the Lean
package on btclean, with `PqChain.Wire`), 30 (the spec split into four
documents and two appendices), 31 (`PqChain.Script` and `PqChain.Tx`), 32
(`PqChain.Props`), 33 (the trees as `merkleroot` blocks) and 34
(`PqChain.Flow`). `git status` and `git log origin/main..main` are the check;
do not assume.

What this edition corrects in the one before it. That edition gave the TLC
counts of the runs before the lock kind (85,486 distinct states for `Faults`
and 42,553 for `Liveness`), the replay figures of the older traces (4162
lines, 2066 inputs, 56 turns), 26 provisional choices and 17 open points, and
1625 recorded calls in one place. The current figures are in the sections
below, each with its source. Its sections "Rulings", "Open points", "What to
do next" and "Hazards" were not re-examined for this edition beyond the
references and counts named here; they stand as written on 2026-12-09 with
the additions of 2026-12-11 and 2026-12-12 already in them.

The page to send a newcomer to is [formal/README.md](formal/README.md): what
is specified, what a machine checks, how the layers are tied to each other,
the headline results, what none of them covers and how to check each. For the
other three repositories and the order of work across them, see
[stack-handoff.md](stack-handoff.md), whose channels row is out of date as its
own note says.

## Where it is

`main` holds stage one (the spec, the TLA+ model, the ledger), stage two (the
state machine, the signature packages, the P model, the simulation and the
replay bridge), the Lean models of the leaf-reuse rule and the ledger, and
the Lean package on btclean with all five of its layers: `PqChain.Wire`,
`PqChain.Script`, `PqChain.Tx`, `PqChain.Props` and `PqChain.Flow`. Nothing
about the channel type's security is proven. The Lean models prove properties
of one node's models, and the Lean package proves what a decoder accepts,
which witnesses a model of the base-layer proposal accepts and what they
contain, and properties of a state machine with no model of knowledge,
forgery or the chain; `PqChain.Pair` joins two node models by a network. Since 2026-12-14 `PqChain.Know` adds a
model of what each party knows and proves that the right party has a step
for every output of a published commitment; that no other party has one is
stated under named no-forgery hypotheses tied by hand to `docs/formal/vcvio`. Stage two has had one independent review,
`PqChain.Flow` has had one, whose four findings are fixed (see the log), and
stage one has had none.

| Artifact | Path | State |
|---|---|---|
| Spec, turn protocol | [spec/01-turn-protocol.md](spec/01-turn-protocol.md) | rules G, U, C, R, N, S, E; reconnection table; properties P1 to P9; two reconnection gaps as open points |
| Channel spec | [spec/README.md](spec/README.md), split on 2026-12-12 into documents 2 (funding and messages), 3 (transactions and scripts), 4 (PTLCs) and appendices A (sizes) and B (open) | draft of 2026-12-11 with the owner's rulings of that date: keys, two-leaf funding tree, ECC and hybrid leaves of every output, witnesses, message fields; 34 provisional choices and 18 open points (the counts the spec README gives); the codecs, trees and transactions are stated in Lean and built in Go by `pqwire`, `pqscript` and `pqtx`, which nothing drives yet; `chansig` follows the two-leaf funding tree |
| TLA+ model | [../tla/](../tla/README.md) | three good configurations hold, one witness and six mutants are refuted; each entry carries a lock kind, and `Safety.cfg` keeps hash locks only |
| Ledger | `ledger/` | one node's state as an immutable value; `Restored` and `Reestablish` with a sealed `SyncPlan`; since 2026-12-14 an amount on each add and BOLT 2's bound on offers, with `Funding` and `Limits` as configuration |
| State machine | `chanfsm/` | protofsm states over the ledger; a transition table the tests enforce; a `Signer` and `Verifier` seam and an adapter to `chansig` |
| Simulation test | `chanfsm/dst_test.go`, `dst_sig_test.go` | two machines, real P-521 and SHRINCS keys, crashes at every write, failed writes, two byzantine events, the ledger harness's invariants after every step |
| Replay bridge | `chanfsm/pmodel_bridge_test.go` | the P model's recorded traces replayed into the machine, no divergence |
| SHRINCS signing | `pqsig/` | leaf n signs commitment n; signs through the SHRINCS node cache; `MaxDepth` is 30 |
| Commitment signature | `chansig/` | P-521 MuSig2 on libp521 for the two funding leaves, `funding_ecc` and `funding_hybrid`, and a SHRINCS signature over the hybrid leaf's message; derived nonces; wired into `chanfsm`'s `Signer` and `Verifier` |
| Message codecs | `pqwire/` | TLV encode and decode of the nine messages, strict and lenient, checked against the Lean decoders on 636 inputs |
| Output trees | `pqscript/` | every output tree's leaf scripts, proofs and root, checked against 117 trees from Lean |
| Transactions | `pqtx/` | every transaction `PqChain.Tx` builds, the BIP 341 signature hash and the satisfier, checked against 161 builder calls from Lean; does not verify signatures or the stack bound |
| Vectors | `testdata/vectors/`, `docs/formal/chain/Vectors/` | computed by a Lean executable; `make vectors` rewrites them and `make chain` fails if they are stale |
| P model | `pmodel/` | a monitor per property, a profile per TLA+ mutant, recorded honest traces |
| Lean models | [formal/lean/README.md](formal/lean/README.md) | leaf-reuse theorems for a counter signer and a record-based signer, a hand-written ledger model with `wf_reachable`, `no_settle_and_fail` and `ledger_no_leaf_reuse` proved for one node, and a differential check against 2137 recorded Go ledger calls, replayed against `execA` with balances since 2026-12-14; `make lean`, not in `make check` |
| Formal README | [formal/README.md](formal/README.md) | the map of every checked layer, the headline results with their hypotheses, what is not covered, and the commands |
| Lean package on btclean | [formal/chain/README.md](formal/chain/README.md) | the layers `PqChain.Wire`, `Script`, `Tx`, `Props`, `Flow` and, since 2026-12-14, `Ecc`, which takes P-521 verification, the adaptor scheme with its laws proved, MuSig2 key aggregation and nonces, and the P-521 key derivations from libp521: codecs of every TLV and TLV set of the channel spec with round-trip and canonical-decoding laws, and the `commitment_signed` size and capacity theorems; the output trees, the transactions and what every accepted spend contains; the channel's life as a state machine over those transactions and the ledger model, with no model of knowledge, forgery, the chain or the network in that layer (since 2026-12-14 `PqChain.Shrincs` adds SHRINCS, with the SHRINCS keys of KY3 to KY11 and a funding-key signer tied to the ledger's leaf rule, `PqChain.Chain` the chain, `PqChain.Know` what each party knows, with forgery as a named hypothesis, and `PqChain.Pair` two nodes over a network); `make chain`, not in `make check` |
| Goose proofs | [formal/chain/README.md](formal/chain/README.md#the-go-code) | since 2026-12-14, Go triples over Goose's translation of the Go source: `pqwire`'s stream decoders and encoders against `PqChain.Wire`, and since 2026-12-15 the encoders and strict and lenient decoders of all nine message TLV sets, and the encoder and decoder of the whole `commitment_signed`, against its schemas and message codec; `pqscript`'s hashes, `Leaf.Script` (against a proof-local token list, `leafScript`), `Tree.LeafHash`, `Tree.Root` and `Tree.Proof` against btclean; since 2026-12-15 `pqtx`'s serializers, `TxID`, `Weight` and `VSize` against btclean's codecs and `PqChain.Tx`, for the SegWit form, and `SigHash` against btclean's BIP 341 preimage; `ledger.Ledger.offerOK` against the Lean model's `offerOk` while the sender's balance is in [0, 2^64); since 2026-12-15 `New`, `Add`, `Fulfill`, `Fail`, `receiveUpdate` and `receiveRevocation` against `execA` under a relation `LedgerRel` of the whole ledger, given the model's `WF` and the amount bounds; since 2026-12-15 `leafScript` against `PqChain.Script`'s leaves and every tree builder (`TreeRep`), and `pqtx`'s `TxOutFor`, `SpendPlan`, `Assemble`, `SpendTx`, `FundingTx` and four `Commitment` methods, the spend builders under `WitnesserSpec`; under named hypotheses for `fmt.Errorf` and `sha256.Sum256`; since 2026-12-16 `LeafWitness` and `LeafSpend.Witness` against `PqChain.Tx.leafWitness` (one way, and equal given a sound signer, on spends that meet `SpendOk`), and the second-level, PTLC-claim, closing, sweep and fee-child builders, the anchor and `ObscuringFactor` (the leaf spends under the unproved `LeafSpendSpec`); `Commitment.Ordered`, `Outputs`, `IndexOf` and `Commitment.Tx`, and the ledger's `Sign`, `receiveSig`, `Receive` and reestablishment are not proved; `make goose`, not in `make check` or `make chain` |
| Design draft | [design.md](design.md) | "Signature modes" and the measured signing times |
| Wiki | [index.md](index.md) | overview, open questions (every entry has an issue), concepts, implementation and source pages, raw pointers |

Not in the tree: any transaction, script, link or wallet code in Go;
forwarding (P9); data loss recovery; a rule for the end of the tree. In Lean:
the functions of the SHRINCS key derivations the spec leaves open (since
2026-12-14 `PqChain.Shrincs.Keys` models KY3 to KY11 with them as named
parameters), corruption on the wire between the
two nodes, views of what a party knows derived from a run of two nodes
(`PqChain.Know` takes them as given), and unforgeability other than as a
named hypothesis. Since 2026-12-14 `PqChain.Pair` proves P2, P6 and P8
between two nodes over every behaviour and P7 under a named fairness
hypothesis, runs the turn, reconnection, funding and closing over the wire
codecs, and exchanges MuSig2 nonces between the nodes ([Two
nodes](formal/chain/README.md#two-nodes)). The full list is in
[formal/README.md](formal/README.md#what-is-not-covered).

## What was verified, and how

### On 2026-12-12, on `formal-front-door`

Run on arm64 macOS on the branch's tree, which differs from `main` at
`6fa6981` in documents and comments only. `make tla` and `make pmodel` ran one
after the other, and the Lean builds ran beside the first of them, so the
times are of a shared machine.

- `make check` exits 0, in 122 seconds. Its output:

  ```text
  go vet ./...
  go test -race -count=1 -cover ./...
  ok  	github.com/roasbeef/pq-lightning-channels/chanfsm	19.650s	coverage: 97.6% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/chansig	22.445s	coverage: 95.7% of statements
  	github.com/roasbeef/pq-lightning-channels/docs/formal/lean/gen		coverage: 0.0% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/ledger	118.000s	coverage: 96.7% of statements
  ok  	github.com/roasbeef/pq-lightning-channels/pqsig	5.694s	coverage: 95.5% of statements
  doc-check: ok
  ```

- `make chain` exits 0. Its last line was `Build completed successfully (2208
  jobs).` The run rebuilt the package after a comment changed in
  `PqChain/Wire/Prim.lean`, which every other module imports, on a `.lake`
  directory copied from an earlier build, and took 42 seconds.
- `make lean` exits 0 in 19 seconds: `Build completed successfully (30
  jobs).` The recorded calls were not stale: 1738, the value of `count` in
  `PqChannels/Vectors/Data.lean`.
- `make tla` exits 0 in 199 seconds. `Safety` found 16,515,010 distinct
  states, `Faults` 326,977 and `Liveness` 162,724, the counts
  [tla/README.md](../tla/README.md) quotes, and the witness and all six
  mutants were refuted.
- `make pmodel` exits 0 in 372 seconds: the three honest cases found 0 bugs in
  2,000 schedules each, all six mutant profiles fired their monitor, and the
  three traces of 20 runs each recorded the same on a second recording.
- The replay bridge, `go test ./chanfsm/ -run TestPModelBridge -v`: 4220
  lines, 2109 inputs, 54 completed turns, all five reconnection plans seen,
  no divergence.

Not rerun on 2026-12-12: the ledger's mutation pass, the removal of each
rejecting check in `chansig`, the checks of
[formal/lean/README.md](formal/lean/README.md#checks-that-the-checks-bite)
and of [formal/chain/README.md](formal/chain/README.md) that remove a check
and expect a failure, and every signing-time measurement.

### On 2026-12-07 and 2026-12-09

Run by the agent that wrote that edition, on 2026-12-07, on branch `c2`, except
where a line says 2026-12-09. The TLC counts for `Faults` and `Liveness`, the
replay figures and the count of recorded calls in this subsection are those of
that date and have since changed, as the subsection above records.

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
  check in that package was removed in turn and a test failed, for the P-521
  rewrite of 2026-12-14 as well; I did not rerun it.
- The Lean models were built on a clean tree on 2026-12-08 and `make lean`
  exited 0 (30 jobs, no warning), as the [Lean README](formal/lean/README.md)
  records; the axiom audit shows only `propext`, `Quot.sound` and
  `Classical.choice`. The theorems are about one node and about models
  written by hand from the Go source. The model agreed with all 1625
  recorded calls on its first run, which is evidence that it was transcribed
  correctly and not a proof. In this package nothing is proved about two nodes, a signature
  scheme, SHRINCS, `chanfsm`, the driver, `chansig` or `pqsig`. P2 between
  nodes, P6, P7 and P8 are proved in the chain package's `PqChain.Pair`
  since 2026-12-14, for honest nodes, and P9 is stated nowhere.
- The MuSig2 nonce flow on the [chansig page](wiki/implementation/chansig.md) is
  argued from lnd's code and the spec's rules. It was not model checked. The
  Lean package states the flow of KY12 and KY13 for one node over libp521's
  session functions (`PqChain.Ecc.MuSig`); that is theorems over one node's
  functions, not a model check of two nodes.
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
  violation. ([Turn protocol](spec/01-turn-protocol.md#9-open-points-settled-here), section 9, points 2 and 7.)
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
  which the package dropped on 2026-12-14: hybrid, ECC-only and PQC-only,
  matching the funding leaves of 2026-12-07. Until then the ECC half was a
  stand-in (secp256k1 for P-521, single-signer Schnorr for a MuSig2 partial
  signature). (Owner, 2026-12-07; stated in
  [design.md](design.md), "Signature modes".)

## Open points

The `chansig` verification nonce for a height is derived from the seed, the
height and the leaf, with no funding txid, so one `Node` used across two
funding transactions at one height would reuse it. Nothing does that today;
it matters once splicing is specified. Under the race detector the
simulation runs 32 seeds, and the 100-seed run with `-race` is in no gate (an
independent review ran it once on 2026-12-14 and it passed in 184 s).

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
with what it blocks and the issue that tracks it (issues 1 to 22, 24, 26 and 83; issue 23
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
- The values of the bound on offers. The Lean model adds amounts in
  millisatoshis and BOLT 2's bound on offers as a layer (`Bounds.lean`,
  2026-12-14), and proves no balance negative and the total conserved in
  every state reachable with the bound (`nonneg_reachableA`,
  `conserved_reachableA`). Since 2026-12-14 the Go ledger carries an amount
  on each add and applies the same bound, with the limits as configuration,
  and `make lean` replays 2137 recorded calls against `execA`, balances
  included. The bound's values are parameters in both and remain owner
  calls.

Owner call, not mine to make: whether to vendor `protofsm` or keep the lnd
import (issue 22).

**Gossip's funding proof needs a change to `funding_hybrid` (issue 83,
2026-12-18).** pq-lightning-gossip accepted its ADR-004 on 2026-12-18: an
announcement must not publish any P-521 funding key. It was written against
the three-leaf tree of 2026-12-07, but under this repository's two-leaf tree
(spec section 3, FO3) the only PQC leaf, `funding_hybrid`, contains `P_agg`,
so revealing it publishes the key. The owner leans toward the fix in issue
83: `funding_hybrid` checks `OP_DUP OP_SHA256 <SHA256(P_agg)>
OP_EQUALVERIFY OP_CHECKSIGVERIFY` and the witness carries `P_agg`, which
costs 36 bytes per spend through that leaf (arithmetic, not measured).
`funding_ecc` is unchanged. The issue also asks for reserved announcement
leaves (issue 1) and fresh P-521 funding keys after a spend through
`funding_ecc`. Nothing in this repository has changed yet; open point 13
tracks it.

## What to do next

0a. **Hash `P_agg` in `funding_hybrid` (issue 83).** Once the owner
   confirms the script, change spec FO3 and FO5, the leaf builders in
   `chansig` and `chanfsm/sigadapter.go`, and the Lean `PqChain.Script`
   trees, outputs and sizes, with the files under `PqChain.Tx`, `Flow` and
   `Know` that name the leaf, together with the vectors. Exit: the spec,
   Go and Lean build the same script, `make check` and `make lean` exit 0,
   size tables quote the tool, and pq-lightning-gossip's A4 can cite FO3.
   Then settle issue 1 (announcement leaves) in the same layout as the
   closing leaves of pull request 38.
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
2. **Finish the MuSig2 half.** `chansig` signs both leaves with P-521
   MuSig2 and `chanfsm` uses it. Still owed: a ruling on the derived signing
   nonce against KY13 and MC2 (issue 8), the nonce exchange in the ledger's
   messages, the owner's one-signature-per-height invariant in the spec and
   the models, and a way to leave out the `funding_ecc` signature. Exit: the
   models catch a mutant that releases two completed signatures at one
   height.
3. **Drive the Go builders from the state machine.** `chanfsm` signs
   `DigestMessages`, a stand-in. Exit: `chanfsm` signs `pqtx.SigHash` of the
   `pqtx.Commitment` its ledger state gives, and messages go through
   `pqwire`.
4. **A rule for the end of the tree (issue 3).** Splice, sign statelessly, or
   fail the channel, and who decides. Exit: the spec states it, the machine does
   it, and `TestSimulationLastLeaf` changes to match.
5. **Forwarding (P9)** in the ledger, then in the models.
6. **The rest of the unforgeability row.** Since 2026-12-14 `channel_power`
   has no hypothesis and `channel_derived` covers the additively tweaked
   P-521 keys. Since 2026-12-15 `channel_shrincs` builds both SHRINCS paths
   from one `pk_seed` (`keygenCouple_shared`) and `channel_revocation`
   covers the revocation key as an affine tweak of its basepoint, a bound
   that means something for spends after revocation. Still open, each with a row in `vcvio/README.md` that
   says why: the closing `Join` layout in the stateful bound (needs GXMSS
   over mixed leaf heights or a reduction for the hashes above complete
   subtrees); one SHA-256 in place of the stateless bound's three oracles
   (the hypothesis is named: disjoint inputs, nested `H_msg` and keyed HMAC
   as random oracles); and MuSig2 under `P_agg` (libp521 has no
   unforgeability reduction; the two-signer EUF-CMA hypothesis is named).
   Exit: each is a theorem in `docs/formal/vcvio`, the MuSig2 one after
   libp521's issue 3.

7. **Extend the Goose proofs.** The `pqwire` stream encoders, all nine
   message TLV sets, the whole `commitment_signed`, `TapLeafHash`,
   `Leaf.Script`, `Tree.LeafHash`, `Tree.Proof` and `pqtx`'s serializers
   are proved (2026-12-15), and `pqtx.SigHash` against btclean's
   `Sighash.Taproot.preimage` (2026-12-15, `wpSigHash`), `leafScript`
   against `PqChain.Script`'s leaves and every tree builder (`TreeRep`),
   and `TxOutFor`, `SpendPlan`, `Assemble`, `SpendTx`, `FundingTx` and
   four `Commitment` methods (2026-12-15), and `ObscuringFactor`,
   `Entry.Tree` and the anchor, second-level, claim, closing, sweep and
   fee-child builders (2026-12-16, the leaf spends under
   `LeafSpendSpec`), and the refinement of `LeafWitness` and
   `LeafSpend.Witness` to `PqChain.Tx.leafWitness` (2026-12-16,
   `leafSpend_witnesserSpecOn`, as `WitnesserSpecOn` on spends whose
   input index is in range, given `SignerSpec` and `KeyringSound`). In
   order next: restate the Builders2 leaf-spend theorems over
   `WitnesserSpecOn` so that `coin_witnesserSpecOn` discharges their
   `LeafSpendSpec`; then `Commitment`'s `Ordered`,
   which needs a stable-sort contract for `slices.SortStableFunc`, and
   `Outputs`, `IndexOf` and `Tx` on top of it.
   For the ledger, `offerOK` is proved against `offerOk` (2026-12-14), and
   `New`, `Add`, `Fulfill`, `Fail`, `receiveUpdate` and
   `receiveRevocation` against `execA` (2026-12-15). Next: `Sign` and
   `receiveSig`, which need specs of `Commitment.digest` (`maps.Keys`,
   `slices.SortFunc`, `fmt.Sprintf`, `strings.Join`) and an `enc` fixed by
   its format; `RequestTurn`, `receiveNoop`, `receiveYield` and the
   `Receive` dispatcher, which need no new library spec; and a lemma that
   `f.amt` may be chosen again away from held keys, which would bring a
   refused add retried at another amount, and a replayed id, under the
   theorems. Exit: each new theorem in `PqGoose/Audit.lean`'s
   list and `make goose` green. One question for the owner: whether
   `Tree.Root` should refuse an empty tree rather than recurse. The
   question of `offerOK` and wrapped sums is settled (2026-12-15):
   `offerOK` tests `covers(Balance(t, sender), 0, amt, reserve)`, and
   `wpOfferOK` now asks that the sender's balance be in [0, 2^64) and that
   what it has locked fit, not that `paid` and `out` do not wrap. What is
   left is to prove those bounds of the Go ledger's states, which needs the
   balance invariant for the Go table; the Lean model proves
   non-negativity of the table in the middle of a turn (the turn clause
   of `AInv`, by `ainv_reachableA`), and `fit_of_nonneg` gives the
   upper bounds from it and the opening balances fitting in a uint64.

## Hazards

- The scratchpad directory is shared between agents. On 2026-12-07 another
  agent ran stage one's mutation script by mistake while it was running here,
  and a mutation was left in `ledger/ledger.go` until a test caught it. Keep
  scratch files in a directory of your own.
- In `docs/formal/vcvio`, libp521's `FiatShamir.runtime` decides equality
  on the oracle's inputs classically, so it is not definitionally the
  `ProbCompRuntime.rom` of a statement with a computable instance, and
  `congr` or `rfl` between the two runs out of recursion depth on P-521's
  scalars. `PqVcv.Channel.Derived.runtime_eq_rom` bridges them with
  `Subsingleton.elim` on the instance.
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
- Perennial's own modules print `declaration uses sorry` warnings when
  `make goose` builds them, so its sorry check greps for `PqGoose/` paths
  only; `PqGoose/Audit.lean` is the check that cannot be fooled by a log
  line. A Goose proof is about the committed snapshot, so after any change
  to `pqwire`, `pqscript` or `pqtx` run `make goose-snapshot` and then
  `make goose`, and repair the proofs it breaks.
