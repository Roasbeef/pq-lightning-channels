# The machine-checked specification: what it is and how to check it

This page is where to start with the formal work in this repository. It says
what is specified, which parts a machine checks, how the parts are tied to
each other, what none of them covers, and how to read and check all of it
yourself.

The channel is a Lightning channel type for a base layer with hash-based
signatures. Every output is a tree of scripts with ECC leaves, spent by
P-521 signatures, and hybrid leaves, in which each P-521 check is followed
by a SHRINCS check. Both sets of signatures are exchanged on every update,
and updates take turns. The [design draft](../design.md) gives the reasons
and the [spec](../spec/README.md) the rules.

**Everything here is a proposal, and nothing here is proven secure.** The
base layer is a proposal with no BIP text, so every script is an assumption
about it. No theorem, model or test on this page says who can spend an
output outright. The theorems say what an accepted spend contains, what a
decoder accepts and what a model of one node can reach. The reductions of
[`vcvio`](vcvio/README.md) say that an adversary who spends a holder's leaf
on a signature hash the holder never signed yields a named forger or a
SHA-256 collision, with a bound, in the random oracle model. The model checkers say that
a small instance or a sample of schedules showed no violation. The section
[What is not covered](#what-is-not-covered) lists what a reader would have
to add.

## The layers

Each layer is a separate artifact. The column "Tied to its neighbours by"
says what connects a layer to the ones beside it: a theorem, generated data
that a build compares, shared names, or nothing but a person reading both.

| Layer | Where | What it checks | Tied to its neighbours by | Command |
|---|---|---|---|---|
| Prose spec | [`docs/spec`](../spec/README.md): four documents and two appendices | Nothing by machine. It is the normative text, with a rule identifier for every requirement | By hand. Every other layer cites its rule identifiers, and the rule maps at the end of documents 1 to 4 say where each rule lives | `make check` checks only that its links resolve |
| Base-layer rule and LeanScript | [btclean](https://github.com/Roasbeef/btclean) at the commit pinned in [`chain/lakefile.toml`](chain/lakefile.toml): `BtcLean.Script.Pq` and `LeanScript` | A model of the proposed output type. `verifyOutput` is the rule for a spend, and the `merkleroot` command turns a block of leaves into an output with spend theorems | To the spec by hand: rules BL1 to BL8 of [document 3](../spec/03-transactions-and-scripts.md#2-the-base-layer) are the model's first group of assumptions, and the rest are listed in btclean's `BtcLean/Script/Pq/README.md`. To the layers above by import: they state their theorems against this rule | `make chain` builds the modules it imports. btclean's own gates are in its repository |
| Wire codecs | [`chain/PqChain/Wire`](chain/README.md#what-is-proved) | Every TLV and the TLV sets of nine messages decode exactly what they encode, in one canonical form. The size of `commitment_signed` and how many HTLCs fit in one | To the spec by hand for the type numbers and field widths. The `commitment_signed` figures of [appendix A](../spec/appendix-sizes.md#4-the-size-of-commitment_signed), section 4, are taken from these theorems. The SHRINCS signature sizes are inputs, from the formula the Go test `TestSignatureSize` checks against signatures made at depths 1 to 12. No Go code encodes a message | `make chain` |
| Output trees | [`chain/PqChain/Script`](chain/README.md#the-output-trees-and-the-transactions), with every tree in [`Trees.lean`](chain/PqChain/Script/Trees.lean) | Each tree is a `merkleroot` block. The build prints each leaf's script and fails if it changes. A spend theorem for each tree lists exactly the witnesses the rule accepts, and script and proof lengths are theorems | To the base layer by theorem. To the spec by hand for the scripts, and by theorem for the lengths, which equal the figures of appendix A | `make chain` |
| Transactions | [`chain/PqChain/Tx`](chain/README.md#transactions) | Each transaction is a function that returns btclean's `Tx`. If the function returns a transaction, the rule accepts its witness. Every size of appendix A is reproduced | To the trees by theorem (`*_accepted`). To appendix A by `#guard`, with the differences from the model's extra bytes stated row by row | `make chain` |
| Witness-content properties | [`chain/PqChain/Props`](chain/README.md#the-channels-on-chain-properties) | What every accepted spend of each output contains: whose signatures, which lock, which preimage, and what a signature made in advance fixes | To the trees by theorem: each property is proved from the spend theorems | `make chain` |
| State machine | [`chain/PqChain/Flow`](chain/README.md#the-channel-as-a-state-machine), with the table in [`Machine.lean`](chain/PqChain/Flow/Machine.lean) | The channel's life as phases and thirteen steps. Along any run from the first state: every input that spends a channel output spends one an earlier step created, and under `Active` the rule accepts it. No outpoint is spent twice, and no value is created | To the transactions by construction, since each step calls a builder, and by theorem (`Run.accepted`). To the properties by theorem (`fire_path`, `Kind.paths`). To the ledger model by import and theorem (`commitmentOf`, `mirror_ofLedger_idle`) | `make chain` |
| Ledger model, with vectors replayed from Go | [`lean`](lean/README.md) | Two models of the leaf-reuse rule with a theorem over every trace. A model of the Go package `ledger` with invariants for every state one node can reach | To the Go ledger by generated vectors: 1738 recorded calls, which the build replays, and `make lean` fails if the recorded file is stale. To the spec by hand. To the state machine by import | `make lean` |
| TLA+ model | [`tla`](../../tla/README.md) | The turn protocol's properties P1 to P8 in every behaviour of a small bounded instance. Six mutants, each removing one rule, and a witness, are each refuted | To the spec by hand, through the rule map of [document 1](../spec/01-turn-protocol.md#12-rule-map). To the P model and the ledger's test harness by shared property names | `make tla` |
| P model | [`pmodel`](../../pmodel/README.md) | The same properties as monitors over random schedules of a larger instance, with a mutant case for each TLA+ mutant | To the TLA+ model by hand and by shared names. To the Go state machine by generated traces: the recorded traces are replayed into `chanfsm` by the test `TestPModelBridge` | `make pmodel`. The replay runs in `make check` |
| Signature reductions | [`vcvio`](vcvio/README.md), on [VCVio](https://github.com/Verified-zkEVM/VCVio) and libp521 at pinned commits | Reductions with bounds: P-521 EUF-CMA at the channel's signing count, imported from libp521; SHRINCS's stateful path (WOTS+C and FXMSS) to tweakable-hash properties; its stateless path (SLH-DSA) in the random oracle model; the binding of each path to the other's root; and a channel game whose winner yields a P-521 or SHRINCS forger or a SHA-256 collision | To libp521 and VCVio by import. To btclean's SHRINCS and to BIP 341 by vectors: 8 reference signatures and 4 trees, checked by `#guard`. To the ledger model by hand: its `NoReuse` is restated, not imported. To the chain package by hand: the game's rule restates the shape of a leaf's checks | `make vcvio` |
| Go code | `ledger`, `chanfsm`, `pqsig`, `chansig` at the repository root | Unit tests, a property harness, a transition table the tests enforce, and a seeded simulation of two machines with crashes and failed writes | To the Lean ledger model by the vectors, to the P model by the traces, to the spec by rule identifiers in comments. Nothing ties the Go code to the wire codecs, trees, transactions or state machine above: no Go code builds a message, a script or a transaction | `make check` |

The same layers as a diagram. A solid arrow is a tie a build checks, and a
dotted arrow is a tie made by hand.

```mermaid
flowchart TD
    spec["Prose spec<br/>docs/spec"]
    base["Base-layer rule and LeanScript<br/>btclean, pinned"]
    wire["Wire codecs<br/>PqChain.Wire"]
    trees["Output trees<br/>PqChain.Script"]
    tx["Transactions<br/>PqChain.Tx"]
    props["Witness-content properties<br/>PqChain.Props"]
    flow["State machine<br/>PqChain.Flow"]
    ledger["Ledger model<br/>docs/formal/lean"]
    tla["TLA+ model<br/>tla"]
    pm["P model<br/>pmodel"]
    go["Go code<br/>ledger, chanfsm, pqsig, chansig"]
    vcv["Signature reductions<br/>docs/formal/vcvio"]

    spec -. "rule ids, by hand" .-> base
    spec -. "rule ids, by hand" .-> wire
    spec -. "rule ids, by hand" .-> trees
    spec -. "rule map, by hand" .-> tla
    spec -. "rule map, by hand" .-> pm
    spec -. "rule ids, by hand" .-> go
    base -- "import, codec laws" --> wire
    base -- "import, spend theorems" --> trees
    trees -- "acceptance theorems" --> tx
    trees -- "theorems" --> props
    tx -- "each step calls a builder" --> flow
    props -- "path theorems" --> flow
    ledger -- "import, theorems" --> flow
    go -- "recorded calls, replayed" --> ledger
    tla -. "shared property names" .-> pm
    pm -- "recorded traces, replayed" --> go
    ledger -. "NoReuse restated, by hand" .-> vcv
    props -. "leaf checks restated, by hand" .-> vcv
```

## Read it in fifteen minutes

Four files, in this order. Each excerpt is copied from the file named, as it
is on this branch, and each file is compiled by `make chain`.

**1. The trees:
[`chain/PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean).** Every
output of the channel is one block: a line per leaf, with the leaf's kind,
its name in the spec and its requirements in script order. Read it beside
[document 3, section 4.5](../spec/03-transactions-and-scripts.md#45-received-htlc-outputs).
This is the received HTLC output:

```lean
merkleroot receivedHtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (paymentHash revHash : Hash256) (cltvExpiry : LockValue) where
  | ecc    htlc_revoke_ecc         => sig revocation
  | ecc    received_timeout_ecc    => sig remoteHtlc, after cltvExpiry
  | ecc    received_success_ecc    => sha256EqualVerify paymentHash, sig localHtlc, sig remoteHtlc
  | hybrid htlc_revoke_hybrid      => sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid received_timeout_hybrid => sig remoteHtlc, sig remotePqPayment, after cltvExpiry
  | hybrid received_success_hybrid =>
      sha256EqualVerify paymentHash, sig localHtlc, sig localPqHtlc, sig remoteHtlc,
      sig remotePqHtlc
```

The funding block is one of three that btclean defines and this package
imports. In btclean's `LeanScript/Examples/PqFunding.lean`, at the pinned
commit, it is:

```lean
merkleroot funding (pAgg : P521Key) (pq1 pq2 : ShrincsKey) where
  | ecc    funding_ecc    => sig pAgg
  | hybrid funding_hybrid => sig pAgg, sig pq1, sig pq2
```

After each block `Trees.lean` prints the scripts of its leaves, and the
build fails if the output changes. For the funding output:

```lean
/--
info: leaf funding_ecc (ECC): <pAgg> OP_CHECKSIG
leaf funding_hybrid (PQC): <pAgg> OP_CHECKSIGVERIFY <pq1> OP_CHECKSIGVERIFY <pq2> OP_CHECKSIG
-/
#guard_msgs in
#script funding
```

**2. The state machine:
[`chain/PqChain/Flow/Machine.lean`](chain/PqChain/Flow/Machine.lean).** The
file's header has a table of the steps with the transaction and the spec
rule of each. The definition below is that table as a function: the move of
an action from a phase, or `none` when the action is not a step from that
phase.

```lean
def step (rule : Rule) : Phase → Action → Option Move
  | .unfunded, .fund version lockTime coins keys value factor change opener acceptor =>
    openChannel rule version lockTime coins keys value factor change opener acceptor
  | .funded ch, .update opener acceptor openerSecret acceptorSecret =>
    ch.updated opener acceptor openerSecret acceptorSecret
  | .funded ch, .close version lockTime sequence leaf material outputs =>
    ch.closed rule version lockTime sequence leaf material outputs
  | .funded ch, .forceClose who leaf material =>
    ch.publish rule (ch.current who) leaf material
  | .funded ch, .publishRevoked index leaf material =>
    ch.revoked[index]?.bind fun r => ch.publish rule r.commitment leaf material
  | .published unspent, .sweepLocal i version lockTime hybrid material out =>
    sweepLocal rule unspent i version lockTime hybrid material out
  | .published unspent, .sweepRemote i version lockTime sequence hybrid material out =>
    sweepRemote rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .secondLevel i hybrid material =>
    secondLevel rule unspent i hybrid material
  | .published unspent, .remoteSuccess i version lockTime sequence hybrid material out =>
    remoteSuccess rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .remoteTimeout i version lockTime sequence hybrid material out =>
    remoteTimeout rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .ptlcClaim i hybrid material =>
    ptlcClaim rule unspent i hybrid material
  | .published unspent, .punish i version lockTime sequence hybrid material out =>
    punish rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .bump i lockTime coin out =>
    bump rule unspent i lockTime coin out
  | _, _ => none
```

**3. A property of one output:
[`chain/PqChain/Props/Htlc.lean`](chain/PqChain/Props/Htlc.lean).** A
theorem of this layer has the form "if the rule accepts this witness, then
the witness contains such and such". This one says that an accepted spend
of an offered HTLC output that carries neither the owner's HTLC signature
nor the revocation key's has the 32-byte preimage in its witness. Its
hypotheses are the tree's binding hypothesis and `Active`, both described
under [What is not covered](#what-is-not-covered).

```lean
theorem offeredHtlc_preimage (hbind : (k.offeredHtlc hash).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.offeredHtlc hash))
    (howner : ¬ Carries rule ctx (k.offeredHtlc hash) wit k.localHtlc.1)
    (hrev : ¬ Carries rule ctx (k.offeredHtlc hash) wit k.revocation.1) :
    RevealsPreimage32 wit hash.1 ∧ Carries rule ctx (k.offeredHtlc hash) wit k.remoteHtlc.1 := by
```

**4. A theorem about a whole run:
[`chain/PqChain/Flow/Run.lean`](chain/PqChain/Flow/Run.lean).** The
theorems about runs are here. This one has no hypothesis beyond the run
itself:

```lean
theorem Run.no_double_spend {s : State} {ms : List Move} (h : Run rule .start ms s) :
    (ms.flatMap Move.inputs).Nodup := by
```

Then read the tables of [`chain/README.md`](chain/README.md), which give
every theorem with its hypotheses and what a reader must add to it. For the
turn protocol, the matching short read is the properties table of
[document 1, section 10](../spec/01-turn-protocol.md#10-properties) and then
[`tla/README.md`](../../tla/README.md). The LeanScript book has a chapter on
these outputs, written from the base layer's side:
[Post-quantum outputs](https://github.com/Roasbeef/btclean/blob/master/LeanScript/docs/09-post-quantum-outputs.md).

## Headline results

One row per result, across all layers. "Binding" is `Output.Binding` for the
tree at hand and `Active` is the spend theorems' standing hypothesis: the
lock-time flags are on, and an accepted SHRINCS signature is at least 49
bytes. The toy channel is one channel built with toy signature schemes under
which anyone can sign, so a `#guard` on it shows that a definition evaluates
as stated and nothing about a real scheme. The section after the table says
where each number comes from.

| Claim | Hypotheses | Theorem or check | Kind |
|---|---|---|---|
| Every message's TLV set decodes what it encodes, and a decoder accepts an input only in its one canonical form | none | `Schema.decode_encode`, `Schema.decode_canonical` | Lean theorem |
| With an 854-byte commitment signature and 644-byte HTLC signatures, a `commitment_signed` fits in 65,535 bytes exactly when it has at most 70 HTLCs | none. The two sizes are inputs | `htlc_capacity` | Lean theorem |
| The script of every leaf has the length appendix A gives, for every choice of keys, for example 68 and 168 bytes for the two funding leaves | none for most. A three-byte `cltv_expiry` or a two-byte `to_self_delay` for the lock-time leaves | `FundingKeys.script_lengths` and the others of [the table](chain/README.md#outputs) | Lean theorem |
| For each output tree, the witnesses the base-layer rule accepts are exactly the listed spends of its leaves | binding, `Active` | `offeredHtlc_spend_iff`, `receivedHtlc_spend_iff`, `PaymentKeys.spend_iff` and the others | Lean theorem |
| With ECC leaves disabled, the accepted spends of each tree are exactly its hybrid ones | ECC leaves disabled, binding, `Active` | `offeredHtlc_disabled_spend_iff` and the others, `ecc_leaf_rejected` | Lean theorem |
| If a transaction builder returns a transaction, the rule accepts the witness of its base-layer input | the builder returns a transaction | `Commitment.tx_accepted`, `secondLevelTx_accepted`, `ptlcClaimTx_accepted`, `closingTx_accepted`, `spendTx_accepted` | Lean theorem |
| The transactions built for the toy channel have the virtual sizes of the model column of [the size table](chain/README.md#transactions), and the method of appendix A reproduces every figure of its two tables | none | `PqChain/Tx/Tests.lean`, `PqChain/Tx/Sizes.lean` | Lean `#guard` on the toy channel |
| A spend of `to_local` without the revocation key's signature satisfies the relative lock `to_self_delay` | binding, `Active` | `toLocal_delay` | Lean theorem |
| A spend of an offered HTLC output that carries neither the owner's HTLC signature nor the revocation key's has a 32-byte preimage of the payment hash in its witness | binding, `Active` | `offeredHtlc_preimage` | Lean theorem |
| A spend through a two-key leaf whose signatures under the remote node's HTLC key are the ones made in advance has the lock time, the version and the output of the transaction the remote node signed | `OnlySigned`, which is not proved and is where unforgeability would enter, and the collision hypotheses `SighashBinding` and `OutputHashBinding` | `TwoKey.presigned`, `TwoKey.lockTime_of_presigned`, `TwoKey.output_of_presigned` | Lean theorem |
| In a run from the first state, every input that spends a channel output names an output an earlier step created, with that amount and tree, and the rule accepts its witness | `Active`, and the wallet coin's tree within the proof depth. The step must exist | `Run.accepted` | Lean theorem |
| Along a run from the first state, no outpoint is spent twice | none | `Run.no_double_spend` | Lean theorem |
| No step creates value, and a whole life from funding to `closed` or to a resolved channel creates none | none for a run from the first state | `Run.value`, `Run.whole` | Lean theorem |
| Any witness the rule accepts for a channel output is on one of that output's paths | binding, `Active` | `Kind.paths`, `funding_paths` | Lean theorem |
| Four whole runs (a cooperative life, a unilateral close by each node, a revoked commitment published and punished) end in `closed` or resolved with 2, 11, 12 and 10 transactions, and nineteen bad steps are refused | none | `PqChain/Flow/Tests.lean` | Lean `#guard` on the toy channel |
| In the record model of one node's signer, no commitment number is signed with two different digests, in any order of prepare, persist, release, revoke and crash | a completed write is never lost | `no_leaf_reuse_record` | Lean theorem |
| The ledger model's invariant holds in every state one node can reach, and the node never sends two `commitment_signed` with one number and different digests | one node. The peer's messages are arbitrary | `wf_reachable`, `ledger_no_leaf_reuse` | Lean theorem |
| The ledger model gives the same result as the Go ledger on 1738 recorded calls | the calls the generator drew from a fixed seed | `PqChannels/Vectors/Check.lean` | Lean check of vectors generated from Go |
| P1 to P6, P8 and `PersistDiscipline` hold in every behaviour with two HTLC ids per node, hash locks only and one fault | the bounds of `Safety.cfg` | `Safety.cfg` | Model checked in TLA+, 16,515,010 distinct states |
| The same invariants hold with one id per node, both lock kinds, six faults and one corrupted signature | the bounds of `Faults.cfg` | `Faults.cfg` | Model checked in TLA+, 326,977 distinct states |
| A node that wants the turn gets it or the channel fails | weak fairness of the protocol and link processes, and the bounds of `Liveness.cfg`: one id, three faults, one corruption | `TurnLiveness` in `Liveness.cfg` | Model checked in TLA+, 162,724 distinct states |
| Removing any one of six rules breaks the property named for it | the bounds of each mutant's configuration | `MutOutOfTurnSig`, `MutSignBeforePersist`, `MutReplayNewUpdates`, `MutNoTurnBit`, `MutRevokeBeforeVerify`, `MutNoYield` | Refuted in TLA+, and the monitor fired in P |
| No monitor fired in the three honest cases | 2,000 random schedules of each case, which is a sample | `tcHonest`, `tcFaults`, `tcCorrupt` | P schedules |
| The Go state machine emits what the P model recorded, input by input | the committed traces: 4220 lines, 2109 inputs, 54 completed turns | `TestPModelBridge` | Go test |
| Every listed transition of the Go state machine is taken, and an unlisted one fails | none | `TestTableConformance`, `TestUnlistedTransitionFails` | Go test |
| A channel adversary who spends a holder's leaf on a signature hash the holder never signed yields the named forger `reduction r adv` against P-521 or the named finder `collisionFinder r adv` of a SHA-256 collision: its advantage is at most the sum of theirs. libp521's reduction turns the forger into a discrete-logarithm solver with probability at least `ε (ε / (qH + 1) - 1 / n)`, where `ε` is the forger's advantage less `qS (qS + qH) 2 / n` and `qS = updates * perUpdate + extra` | random oracle model; one holder key per game; the adversary's query counts | `channel_reduction`, `channel_ecc` | Lean theorem, a reduction |
| With ECC leaves disabled, the same game with the holder's SHRINCS key on its stateless path: the advantage is at most VCVio's SLH-DSA `securityBound` at SHRINCS's parameters plus the collision finder's probability. No discrete-logarithm term | random oracle model, with three independent oracles for SHRINCS's hashes; the stateless path only | `channel_pq`, `stateless_bound` | Lean theorem, a reduction |
| SHRINCS's stateful path at depth `d` (WOTS+C under a balanced FXMSS tree) is strongly unforgeable in VCVio's synchronized game up to the sum of six named reductions' advantages against the tweakable hash, with coefficients `2^d * 480` and `2^d * 7200` on the chain terms | standard model; GXMSS's uniform signer randomness | `fxmss_bound`, `wotsC_bound` | Lean theorem, a reduction |

### Where the numbers come from

The sizes 854, 644, 65,535, 70, 68 and 168, the transaction counts 2, 11, 12
and 10 and the nineteen refused steps are copied from
[`chain/README.md`](chain/README.md). The 49 bytes of `Active` are from the
same page. The 1738 recorded calls are copied from
[`lean/README.md`](lean/README.md) and are the value of `count` in
`PqChannels/Vectors/Data.lean`. The three state counts and the bounds of
each configuration are copied from [`tla/README.md`](../../tla/README.md),
which quotes the run of 2026-12-12, and the run of `make tla` made for this
page on the same day printed the same three counts. The 2,000 schedules are
the default of `pmodel/check.sh`, and the run of `make pmodel` made for this
page reported 0 bugs in 2,000 schedules for each honest case. The replay
figures are copied from the output of
`go test ./chanfsm/ -run TestPModelBridge -v` run for this page, and equal
those in [`pmodel/README.md`](../../pmodel/README.md). The thirteen steps of
the state machine are counted from the table in `Machine.lean`. The 2208
jobs and every time marked "made for this page" in the last table are from
this page's own runs, which [the handoff](../next.md) records.

## What is not covered

Each row is something no layer establishes. The last column says where the
limit is stated in full.

| Not covered | What that means here | Stated in |
|---|---|---|
| Knowledge and unforgeability | Stated as reductions in [`vcvio`](vcvio/README.md), random oracle model. `channel_reduction`: a channel adversary that spends a leaf needing the holder's key, on a signature hash the holder never signed, has advantage at most the EUF-CMA advantage of the named forger `reduction r adv` plus the probability that the named `collisionFinder r adv` outputs a SHA-256 collision. `channel_ecc` composes this with libp521's reduction to discrete logarithm on P-521, at `qS = updates * perUpdate + extra` signing and `qH` hash queries, with loss `qS (qS + qH) 2 / n`, at most `2^130 / 2^520` with at most `2^64` signing and `2^64` hash queries. `channel_pq` composes it, with ECC leaves disabled, with SHRINCS's stateless bound. What remains: the game embeds one holder key; SHRINCS's stateful path is bounded on its own (`fxmss_bound`, standard model) but not composed into the channel game; `channel_pq` stands for a rule whose SHRINCS check accepts only the stateless path, so a forged stateful signature is not counted by it; the stateless bound uses three independent oracles where SHRINCS uses one SHA-256, and `channel_ecc` uses libp521's typed challenge oracle rather than byte-level SHA-256; and the game's rule restates the chain package's leaf checks by hand rather than importing btclean's rule | [`vcvio/README.md`](vcvio/README.md#what-is-not-covered), [Props](chain/README.md#what-this-layer-does-not-do) |
| Key derivation | Rules KY1 to KY13 are not modelled. Nothing connects `revocation_pubkey` to a per-commitment secret, and nothing says two keys of a tree differ. The hash to a 521-bit scalar that the derivation needs is not specified | [Props](chain/README.md#what-this-layer-does-not-do), [open point 3](../spec/appendix-open.md#2-open-points) |
| MuSig2 | The aggregate funding key is one P-521 key in every Lean model. The nonce flow is argued in prose from lnd's code and is not model checked. The Go form in `chansig/musig.go` is not wired into the signer or verifier | [Script and Tx](chain/README.md#what-is-not-done), [the handoff](../next.md) |
| The message flows | The funding flow, the closing flow and reconnection are not modelled over the wire codecs. In the state machine `update` is one whole turn, so the states inside a turn are not states there. The TLA+ and P models cover the turn and reconnection over abstract messages, and nothing ties those messages to the codecs | [Flow](chain/README.md#what-this-layer-does-not-do-1), [`tla/README.md`](../../tla/README.md#not-modelled) |
| The chain and time | There are no blocks and no confirmations. A step checks a lock against its own transaction's fields, as the script does. Nothing says a revocation spend comes before the owner's delayed sweep, and nothing models a conflicting transaction outside a run. btclean's consensus model is not connected. Fees, fee rates and the relay rules of version 3 transactions are not modelled | [Flow](chain/README.md#what-this-layer-does-not-do-1), [Script and Tx](chain/README.md#what-is-not-done) |
| The `Binding` hypothesis | Replaced in the channel game by a reduction to a SHA-256 collision, with no oracle. `mem_leaves_or_collision`: if a climb from a leaf reaches a tree's root and the leaf is not in the tree, the named `extract` outputs two distinct SHA-256 inputs with one digest (tagged-hash inputs, or the two BIP 341 tag strings). In `channel_reduction` this is the term `Pr[collisionFinder r adv outputs a collision]`. The chain package's theorems still take `Output.Binding` as a hypothesis and are not restated over the game, so under them it still stands for "no collision is found" | [`vcvio/README.md`](vcvio/README.md#the-bounds), [the summary of the properties](chain/README.md#summary-of-the-properties) |
| SHRINCS itself | Only [`vcvio`](vcvio/README.md) models SHRINCS, as instances of VCVio's GXMSS and SLH-DSA checked against btclean's reference signatures; its limits are listed there. In the chain package its verification function is a parameter of the rule with no implementation, its signature sizes are inputs to the size theorems, and the toy scheme accepts anyone's signature. The Go package `pqsig` calls an implementation that is an unmerged pull request | [Wire](chain/README.md#what-is-proved), [`lean/README.md`](lean/README.md), [the handoff](../next.md) |
| The base layer | It is a model of a proposal with no BIP text. Its forms are assumptions: rules BL1 to BL8 of the spec, and choices made in btclean with no source, among them that there is no annex, that a SHRINCS item always ends in a hash-type byte, and that the 520-byte element limit is dropped | btclean's `BtcLean/Script/Pq/README.md`, [open point 1](../spec/appendix-open.md#2-open-points) |
| Adaptor signatures | The PTLC point lock is not modelled in the scripts: a completed adaptor signature is an ordinary P-521 signature to the rule. The adaptor scheme is an interface whose laws are hypotheses, and nothing constructs a real instance | [the adaptor interface](chain/README.md#the-adaptor-interface-and-libp521) |
| Two nodes in Lean | Every theorem about the ledger is about one node. Agreement between the two nodes (P2), one holder (P6), liveness (P7), honest runs not failing (P8) and forwarding (P9) are not stated in Lean. The TLA+ model checks P1 to P8 on bounded instances and the P model on samples. P9 is checked by nothing | [`lean/README.md`](lean/README.md#not-proved) |
| The Go code | Nothing is proved about the Go code. The Lean ledger model is tied to it by a differential check on recorded calls, which is evidence that the model was transcribed correctly. No Go code builds a message, a script, a tree or a transaction, the ECC half of `chansig` is secp256k1 standing in for P-521, and `chansig` still has the three modes of the earlier design | [`lean/README.md`](lean/README.md), [the handoff](../next.md) |
| Amounts | The Go ledger holds no amounts. Conservation is a theorem about an accounting the Lean model adds, and the same model proves a negative balance reachable, since no ledger rule bounds what a node offers. The state machine has whole satoshis and no reserve. Its closing amounts are not tied to the balances | [`lean/README.md`](lean/README.md#amounts), [Flow](chain/README.md#what-this-layer-does-not-do-1) |
| That a step exists | No theorem says that each output of a published commitment has a step that spends it. A step exists when material makes a witness the rule accepts, and who holds that material is not modelled | [Flow](chain/README.md#what-this-layer-does-not-do-1) |
| The open points of the spec | Appendix B lists 34 provisional choices and 18 open points, and seven resolutions of 2026-12-12 that await the owner's review. The Lean package records its own choices where the spec is silent | [appendix B](../spec/appendix-open.md), [choices in Script and Tx](chain/README.md#choices-where-the-spec-is-silent-or-ambiguous-1), [choices in Flow](chain/README.md#choices-where-the-spec-is-silent) |

## Check it yourself

All commands run from the repository root. Only `make check` is needed
before a change is called done; the others are run when their layer changes
and are not part of it.

| Command | Checks | Needs | Time |
|---|---|---|---|
| `make check` | `gofmt`, `go vet`, the Go tests under the race detector with coverage, and the documentation check | Go 1.27 | 122 seconds on the run made for this page, and 99 seconds on a run of 2026-12-09, as [the handoff](../next.md) records |
| `make chain` | The Lean package on btclean: the wire codecs, trees, transactions, properties, state machine, examples and axiom audits. Fails on any `sorry` | [elan](https://github.com/leanprover/elan). The first run fetches btclean, mathlib and mathlib's build cache | 1 minute 53 seconds from a fresh clone with mathlib's cache files already on the machine, and 13 seconds after a change to one module, as [`chain/README.md`](chain/README.md#building-it) records. The download of the cache was not timed. The run made for this page built 2208 jobs |
| `make lean` | The leaf-reuse models, the ledger model, its axiom audit and the replay of the calls recorded from Go. Fails if the recorded file is stale | elan, Go | 19 seconds on the run made for this page, from an empty build directory with the toolchain installed |
| `make tla` | Re-translates the PlusCal, then runs TLC on ten configurations: three must hold, and the witness and six mutants must be refuted | Java 11 or newer and `tla2tools.jar` (TLC 2.19) at `~/.local/share/tlaplus/tla2tools.jar`, or `JAVA` and `TLA2TOOLS` set | 493 seconds on the run [`tla/README.md`](../../tla/README.md) quotes, which shared the machine with a P run, and 199 seconds on the run made for this page, which shared it with the Lean builds |
| `make vcvio` | The signature reductions on VCVio and libp521: the P-521 bound, the SHRINCS reductions and vectors, the channel game and its two instances, and the axiom audit. Fails on any `sorry` | elan. The first run fetches VCVio, libp521 and mathlib and builds VCVio's HashSig library | Not timed from a fresh clone. The run made for this page used an existing build directory and built 8262 jobs |
| `make pmodel` | Compiles the P model, runs three honest cases and six mutant cases, and records the honest traces twice and compares them | P 3.0.4 and a .NET SDK, with `$HOME/.dotnet` and `$HOME/.dotnet/tools` on `PATH` and `DOTNET_ROOT=$HOME/.dotnet` when .NET is installed there | 9 minutes 30 seconds alone and 41 minutes 9 seconds sharing the machine with TLC, as [`pmodel/README.md`](../../pmodel/README.md) records, and 372 seconds on the run made for this page |

```sh
export PATH="$HOME/.elan/bin:$PATH"
make check
make chain
make lean
make tla
make pmodel
make vcvio
```

A passing run of each is the claim of this page and no more than that. To
see that a check can fail, the READMEs record what was removed and what
then failed: the mutants of [`tla/README.md`](../../tla/README.md), the
changes listed under "Checks that the checks bite" in
[`lean/README.md`](lean/README.md#checks-that-the-checks-bite), and the
decoder checks removed one at a time in
[`chain/README.md`](chain/README.md#the-examples-and-what-each-depends-on).
Each Lean package has an axiom audit that fails the build if a theorem's
axioms change. Every audited theorem depends only on Lean's three axioms
and, where it mentions the base-layer rule, on one `bv_decide` certificate
inherited from btclean's CompactSize codec.

## Where to go next

| For | Read |
|---|---|
| The rules | [The spec README](../spec/README.md), which gives the reading order of its documents |
| Every theorem of the Lean package on btclean, with hypotheses | [`chain/README.md`](chain/README.md) |
| The leaf-reuse models and the ledger model | [`lean/README.md`](lean/README.md) |
| The signature reductions and their bounds | [`vcvio/README.md`](vcvio/README.md) |
| The turn protocol's models | [`tla/README.md`](../../tla/README.md), [`pmodel/README.md`](../../pmodel/README.md) |
| How the checks of the turn protocol relate | [Verification layers](../wiki/concepts/verification-layers.md) |
| What is undecided | [Open questions](../wiki/open-questions.md), [appendix B](../spec/appendix-open.md) |
| Where the work stands | [The handoff](../next.md) |
