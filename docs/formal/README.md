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
decoder accepts, what a model of one node can reach, and which party has a
step that spends each output of a published commitment. That no other
party has one is stated only under named no-forgery hypotheses. The reductions of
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
| SHRINCS | btclean's `BtcLean/Crypto/Shrincs`, a transcription of the SHRINCS reference, with `Layout/`, a transcription of btcd's signer for its `Join` layouts and one-sided keys. [`chain/PqChain/Shrincs`](chain/README.md#shrincs) | That every signature the signer makes, for any valid layout and either path, verifies under the reference's `shrincsVerify`, and its size. In `PqChain`: the size figures, the closing-leaf checks of `pqsig`, a channel run in which every SHRINCS signature is real and each key signs at successive leaves, the generation and counters of every SHRINCS key (KY3 to KY11) with the derivations the spec leaves open as named parameters, and a funding-key signer whose state is the ledger's height, which uses no one-time leaf for two commitment messages in any reachable state | To the ledger model by import and theorem: `funding_no_leaf_reuse` is proved from `ledger_no_leaf_reuse`, and `own_unique` from `both_halves`. To btcd's Go by vectors: 43 signatures from 10 keys, made by the btcd module `go.mod` pins, which the Lean signer must reproduce byte for byte, and `make chain` fails if the file is stale. To the base-layer rule by instantiation: `shrincsSchemes` is the rule's SHRINCS verification in the run. To `pqsig` by hand, for `checkLeaf` and the closing layout | `make chain` runs `lake exe pqchain-shrincs` |
| Wire codecs | [`chain/PqChain/Wire`](chain/README.md#what-is-proved) | Every TLV and the TLV sets of nine messages decode exactly what they encode, in one canonical form. The size of `commitment_signed` and how many HTLCs fit in one | To the spec by hand for the type numbers and field widths. The `commitment_signed` figures of [appendix A](../spec/appendix-sizes.md#4-the-size-of-commitment_signed), section 4, are taken from these theorems. The size theorems take the SHRINCS signature sizes as arguments, and `PqChain.Shrincs.Sizes` proves them of the signatures the SHRINCS signer makes, so `htlc_capacity_signed` states the bound of 70 HTLCs with no size assumed. To the Go package `pqwire` by vectors the Lean decoders compute, and since 2026-12-15 for eight of the nine sets (all but `commitment_signed`) by Goose theorems | `make chain`, and `make goose` for the Goose theorems |
| Output trees | [`chain/PqChain/Script`](chain/README.md#the-output-trees-and-the-transactions), with every tree in [`Trees.lean`](chain/PqChain/Script/Trees.lean) | Each tree is a `merkleroot` block. The build prints each leaf's script and fails if it changes. A spend theorem for each tree lists exactly the witnesses the rule accepts, and script and proof lengths are theorems | To the base layer by theorem. To the spec by hand for the scripts, and by theorem for the lengths, which equal the figures of appendix A | `make chain` |
| Transactions | [`chain/PqChain/Tx`](chain/README.md#transactions) | Each transaction is a function that returns btclean's `Tx`. If the function returns a transaction, the rule accepts its witness. Every size of appendix A is reproduced | To the trees by theorem (`*_accepted`). To appendix A by `#guard`, with the differences from the model's extra bytes stated row by row | `make chain` |
| Witness-content properties | [`chain/PqChain/Props`](chain/README.md#the-channels-on-chain-properties) | What every accepted spend of each output contains: whose signatures, which lock, which preimage, and what a signature made in advance fixes | To the trees by theorem: each property is proved from the spend theorems | `make chain` |
| State machine | [`chain/PqChain/Flow`](chain/README.md#the-channel-as-a-state-machine), with the table in [`Machine.lean`](chain/PqChain/Flow/Machine.lean) | The channel's life as phases and thirteen steps. Along any run from the first state: every input that spends a channel output spends one an earlier step created, and under `Active` the rule accepts it. No outpoint is spent twice, and no value is created | To the transactions by construction, since each step calls a builder, and by theorem (`Run.accepted`). To the properties by theorem (`fire_path`, `Kind.paths`). To the ledger model by import and theorem (`commitmentOf`, `mirror_ofLedger_idle`) | `make chain` |
| Two nodes | [`chain/PqChain/Pair`](chain/README.md#two-nodes) | Two ledger models of `lean` joined by a network with disconnection and reconnection: P2, P6 and P8 over every behaviour and P7 under a named fairness hypothesis; the same world on encoded messages; the funding and closing flows on bytes; the MuSig2 nonce exchange between the nodes | To the ledger model by import: the nodes are its ledgers, unchanged. To the wire codecs by import: every message is encoded and decoded by `PqChain.Wire`. To the TLA+ model by hand: the properties are named as in `tla/README.md` | `make chain` |
| P-521 from libp521 | [`chain/PqChain/Ecc`](chain/README.md#p-521-from-libp521-verification-adaptor-signatures-musig2-and-keys) | The rule's P-521 verifier is libp521's executable one. libp521's adaptor scheme satisfies the laws of the adaptor interface, proved. The funding key is libp521's MuSig2 aggregate of the two funding keys, and the nonce flow of KY12 and KY13 is stated over libp521's session functions. The P-521 key derivations of KY1 to KY3 and BOLT 3's shachain, with the hash to a scalar as a parameter. One channel is checked with real P-521 signatures | To libp521 by import: a Lake dependency pinned to a commit of its `main`, on the same toolchain and mathlib. To the properties by theorem (`PqChain.Ecc.adaptor` instantiates their interface). To the trees and transactions by `#guard` on a channel built with derived keys and real signatures | `make chain` |
| Chain and relay policy | [`chain/PqChain/Chain`](chain/README.md#the-channel-on-a-chain) | The base-layer rule as a soft fork on btclean's `BlockConnects`. When a spend can confirm: the delay of `to_local`, the revocation race, the HTLC windows and the conflict on the funding output, under named hypotheses about miner inclusion and which coin a spend reads. BIP 431's rules 3 to 6 as a policy layer, and the stateless SHRINCS input over the child limit. A run of the state machine on a chain of 112 blocks that the checker accepts | To btclean's consensus model by import and theorem (`ValidChain.spend_unique`, `BlockConnects.relativeLock`). To the properties by theorem (`toLocal_confirms_after_delay` from `toLocal_delay`). To the state machine and the builders by construction: the chain's transactions are a run's | `make chain` |
| Knowledge and steps | [`chain/PqChain/Know`](chain/README.md#what-each-party-knows-and-that-a-step-exists) | What each party holds and has received, and its signing material computed with libp521's and the reference SHRINCS signers. For every output of a published commitment, which party has a step that spends it, under which condition, with the rule accepting its witness. Who else can have made a spend, under named no-forgery hypotheses. A run of the state machine from each party's view with real P-521 signatures | To the state machine, the transactions and the trees by theorem (`Steps` concludes `fire` and acceptance). To libp521 and SHRINCS by theorem over their signers (`able_p521`, `able_shrincs`, `able_revocation`). To the signature reductions by hand: `NoForgeryP521` and `NoForgeryShrincs` are the statements whose failure `channel_ecc` and `channel_pq` bound | `make chain` |
| Ledger model, with vectors replayed from Go | [`lean`](lean/README.md) | Two models of the leaf-reuse rule with a theorem over every trace. A model of the Go package `ledger` with invariants for every state one node can reach | To the Go ledger by generated vectors: 2137 recorded calls, which the build replays against the model with the bound on offers, balances included, and `make lean` fails if the recorded file is stale. For the bound on offers, also by theorem: the Goose proof `wpOfferOK` shows Go `offerOK` returns the model's `offerOk` while the sender's balance is in [0, 2^64). Since 2026-12-15 the Goose proofs `wpAdd`, `wpFulfill`, `wpFail`, `wpReceiveUpdate` and `wpReceiveRevocation` show those Go steps return what `execA` returns, under `LedgerRel`, which `wpNew` shows of a new ledger, and given the model's `WF` and the amount bounds. To the spec by hand. To the state machine by import | `make lean`, and `make goose` for the Goose theorems |
| TLA+ model | [`tla`](../../tla/README.md) | The turn protocol's properties P1 to P8 in every behaviour of a small bounded instance. Six mutants, each removing one rule, and a witness, are each refuted | To the spec by hand, through the rule map of [document 1](../spec/01-turn-protocol.md#12-rule-map). To the P model and the ledger's test harness by shared property names | `make tla` |
| P model | [`pmodel`](../../pmodel/README.md) | The same properties as monitors over random schedules of a larger instance, with a mutant case for each TLA+ mutant | To the TLA+ model by hand and by shared names. To the Go state machine by generated traces: the recorded traces are replayed into `chanfsm` by the test `TestPModelBridge` | `make pmodel`. The replay runs in `make check` |
| Signature reductions | [`vcvio`](vcvio/README.md), on [VCVio](https://github.com/Verified-zkEVM/VCVio) and libp521 at pinned commits | Reductions with bounds: P-521 EUF-CMA at the channel's signing count, imported from libp521; SHRINCS's stateful path (WOTS+C and FXMSS) to tweakable-hash properties; its stateless path (SLH-DSA) in the random oracle model; the binding of each path to the other's root; a channel game whose winner yields a P-521 or SHRINCS forger or a SHA-256 collision; the same game with both SHRINCS paths; and the game over several independent keys | To libp521 and VCVio by import. To btclean's SHRINCS and to BIP 341 by vectors: 8 reference signatures and 4 trees, checked by `#guard`. To the ledger model by hand: its `NoReuse` is restated, not imported. To the chain package by hand: `PqChain.Shrincs.Game.game_hypothesis` proves that restated predicate of the funding signer's log, and the two definitions are compared by reading. To the chain package by hand: the game's rule restates the shape of a leaf's checks | `make vcvio` |
| Go code | `ledger`, `chanfsm`, `pqsig`, `chansig`, `pqwire`, `pqscript` and `pqtx` at the repository root | Unit tests, a property harness, a transition table the tests enforce, a seeded simulation of two machines with crashes and failed writes, and the message codecs, output trees and transactions checked against vectors | To the Lean ledger model by the vectors, for `offerOK` by a Goose theorem, and since 2026-12-15 for `New`, `Add`, `Fulfill`, `Fail`, `receiveUpdate` and `receiveRevocation` by Goose theorems against `execA`. To the P model by the traces, to the spec by rule identifiers in comments. To the wire decoders and encoders, btclean's tagged, branch and TapLeaf hashes, the leaf scripts' token lists, the balanced-tree root and Merkle proofs, since 2026-12-15 the tree builders of `trees.go` with the root and output script of each PqChain output they build, and btclean's transaction codecs, txid and weight, and since 2026-12-15 btclean's BIP 341 signature hash for `pqtx.SigHash` and `Assemble`, `SpendTx` and `FundingTx` against btclean's `assemble` and `PqChain.Tx`'s `spendTx` and `fundingTx`, by Goose theorems over the translation of `pqwire`, `pqscript` and `pqtx`, under the named hypotheses of [What is not covered](#what-is-not-covered). To the wire codecs, trees and transactions by [vectors the Lean package computes](../wiki/implementation/chain-vectors.md) under `testdata/vectors`: 636 decoder inputs, 117 trees and 161 builder calls, which the Go tests reproduce byte for byte; `make chain` fails if they are stale. Nothing ties the Go code to the state machine | `make check`, `make chain` for staleness, and `make goose` for the Goose theorems |

The same layers as a diagram. A solid arrow is a tie a build checks, and a
dotted arrow is a tie made by hand.

```mermaid
flowchart TD
    spec["Prose spec<br/>docs/spec"]
    base["Base-layer rule and LeanScript<br/>btclean, pinned"]
    shrincs["SHRINCS signer and verifier<br/>btclean, PqChain.Shrincs"]
    wire["Wire codecs<br/>PqChain.Wire"]
    trees["Output trees<br/>PqChain.Script"]
    tx["Transactions<br/>PqChain.Tx"]
    props["Witness-content properties<br/>PqChain.Props"]
    flow["State machine<br/>PqChain.Flow"]
    ecc["P-521 from libp521<br/>PqChain.Ecc"]
    libp521["libp521's Lean package<br/>pinned"]
    chain["Chain and relay policy<br/>PqChain.Chain"]
    know["Knowledge and steps<br/>PqChain.Know"]
    ledger["Ledger model<br/>docs/formal/lean"]
    tla["TLA+ model<br/>tla"]
    pm["P model<br/>pmodel"]
    go["Go code<br/>ledger, chanfsm, pqsig, chansig,<br/>pqwire, pqscript, pqtx"]
    vcv["Signature reductions<br/>docs/formal/vcvio"]

    spec -. "rule ids, by hand" .-> base
    spec -. "rule ids, by hand" .-> wire
    spec -. "rule ids, by hand" .-> trees
    spec -. "rule map, by hand" .-> tla
    spec -. "rule map, by hand" .-> pm
    spec -. "rule ids, by hand" .-> go
    shrincs -- "instantiates SHRINCS verification" --> base
    shrincs -- "size theorems" --> wire
    go -- "btcd's signatures, replayed" --> shrincs
    base -- "import, codec laws" --> wire
    base -- "import, spend theorems" --> trees
    trees -- "acceptance theorems" --> tx
    trees -- "theorems" --> props
    tx -- "each step calls a builder" --> flow
    props -- "path theorems" --> flow
    ledger -- "import, theorems" --> flow
    libp521 -- "import, theorems" --> ecc
    props -- "adaptor interface, instantiated" --> ecc
    tx -- "builders, run with real signatures" --> ecc
    base -- "import, consensus model" --> chain
    props -- "theorems" --> chain
    flow -- "a run's transactions" --> chain
    go -- "recorded calls, replayed" --> ledger
    tla -. "shared property names" .-> pm
    pm -- "recorded traces, replayed" --> go
    wire -- "vectors, reproduced" --> go
    wire -- "Goose theorems, decoders" --> go
    base -- "Goose theorems, hashes and root" --> go
    ledger -- "Goose theorems, offerOK and steps" --> go
    trees -- "vectors, reproduced" --> go
    tx -- "vectors, reproduced" --> go
    ledger -. "NoReuse restated, by hand" .-> vcv
    ledger -- "import, leaf theorems" --> shrincs
    shrincs -. "game_hypothesis, by hand" .-> vcv
    props -. "leaf checks restated, by hand" .-> vcv
    flow -- "step theorems" --> know
    ecc -- "signer theorems, a run" --> know
    shrincs -- "signer theorems" --> know
    vcv -. "no-forgery hypotheses, by hand" .-> know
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
| With an 854-byte commitment signature and 644-byte HTLC signatures, a `commitment_signed` fits in 65,535 bytes exactly when it has at most 70 HTLCs | none. The two sizes are arguments | `htlc_capacity` | Lean theorem |
| The same bound holds of the signatures the SHRINCS signer makes: a stateful signature at depth d is 531 + ceil(d/8) + 16 d bytes, so 854 at depth 20 and 644 at depth 7, and a stateless one 5,777. With closing leaves the commitment signature is 870 bytes and the bound is still 70 | the keys come from `LayoutKey.generate` and the signatures from `LayoutKey.sign` | `htlc_capacity_signed`, `htlc_capacity_closing`, `balanced_sig_length`, `stateless_sig_length` | Lean theorem |
| Every signature the SHRINCS signer makes verifies under the reference's `shrincsVerify`, for any valid layout of btcd's, `Join` included, and every mode | the key comes from `LayoutKey.generate` | btclean's `shrincsVerify_sign` | Lean theorem |
| A stateful signature that `pqsig`'s `VerifyClosing` accepts for a closing leaf is refused by `VerifyWithClosing` at every height, and the reverse | `1 ≤ c ≤ 64` closing leaves and commitment leaves of depth at most 30, the bounds `pqsig` enforces | `verifyClosing_not_commitment`, `verifyCommitment_not_closing` | Lean theorem |
| The Lean signer reproduces 43 signatures from 10 keys of btcd's Go byte for byte, keys included, for balanced, unbalanced, joined, closing-leaf and one-sided keys, with leaves up to 13 deep, and verifies each | the vectors in `data/shrincs.csv` | `lake exe pqchain-shrincs` | Lean check of vectors generated from Go |
| The channel's transactions, built with real SHRINCS signatures and checked by the rule with the reference's verification, are accepted: the 19 spends of the toy channel's run and a close with one stateless signature. A signature by the wrong key or with one byte changed is refused | small keys, each signing at successive leaves, which `#guard` checks of the run's schedule. P-521 is the toy scheme | `PqChain/Shrincs/Run.lean`, run by `lake exe pqchain-shrincs` | Lean check, compiled |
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
| A spend of a revoked commitment's `to_local` that miners include within `d` blocks of a broadcast at `t`, with `t + d` below the coin's height plus `to_self_delay`, takes the coin: every spend of it on the chain carries the revocation key's signature, so the owner's delayed sweep never confirms there | `IncludedWithin` (miner inclusion), `ToLocalAt` (which coin the spends read), `Fresh`, binding, `Active`, a delay below `2 ^ 16`, CSV active from the coin's height | `revocation_first` | Lean theorem |
| A spend of `to_local` without the revocation key's signature confirms at least `to_self_delay` blocks above the coin, and a timeout of a received HTLC or an HTLC-timeout transaction only above `cltv_expiry` | the block connects under the soft fork, binding, `Active`; for the delay, a delay below `2 ^ 16` and CSV active; for the HTLC, a nonzero `cltv_expiry` below 500,000,000, and for the HTLC-timeout transaction that the builder returned it | `toLocal_confirms_after_delay`, `receivedHtlc_timeout_after_expiry`, `htlcTimeoutTx_after_expiry` | Lean theorem |
| On a valid chain no outpoint is spent twice, so a transaction outside a run that spends the funding output is not on a chain that holds the run's | `Fresh` | `ValidChain.spend_unique`, `funding_spent_once` | Lean theorem |
| A transaction with an input holding a stateless SHRINCS signature, 5,777 bytes, is over BIP 431's 1,000 virtual byte child limit | none. The sizes are by the method of appendix A | `stateless_input_over_child_limit` | Lean theorem |
| Run 4 on a chain of 112 blocks after genesis connects under the soft fork; the owner's delayed sweep is refused 1 and 143 blocks after the commitment and accepted at 144; a conflicting commitment is refused; a bad base-layer witness passes Core's rules and fails the soft fork | none | `PqChain/Chain/Life.lean` | Lean `#guard` on the toy channel |
| Any witness the rule accepts for a channel output is on one of that output's paths | binding, `Active` | `Kind.paths`, `funding_paths` | Lean theorem |
| Four whole runs (a cooperative life, a unilateral close by each node, a revoked commitment published and punished) end in `closed` or resolved with 2, 11, 12 and 10 transactions, and nineteen bad steps are refused | none | `PqChain/Flow/Tests.lean` | Lean `#guard` on the toy channel |
| libp521's adaptor scheme satisfies the adaptor interface's laws: a pre-signature that pre-verifies under `t*G`, completed with `t`, verifies, and `extract` on a pre-signature and a verifying signature with its nonce is a scalar of the point | the P-521 verifier is libp521's | `PqChain.Ecc.adaptor`, `adapt_verifies`, `extract_reveals` | Lean theorem |
| A claim of an offered PTLC and a success spend of a received PTLC reveal the scalar of any pre-signature they complete, with no hypothesis about the adaptor scheme | binding, `Active`, the P-521 verifier is libp521's | `PqChain.Ecc.Ptlc.offeredPtlc_claim_reveals`, `receivedPtlc_success_reveals` | Lean theorem |
| The revocation private key computed from the `revocation_basepoint` secret and the per-commitment secret is the private key of `revocation_pubkey`, and a signature made with it verifies under that key | the hash to a scalar is a parameter, any value | `revocation_of_secret`, `revocation_signs`, `commitKeys_revocation` | Lean theorem |
| A node's secret nonce for one commitment and funding leaf gives at most one partial signature, in any sequence of signing requests | the node takes a session's state only from its store and never derives it again. A node that derives its verification nonce again after a reconnection (KY13) relies on MC8, sending the same partial signature and not signing again, which is not modelled | `signOnce_twice`, `runSign_once` | Lean theorem over libp521's `attempt` |
| One channel with derived keys and real P-521 signatures: a MuSig2 funding spend through each funding leaf, a revocation spend signed from both secrets, and a PTLC claim from which the payment scalar is extracted are accepted, and changed witnesses are refused. The shachain gives BOLT 3's five vectors | the SHRINCS half is the toy scheme | `PqChain/Ecc/Tests.lean` | Lean `#guard` |
| For every output of a published commitment but the anchor, the party holding the keys the leaf names, under the leaf's condition, has a step of the state machine that spends it, and the rule with libp521's P-521 and the reference SHRINCS verifiers accepts the step's witness. The material is computed from the party's view by the real signers, and a revocation key from a received per-commitment secret | the signer returns a signature on the step's own signature hash (`SignsP521`, `SignsShrincs`); the counterparty's signatures held (`Countersigned`) for the second-level and claim steps; the outpoint not spent before; the lock condition on the spending transaction. The anchor is not covered: `bump_exists` stops at `step` | `toLocal_owner`, `toLocal_revoked`, `toRemote_remote`, `entry_revoked`, `offeredHtlc_remote`, `receivedEntry_remote`, `secondLevel_owner`, `offeredPtlc_remote` | Lean theorem |
| Every accepted spend of `to_local`, `to_remote` or an HTLC or PTLC output is on a signature hash that the holder of one of the output's keys signed | `NoForgeryP521` or `NoForgeryShrincs` for those keys, named in the statement. As statements about every signature they are false of any real scheme, since a forger that guesses the key wins; what `channel_ecc` and `channel_pq` bound is the probability that an adversary produces a counterexample within the channel's spends, tied by hand | `toLocal_taken`, `toRemote_taken`, `entry_taken` and their `_pq` forms | Lean theorem under named hypotheses |
| From node A's published commitment with six entries, each party takes the outputs `Who` names with its own view and libp521's signatures, in 13 transactions; after A's secret is revealed, node B takes `to_local` and every entry through the revocation leaves in 9; four steps without the needed material are refused | the SHRINCS half is not spent; signatures on `SIGHASH_DEFAULT` | `PqChain/Know/Run.lean` | Lean `#guard` |
| In the record model of one node's signer, no commitment number is signed with two different digests, in any order of prepare, persist, release, revoke and crash | a completed write is never lost | `no_leaf_reuse_record` | Lean theorem |
| The ledger model's invariant holds in every state one node can reach, and the node never sends two `commitment_signed` with one number and different digests | one node. The peer's messages are arbitrary | `wf_reachable`, `ledger_no_leaf_reuse` | Lean theorem |
| A funding-key signer whose counter is the ledger's height, signing with btclean's `LayoutKey.sign`, never uses one one-time SHRINCS leaf for two commitment messages in any state the ledger reaches, and two signatures at one leaf are the same bytes. Its log satisfies the `NoReuse` that the VCVio game's `history_of_noReuse` takes as its hypothesis | one node; a step's write and send are atomic, as in `ledger_no_leaf_reuse`; the bytes signed for a digest are a parameter; the tie to the VCVio game is by hand | `funding_no_leaf_reuse`, `same_leaf`, `game_hypothesis` | Lean theorem |
| The SHRINCS keys of KY3 to KY11, generated by btclean's `LayoutKey.generate`: a fixed key signing from its own counter reuses no leaf; the signer's per-commitment HTLC keys reuse no leaf over any list of signed commitments, two at one number included; the owner's reuse none over a run of the ledger, which holds one own commitment per number | the derivations the spec leaves open are named parameters; `HashSeparates`, `SignerSeparates` and `OwnerSeparates`, collision freedom of those derivations, are named hypotheses | `fixed_no_leaf_reuse`, `signer_no_leaf_reuse`, `own_unique`, `owner_no_leaf_reuse` | Lean theorem |
| With BOLT 2's bound on what a node offers (a positive amount, the minimum, the reserve, the count and the value in flight), no balance of the node's commitment, its record of the peer's or its in-flight commitment is negative, and the two balances and the locked value add up to the opening balances, in every state one node can reach | one node. The peer's messages are arbitrary. The bound's five values are parameters (`Limits`). Each HTLC's amount is one value for the whole run (`Funding.amt`) | `nonneg_reachableA`, `conserved_reachableA` | Lean theorem |
| A commitment built from a ledger commitment rounds each amount down to satoshis; its balances and entries fall short of the funding amount by the rounded-off millisatoshis divided by 1,000, less than the number of entries plus two, and its outputs, fee and that shortfall add up to the funding amount. A cooperative close the machine accepts pays at most the two ledger balances, and `ClosePays` pays the closee exactly its balance | `Solvent`, which `solvent_of_reachableA` derives from the bound on offers | `total_commitmentOf`, `shortfall_commitmentOf`, `outputs_conserved`, `closePays_le` | Lean theorem |
| Two honest nodes over a network that may cut the connection agree on both commitments whenever both rest, never both hold the turn, and never fail the channel, in every behaviour | none for a behaviour of the two-node world from a new channel | `agreement`, `one_holder`, `never_fails` | Lean theorem |
| A node that wants the turn holds it infinitely often | `Fair`: weak fairness of receiving, signing, the node's request and reconnection, and finitely many disconnections; stronger than the TLA+ model's fairness | `liveness` | Lean theorem |
| The same world on bytes, every message a typed TLV stream that the receiver decodes, reaches only encodings of worlds the message-level world reaches, so the three properties above hold on bytes | `Material.Opens`, which a test material meets, and the 2^64 bound of `Msg.Fits` | `wreach_sim`, `wired_agreement`, `wired_one_holder`, `wired_never_fails` | Lean theorem |
| In the MuSig2 exchange between the two nodes, with each nonce and partial signature encoded, both sign over the same nonces, and a signature the exchange returns verifies under the aggregate key (by libp521's `combine`, which checks before it returns) | `NonceSeed` is a parameter | `same_pairs`, `exchange_verifies` | Lean theorem; that it returns a signature is a `#guard` with libp521's keys |
| The ledger model with the bound on offers (`execA`) gives the same result and the same balances as the Go ledger on 2137 recorded calls | the calls the generator drew from a fixed seed | `PqChannels/Vectors/Check.lean` | Lean check of vectors generated from Go |
| P1 to P6, P8 and `PersistDiscipline` hold in every behaviour with two HTLC ids per node, hash locks only and one fault | the bounds of `Safety.cfg` | `Safety.cfg` | Model checked in TLA+, 16,515,010 distinct states |
| The same invariants hold with one id per node, both lock kinds, six faults and one corrupted signature | the bounds of `Faults.cfg` | `Faults.cfg` | Model checked in TLA+, 326,977 distinct states |
| A node that wants the turn gets it or the channel fails | weak fairness of the protocol and link processes, and the bounds of `Liveness.cfg`: one id, three faults, one corruption | `TurnLiveness` in `Liveness.cfg` | Model checked in TLA+, 162,724 distinct states |
| Removing any one of six rules breaks the property named for it | the bounds of each mutant's configuration | `MutOutOfTurnSig`, `MutSignBeforePersist`, `MutReplayNewUpdates`, `MutNoTurnBit`, `MutRevokeBeforeVerify`, `MutNoYield` | Refuted in TLA+, and the monitor fired in P |
| No monitor fired in the three honest cases | 2,000 random schedules of each case, which is a sample | `tcHonest`, `tcFaults`, `tcCorrupt` | P schedules |
| Goose's translation of `pqwire.ReadBigSize`, `ReadRecord` and `DecodeStream` returns what `PqChain.Wire`'s decoders return on every input, and `AppendBigSize`, `AppendRecord` and `EncodeStream` what its encoders return; of `pqscript.taggedHash`, `TapBranchHash`, `TapLeafHash`, `Tree.LeafHash`, `Tree.Root` and `Tree.Proof` returns btclean's tagged, branch and TapLeaf hashes, balanced-tree root and Merkle proof, with `Leaf.Script` returning a token list written for the proof (`leafScript`), which since 2026-12-15 is the script of the matching `PqChain.Script` leaf for each of the 18 leaf shapes; of `pqtx`'s serializers, `TxID`, `Weight` and `VSize` returns btclean's encodings and txid and `PqChain.Tx`'s weight and virtual size, for a transaction in the SegWit form (at least one non-empty witness), with the weight modulo 2^64 and the virtual size for a weight below 2^62; of `pqtx.SigHash` returns the value held in `ErrSigHash` exactly when btclean's BIP 341 preimage for the leaf is undefined and otherwise its `TapSighash` hash; of `pqtx.Assemble` returns what btclean's `assemble` returns, of `SpendTx` and `FundingTx` what `PqChain.Tx.spendTx` and `fundingTx` return, and of `TxOutFor`, `SpendPlan`, `Coin.Plan` and `FundingOut` the Lean outputs and plans; and of `ledger.Ledger.offerOK` returns the Lean model's `offerOk`; and of `ledger.New` gives a ledger related to the model's `Ledger.new`, and of `Add`, `Fulfill`, `Fail`, `receiveUpdate` and `receiveRevocation` returns what `execA` returns, keeping `LedgerRel` | `fmt.Errorf` returns a non-nil error; `sha256.Sum256` computes btclean's SHA-256; Go values held read-only stand for the Lean ones; a tree has at least one leaf; for an add to `offerOK`, the sender's balance before it is in [0, 2^64) and what it has locked and its live count fit in a uint64; for `offerOK`, that the turn is `Valid` over a `Clean` table, which is proved of the Lean model's states and not of the Go ledger's; for the ledger steps, `WF` of the Lean state, the same amount bounds, that the Go amount of an add is the model's `f.amt` of its key, and the package's error variables' values; for the `pqtx` builders, `TreeAssume` (a tree's `ScriptPubKey` returns the Lean output's script), `FundingTreeSpec` and `WitnesserSpec` (a plan's witnesser returns what the Lean plan's witness producer returns, not proved of `LeafSpend`); size bounds on inputs, listed in [`chain/README.md`](chain/README.md#the-go-code). Every triple is relative to Perennial's Go semantics and the packages' `Assumptions` classes, which are parameters | `wpReadBigSize`, `wpReadRecord`, `wpDecodeStream`, `wpEncodeStream`, `wpEncodeDecodeStream`, `wpTaggedHash`, `wpTapBranchHash`, `wpRoot`, `rootRange_balanced`, `wpLeafScript`, `wpLeafHash`, `wpRootLeaves`, `wpProof`, `wpSerializeNoWitness`, `wpTxID`, `wpSerializeSegwit`, `wpWeightSegwit`, `wpVSizeSegwit`, `wpSigHash`, `wpTxOutFor`, `wpSpendPlan`, `wpAssemble`, `wpCoinPlan`, `wpSpendTx`, `wpFundingOut`, `wpFundingTx`, `wpOfferOK`, `wpOfferOK_valid`, `wpNew`, `wpAdd`, `wpFulfill`, `wpFail`, `wpReceiveUpdate`, `wpReceiveRevocation`, `wpReadSet`, `wpDecodeWith`, `wpShutdownEncode`, `wpDecodeShutdownTlvs`, `wpDecodeShutdownTlvsLenient`, `wpChannelReadyEncode`, `wpDecodeChannelReadyTlvs`, `wpRevokeEncode`, `wpDecodeRevokeAndAckTlvs`, `wpOpenEncode`, `wpDecodeOpenChannelTlvs`, `wpFundEncode`, `wpDecodeFundingCreatedTlvs`, `wpReestEncode`, `wpDecodeChannelReestablishTlvs`, `wpCcEncode`, `wpDecodeClosingCompleteTlvs`, `wpCsEncode`, `wpDecodeClosingSigTlvs` | Lean theorem, a Go triple in Perennial's logic |
| The Go codecs, trees and transactions agree with Lean's: the same accepts and refusals on 636 decoder inputs, the same scripts, proofs and roots for 117 trees, and the same bytes, txids, weights and signature hashes for 123 transactions, with the same 38 refusals | the inputs the emitter drew from fixed seeds | `TestWireVectors`, `TestCommitmentSignedVectors`, `TestScriptVectors`, `TestTxVectors` | Go test of vectors generated from Lean |
| The Go state machine emits what the P model recorded, input by input | the committed traces: 4220 lines, 2109 inputs, 54 completed turns | `TestPModelBridge` | Go test |
| Every listed transition of the Go state machine is taken, and an unlisted one fails | none | `TestTableConformance`, `TestUnlistedTransitionFails` | Go test |
| A channel adversary who spends a holder's leaf on a signature hash the holder never signed yields the named forger `reduction r adv` against P-521 or the named finder `collisionFinder r adv` of a SHA-256 collision: its advantage is at most the sum of theirs. libp521's reduction turns the forger into a discrete-logarithm solver with probability at least `ε (ε / (qH + 1) - 1 / n)`, where `ε` is the forger's advantage less `qS (qS + qH) 2 / n` and `qS = updates * perUpdate + extra` | random oracle model; one holder key per game; the adversary's query counts | `channel_reduction`, `channel_ecc` | Lean theorem, a reduction |
| With ECC leaves disabled, the same game with the holder's SHRINCS key on its stateless path: the advantage is at most VCVio's SLH-DSA `securityBound` at SHRINCS's parameters plus the collision finder's probability. No discrete-logarithm term | random oracle model, with three independent oracles for SHRINCS's hashes; the stateless path only | `channel_pq`, `stateless_bound` | Lean theorem, a reduction |
| SHRINCS's stateful path at depth `d` (WOTS+C under a balanced FXMSS tree) is strongly unforgeable in VCVio's synchronized game up to the sum of six named reductions' advantages against the tweakable hash, with coefficients `2^d * 480` and `2^d * 7200` on the chain terms | standard model; GXMSS's uniform signer randomness | `fxmss_bound`, `wotsC_bound` | Lean theorem, a reduction |
| With both SHRINCS paths in the game (a rule whose SHRINCS check accepts either), the stateful signing oracle answering only the first request at each leaf (LF1): the advantage is at most the stateless `securityBound` at `qh` and `qs`, plus `fxmssTerm d K qf` of the named stateful forger `romSim (reductionY X r adv kx)`, plus the collision finder's probability | random oracle model for the stateless path, standard model for the stateful path; closing leaves of the `Join` layout are outside the stateful bound; three independent oracles for the stateless hashes. The two paths share one `pk_seed`, as in SHRINCS (`keygenCouple_shared`), but the stateful path's SHA-256 tweakable hash and the stateless random oracles are treated as unrelated functions, so an attack across the paths through the one SHA-256 is not covered | `channel_shrincs`, `channel_reduction_two`, `keygenCouple_shared` | Lean theorem, a reduction |
| A rule over `N` independent keys of one scheme: the advantage is at most the sum over `i < N` of the EUF-CMA advantages of the named forgers `embed X i (reduction r adv)`, plus the collision finder's probability | random oracle model, any scheme in it: the key-resampling step `Resample` is proved for every scheme there (`resample_rom`) | `channel_power`, `unforgeableAdvantage_power_le`, `resample_rom` | Lean theorem, a reduction |
| With the holder's P-521 keys derived from a basepoint by an additive public tweak (KY1's delayed and HTLC keys): the advantage is at most the EUF-CMA advantage against the basepoint of the named forger `untweak keyGen generator tw (reduction r adv)` plus the collision finder's probability, and libp521's reduction gives a discrete-logarithm solver with probability at least `ε (ε / (qH' + 1) - 1 / n)`, with `qH' = qH + qS + 1` and `ε` the forger's advantage less `qS (qS + qH') 2 / n`. The step from derived keys to the basepoint is an equality (`advantage_untweak`). `channel_power_derived` sums the EUF-CMA bound over independent basepoints; applying libp521's reduction to each term is not stated as a theorem | random oracle model; the tweak is read from the basepoint and the signed message, which stands for a challenge that hashes the key, and must be efficiently computable from them for the bound to mean anything; the hash to the tweak (open point 3) is a parameter; x-only normalization of the derived key is not modeled; the revocation key is the next row | `channel_derived`, `channel_power_derived`, `advantage_untweak`, `tweakLaws_p521` | Lean theorem, a reduction |
| With the holder's revocation keys `h1 • B + (p * h2) • G` on P-521, an affine tweak of the revocation basepoint `B`: the advantage is at most the EUF-CMA advantage against `B` of the named forger `unaffine keyGen generator mu tw (reduction r adv)`, which answers challenge queries divided by `h1`, plus the collision finder's probability, and libp521's reduction gives a discrete-logarithm solver with probability at least `ε (ε / (qH' + 1) - 1 / n)`, with `qH'` and `ε` as in the row above. The step to the basepoint is an equality (`advantage_unaffine`) | random oracle model; `h1` is a unit (by type), though that the hash is never zero is not proved; the forger computes the tweaks, and the additive one needs the per-commitment secret, so the bound means something only for spends after revocation (an argued reading, not a hypothesis: before it the bound is vacuous); the tweaks are read from the signed message, as above; the hash to a scalar is a parameter; x-only normalization not modeled | `channel_revocation`, `advantage_unaffine`, `affineLaws_p521` | Lean theorem, a reduction |

### Where the numbers come from

The sizes 854, 644, 65,535, 70, 68 and 168, the transaction counts 2, 11, 12
and 10 and the nineteen refused steps are copied from
[`chain/README.md`](chain/README.md). So are the SHRINCS figures 531 + ceil(d/8) + 16 d,
5,777 and 870, the 43 vectors and the 20 spends of the run with real SHRINCS
signatures, which `lake exe pqchain-shrincs` printed in the run that page
quotes. The 49 bytes of `Active` are from the
same page. The 2137 recorded calls are copied from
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
the state machine are counted from the table in `Machine.lean`. The 112
blocks, the 143 and 144 blocks of the delayed sweep, and the 1,000 virtual
bytes of BIP 431 are from [`chain/README.md`](chain/README.md#the-channel-on-a-chain),
where they are `#guard`s of `Life.lean` and `Policy.lean`; 144 is the toy
channel's `to_self_delay`. The 5,777 bytes are `shrincsStateless` of
`Script/Sizes.lean`. The 2208
jobs and every time marked "made for this page" in the last table are from
this page's own runs, which [the handoff](../next.md) records. The 3227
jobs are from the run of `make chain` of 2026-12-14 that
[`chain/README.md`](chain/README.md#building-it) quotes. The five shachain
vectors are BOLT 3's, appendix D, at the lightning/bolts commit that
`chain/README.md` names.

## What is not covered

Each row is something no layer establishes. The last column says where the
limit is stated in full.

| Not covered | What that means here | Stated in |
|---|---|---|
| Knowledge and unforgeability | Stated as reductions in [`vcvio`](vcvio/README.md), random oracle model. `channel_reduction`: a channel adversary that spends a leaf needing the holder's key, on a signature hash the holder never signed, has advantage at most the EUF-CMA advantage of the named forger `reduction r adv` plus the probability that the named `collisionFinder r adv` outputs a SHA-256 collision. `channel_ecc` composes this with libp521's reduction to discrete logarithm on P-521, at `qS = updates * perUpdate + extra` signing and `qH` hash queries, with loss `qS (qS + qH) 2 / n`, at most `2^130 / 2^520` with at most `2^64` signing and `2^64` hash queries. `channel_pq` composes it, with ECC leaves disabled, with SHRINCS's stateless bound. `channel_shrincs` puts both SHRINCS paths in the game, the stateful one with LF1 as its signer's state, and adds `fxmssTerm d K qf` of the named stateful forger to the bound. `channel_power` covers `N` independent keys with a sum of `N` named forgers' advantages, with no hypothesis: its key-resampling step `Resample` is proved for every scheme in the random oracle model (`resample_rom`), so for P-521 and for SHRINCS's stateless path. `channel_derived` covers the P-521 keys KY1 derives from a basepoint by an additive public tweak: the laws of the tweak are proved for libp521's Schnorr (`tweakLaws_p521`), the derived-key advantage equals that of a named forger against the basepoint (`advantage_untweak`), and the forger makes `qH + qS + 1` hash queries in libp521's reduction to discrete logarithm. `channel_power_derived` sums the EUF-CMA bound over independent basepoints. `channel_revocation` covers BOLT 3's revocation key, an affine tweak `h1 • B + (p * h2) • G` of the basepoint: the forger relabels the challenge oracle by `h1` (`advantage_unaffine`, an equality), and the bound means something for spends after the per-commitment secret is revealed, when the forger can compute the tweak (argued, not proved). `channel_shrincs` builds both SHRINCS paths from one `pk_seed` (`keygenCouple_shared`); it still treats the stateful path's SHA-256 and the stateless random oracles as unrelated. The chain package models what each party knows since 2026-12-14 (`PqChain.Know`): a view of held secrets and received signatures, pre-signatures and per-commitment secrets, with material computed by libp521's and the reference SHRINCS signers. "Only the holder of a key can spend" is stated there as `toLocal_taken`, `toRemote_taken`, `entry_taken` and their `_pq` forms, under the named hypotheses `NoForgeryP521` and `NoForgeryShrincs`. As statements about every signature these are false of any real scheme, since a forger that guesses the key wins; what the VCVio theorems above bound is the probability that an adversary produces a counterexample within the channel's spends; the tie between the two workspaces is by hand, and it cannot be one Lean statement, since the two packages are on different toolchains and the hypotheses name btclean's byte-level verifiers while the games name typed ones ([why](vcvio/README.md#what-is-not-covered)). What remains: the derived-key and revocation games read the tweaks from the signed message, which stands for a challenge that hashes the key and is argued, not proved, and the revocation bound means something only after the per-commitment secret is revealed; the stateless bound uses three independent oracles where SHRINCS uses one SHA-256, and VCVio's one-oracle step needs each oracle to be a single query, which `H_msg` (MGF1) and `PRF_msg` (HMAC) are not; the hypothesis this leaves (disjoint SHA-256 inputs across the five kinds of call, nested `H_msg` and keyed HMAC as random oracles) is named in [`vcvio/README.md`](vcvio/README.md#what-is-not-covered); `channel_ecc` uses libp521's typed challenge oracle rather than byte-level SHA-256; and the game's rule restates the chain package's leaf checks by hand rather than importing btclean's rule. No game covers a forgery under the MuSig2 aggregate key `P_agg`, which would need a partial-signing oracle: `channel_ecc` is single-signer, libp521 has no MuSig2 unforgeability reduction, and the hypothesis the channel needs, two-signer EUF-CMA with one honest signer, is named in [`vcvio/README.md`](vcvio/README.md#what-is-not-covered). The rest of the list, among them the signer's randomness, the closing `Join` layout and the replay of released signatures, is in [`vcvio/README.md`](vcvio/README.md#what-is-not-covered). Which messages an honest node signs is a parameter of `PqChain.Know`, not derived from the message flows, and the views are given, not derived from a run of two nodes | [`vcvio/README.md`](vcvio/README.md#what-is-not-covered), [Know](chain/README.md#what-each-party-knows-and-that-a-step-exists), [Props](chain/README.md#what-this-layer-does-not-do) |
| Key derivation | The P-521 derivations of KY1 to KY3 and the shachain are modelled in `PqChain.Ecc`, with the hash to a 521-bit scalar as a parameter, since the spec does not choose it. That two keys of a tree differ is a theorem under conditions on their scalars, and that the conditions hold is not modelled. Since 2026-12-14 the SHRINCS keys of KY3 to KY11 are generated by btclean's `LayoutKey.generate` in `PqChain.Shrincs.Keys`, with their counters: the funding key's is the ledger's height, the fixed keys' their own, and leaf `i` of each HTLC key signs the `i`-th second-level transaction. What remains are named parameters, the derivations the spec leaves open (the fixed keys' seeds, KY9's hash and derivation, KY10's derivation, the trees and the HTLC keys' mode), and named hypotheses, that those derivations have no collision on the keys a node makes (`HashSeparates`, `SignerSeparates`, `OwnerSeparates`). KY8's "exactly one leaf for each second-level transaction" cannot hold for one HTLC output, since btcd's smallest stateful tree has two leaves (`one_leaf_stateless`); the model asks for at least as many. The properties and the state machine take keys as given and do not use the derivation | [P-521 from libp521](chain/README.md#p-521-from-libp521-verification-adaptor-signatures-musig2-and-keys), [SHRINCS keys](chain/README.md#the-shrincs-keys-and-their-counters), [open point 3](../spec/appendix-open.md#2-open-points) |
| MuSig2 | Since 2026-12-14 `PqChain.Pair.Nonces` runs both nodes' sides of the nonce exchange for one funding leaf of one commitment over libp521's session functions, with every value that crosses the wire encoded and decoded by `PqChain.Wire`. `same_pairs`: both nodes sign over the same public pairs. `exchange_verifies`: a signature the exchange returns verifies under the aggregate key, which holds by libp521's `combine`, which checks before it returns; one `#guard` with libp521 keys shows that it returns one. `announce_stable`: a node announces the same nonce after a reconnection. What remains: no game bounds a forgery under `P_agg`, since `channel_ecc` is single-signer Schnorr and libp521 has no reduction for MuSig2; the needed hypothesis, two-signer EUF-CMA with one honest signer and a two-round signing oracle, is named in [`vcvio/README.md`](vcvio/README.md#what-is-not-covered); the nonce seed derivation is the parameter `NonceSeed` (open point 3); the exchange is a function of one session and is not composed into the two-node world, whose `commitment_signed` carries its signatures through the parameter `Material`; MC8 (sending the same partial signature after a reconnection) is not modelled; the flow is not model checked; and the trees and the state machine take `P_agg` as one key. `chansig` implements the flow in Go and is tested, not model checked | [Two nodes](chain/README.md#two-nodes), [P-521 from libp521](chain/README.md#p-521-from-libp521-verification-adaptor-signatures-musig2-and-keys) |
| The message flows | Since 2026-12-14 `PqChain.Pair` carries the funding flow, the update turn, reconnection and the closing flow through the codecs of `PqChain.Wire`, and the states inside a turn are states of the two-node world. Each message a node sends is a typed TLV stream that the other decodes. `wreach_sim`: every world the byte-level world reaches is the encoding of one the message-level world reaches, so P2, P6 and P8 hold on bytes (`wired_agreement`, `wired_one_holder`, `wired_never_fails`). `fund_agrees` and `close_agrees`: each flow completes and each node reads exactly what the other sent; these are theorems about the codecs, with no node state and nothing tying the funding flow's result to the two-node world's start. Named hypotheses: `Material` (how a commitment's signatures, points, secrets and nonces are made) and its law `Material.Opens` (for a signature at its digest's height, the receiver reads back the flag the sender sealed; a test material meets it, `testMaterial_opens`); `Msg.Fits` (every id and height below 2^64); the funding and closing flows run over a connection that stays up. Not modelled: the fixed fields other than the channel id, BOLT 2's `next_per_commitment_point` in `revoke_and_ack`, the data-loss fields of `channel_reestablish`, `payment_scalar`, a disconnection during funding, closing fee bumps, and corruption on the wire. The BOLT 2 and PR 1330 message types were recalled, not re-read | [Two nodes](chain/README.md#two-nodes), [`tla/README.md`](../../tla/README.md#not-modelled) |
| The chain and time | Since 2026-12-14 the channel's transactions are put in blocks that btclean's consensus model accepts, and the timing results are theorems. What is left: miner inclusion and which coin a spend reads are hypotheses (`IncludedWithin`, `ToLocalAt`), nothing models reorganisations or which chain a node follows, the theorems take height locks only, and the base-layer soft fork has no activation schedule. Relay is modelled for BIP 431's rules 3 to 6 only, without sigop adjustment, sibling eviction or ephemeral dust | [the channel on a chain](chain/README.md#what-this-layer-does-not-do-2) |
| The `Binding` hypothesis | Replaced in the channel game by a reduction to a SHA-256 collision, with no oracle. `mem_leaves_or_collision`: if a climb from a leaf reaches a tree's root and the leaf is not in the tree, the named `extract` outputs two distinct SHA-256 inputs with one digest (tagged-hash inputs, or the two BIP 341 tag strings). In `channel_reduction` this is the term `Pr[collisionFinder r adv outputs a collision]`. The chain package's theorems still take `Output.Binding` as a hypothesis and are not restated over the game, so under them it still stands for "no collision is found" | [`vcvio/README.md`](vcvio/README.md#the-bounds), [the summary of the properties](chain/README.md#summary-of-the-properties) |
| SHRINCS in the proofs | [`vcvio`](vcvio/README.md) models SHRINCS for the reductions, as instances of VCVio's GXMSS and SLH-DSA checked against btclean's reference signatures; its limits are listed there. In the chain package SHRINCS is transcribed and instantiated in one run, but the spend theorems, the properties and the state machine still take signature verification as a parameter, and the toy channels sign with toy schemes. The base layer does not say which SHRINCS context string a signature in a script is made under: the run uses `pqsig`'s, which `pqsig` calls a placeholder. The run's keys are small; since 2026-12-14 each signs at successive leaves, which `#guard` checks of the run's schedule. LF1 is tied to the signer: `funding_no_leaf_reuse` proves from the ledger model that a funding-key signer whose counter is the ledger's height never uses a leaf for two commitment messages (closing signatures and the reserve are outside its log), and `game_hypothesis` proves of its log the `NoReuse` that VCVio's `history_of_noReuse` assumes. That last tie is by hand, since the two packages are on different Lean toolchains and neither imports the other: what remains is that the two definitions, compared by reading, say the same. The signer is a model; the Go `pqsig.Signer` still holds no state (issue 26). The Go package `pqsig` calls an implementation that is an unmerged pull request of btcd | [`vcvio/README.md`](vcvio/README.md), [SHRINCS](chain/README.md#shrincs), [the handoff](../next.md) |
| The base layer | It is a model of a proposal with no BIP text. Its forms are assumptions: rules BL1 to BL8 of the spec, and choices made in btclean with no source, among them that there is no annex, that a SHRINCS item always ends in a hash-type byte, and that the 520-byte element limit is dropped | btclean's `BtcLean/Script/Pq/README.md`, [open point 1](../spec/appendix-open.md#2-open-points) |
| Adaptor signatures | No script holds the point: a completed adaptor signature is an ordinary P-521 signature to the rule. libp521's scheme is an instance of the adaptor interface with its laws proved, so the PTLC theorems hold for it. That the claim's witness item completes the owner's pre-signature is still a hypothesis, which is where unforgeability would enter | [the adaptor interface](chain/README.md#the-adaptor-interface-and-libp521), [P-521 from libp521](chain/README.md#adaptor-signatures) |
| Two nodes in Lean | Since 2026-12-14 `PqChain.Pair` puts two ledger models side by side over a network that delivers each direction in order, interleaves the two directions, drops everything in flight on a disconnection or crash, and reconnects through `channel_reestablish`. Over every behaviour, with no bound on its length: agreement when both rest (P2, `agreement`), one holder (P6, `one_holder`), honest runs never fail (P8, `never_fails`), and a node that wants the turn holds it infinitely often (P7, `liveness`) under the named hypothesis `Fair`: weak fairness of receiving, signing, the node's own request and reconnection, and finitely many disconnections. No behaviour meeting `Fair` is constructed in Lean. `Fair` is stronger than the TLA+ model's hypothesis: fairness per step rather than per process, and the node wants the turn for the whole behaviour. What remains: no step corrupts or forges a message, so P8 is about honest nodes only; P1, P3, P4, P5 and `PersistDiscipline` are proved for one node in `lean` and not restated for the pair; amounts are not modelled. P9 (forwarding) stays open: the spec leaves forwarding out of the turn protocol (section 11 of document 1), and no model has a second channel to forward to | [Two nodes](chain/README.md#two-nodes), [`lean/README.md`](lean/README.md#not-proved) |
| The Go code | Since 2026-12-14 `make goose` proves Go triples about Goose's translation of the Go source, checked by the kernel that checks the Lean package on btclean: `pqwire.ReadBigSize`, `ReadRecord` and `DecodeStream` return what `PqChain.Wire`'s decoders return, accept and refuse alike; `AppendBigSize`, `AppendRecord` and `EncodeStream` return its encodings, and the stream round trip holds through the two Go functions; `pqscript.taggedHash`, `TapBranchHash` and `TapLeafHash` return btclean's hashes, `Tree.Root` the root of btclean's balanced tree over the leaf hashes, and `Tree.Proof` btclean's Merkle proof; `Leaf.Script` returns `leafScript`, a token list written for the proof. Since 2026-12-15 `leafScript` of each of the 18 leaf shapes is the script of the matching `PqChain.Script` leaf, every builder of `trees.go` (`FundingKeys.Tree`, `PaymentKeys.Tree`, `ToLocal`, `SecondLevel`, `ToRemote`, `revokeEcc`, `revokeHybrid` and the four HTLC and PTLC builders) returns a tree that is the PqChain output (`TreeRep`), leaf for leaf, given Go keys that hold PqChain's (`CommitKeysRep` and its siblings), and `Tree.Root` and `Tree.ScriptPubKey` of such a tree return PqChain's root and output script under `RuleRep`. Of `pqtx`, the serializers return btclean's transaction codecs, `TxID` its txid, and `Weight` and `VSize` `PqChain.Tx`'s weight (modulo 2^64) and virtual size; `Serialize` always writes the marker and flag, so only the SegWit form is tied to a btclean `Tx`. Since 2026-12-15 `SigHash` returns the value held in `ErrSigHash` (which `errors.New` makes non-nil, by the package initialisation the proofs do not cover) exactly when btclean's `Sighash.Taproot.preimage`, with no annex and the BIP 342 extension of the leaf, is undefined, and otherwise btclean's `TapSighash` tagged hash of it, for spent-output scripts under 2^62 bytes; the vectors carry only two of the seven hash types, and the theorem covers all seven. Since 2026-12-15 `pqtx.Assemble` returns what btclean's `assemble` returns, `SpendTx` and `FundingTx` what `PqChain.Tx.spendTx` and `fundingTx` return, and `TxOutFor`, `SpendPlan`, `Coin.Plan` and `FundingOut` the Lean outputs and plans, under the hypotheses `TreeAssume`, `FundingTreeSpec` (a tree's `ScriptPubKey` returns the Lean output's script; `wpScriptPubKeyTreeRep` gives this for a tree under `TreeRep`, but the join is not yet stated as a theorem) and `WitnesserSpec` (a plan's witnesser returns what the Lean plan's witness producer returns). For the ledger, `Ledger.offerOK` returns the Lean model's `offerOk`, through triples for `Table.apply`, `set`, `with`, the sums over a table and `covers`, under an abstraction `TableRel` from the Go table's map to the Lean table and a precondition, for an add, that the sender's balance in the table before it is in [0, 2^64) and that what it has locked and its live count fit in a uint64. Since 2026-12-15 `offerOK` reads the balance through `Funding.Balance` rather than the sums `paid` and `out`, which wrap after 2^64 millisatoshis of settlement since a table keeps its fulfilled entries; `Balance` is exact modulo 2^64, so the sums may wrap. Non-negativity of that table, in the middle of a turn, is the turn clause of `AInv`, which `ainv_reachableA` proves of the Lean model's states, and `fit_of_nonneg` derives the two upper bounds from both balances being non-negative and the opening balances summing to less than 2^64; neither is proved of the Go ledger's states. From a table whose balance is negative, which the model proves unreachable, Go's `Balance` wraps and `offerOK` would accept an add the model refuses. `wpOfferOK_valid` also takes that the turn is `Valid` over a `Clean` table, which is proved of the Lean model's states, not of the Go ledger's. Every triple is relative to Perennial's Go semantics and the packages' `Assumptions` classes, which are parameters, not instantiated here. The proofs take named hypotheses: `fmt.Errorf` returns a non-nil error, `sha256.Sum256` computes btclean's SHA-256, and Go values held read-only stand for the Lean ones; `wpLeafHash` proves the leaf-hash hypothesis of `wpRoot`. The `pqtx` theorems' audit also admits the two `bv_decide` certificates of btclean's CompactSize codec, which `PqChain.Chain` carries too. `Tree.Root` of an empty tree does not return in Go, and `wpRoot` assumes at least one leaf. Not proved: the `pqwire` message codecs other than, since 2026-12-15, the encoders and strict and lenient decoders of the eight sets other than `commitment_signed`, which also take that `fmt.Sprintf` returns and that the package's error variables and the sets' `known` variables hold fixed values; the `commitment_signed` set and the whole `commitment_signed`; `Tree.Proof` stated through `TreeRep` (the vectors tie Go's proofs to PqChain's output trees), and `pqtx`'s `LeafWitness` and the transaction builders other than `TxOutFor`, `SpendPlan`, `Assemble`, `Coin.Plan`, `SpendTx`, `FundingOut` and `FundingTx` (the commitment's methods, `Entry.Tree`, the anchor, second-level, claim, closing, sweep and fee-child builders); for those the vectors computed by the Lean package remain the only tie, evidence on the inputs they hold and not a proof. `WitnesserSpec` cannot be proved of `LeafSpend` as stated, because Go's `LeafWitness` is not `PqChain.Tx.leafWitness`: Go's `pqscript.Rule` has no `eccDisabled`, so it does not refuse an ECC leaf under a rule that disables ECC, and it has no check that the stack and the leaf's peak fit in 1,000 items. Since 2026-12-15 `New`, `Add`, `Fulfill`, `Fail`, `receiveUpdate` and `receiveRevocation` are proved against `execA` under `LedgerRel`, a relation of the whole Go ledger to the Lean one whose digest encoding `enc` is a parameter; they take `WF` and the amount bounds of the Lean state, which are not proved of the Go ledger's states, so they do not chain over a Go run, and an add refused and retried at another amount for one id is outside them, since the model's amounts are one function for the run. `Sign`, `receiveSig` (which compute the digest with `fmt.Sprintf` over sorted keys, not proved to encode the model's digest), `Receive`, `RequestTurn`, `receiveNoop`, `receiveYield` and `Reestablish` are tied to the Lean model only by the differential check on recorded calls. `pqtx` does not verify the signatures its signer returns and does not check the 1,000-item stack bound, both of which the Lean satisfier does. No Go code drives the builders from the state machine | [The Go code](chain/README.md#the-go-code), [`lean/README.md`](lean/README.md), [the handoff](../next.md) |
| Amounts | The Lean ledger model carries amounts in millisatoshis and, as a layer over its steps, BOLT 2's bound on what a node offers, and proves balances non-negative and the total conserved in every state reachable with the bound. Each HTLC's amount is one value for the whole run (`Funding.amt`), so an id the Go ledger re-offers at another amount after a dropped turn, which it allows since an unsigned turn is not persisted, is outside those theorems. Since 2026-12-14 the Go ledger carries an amount on each add and applies the same bound (`offerOK`), with the limits as configuration under the model's names, and the differential check replays 2137 recorded calls against `execA` and compares the balances; the Go harness checks both properties after every step of random runs. That ties the code to the theorems on the recorded calls only, except `offerOK` itself, which `wpOfferOK` proves returns `offerOk` while the sender's balance is in [0, 2^64) and what it has locked fits in a uint64, and since 2026-12-15 `Add`, `Fulfill`, `Fail`, `receiveUpdate` and `receiveRevocation`, which Goose theorems prove return what `execA` returns given those bounds of the Lean state; the theorems take the add's amount to be `Funding.amt` of its key, so a refused add retried at another amount is outside them. Since 2026-12-15 `offerOK` reads the balance rather than `paid` and `out`, which count every fulfilled HTLC the channel has settled and wrap after 2^64 millisatoshis of it; `TestOfferBoundWrappedSums` checks an add after such a wrap. `New` does not check that the two opening balances sum to less than 2^64, which the Go arithmetic assumes. The bound's values (reserve, minimum, count, value in flight) are named parameters in both, since the spec leaves amounts out, and the fee is 0. The chain package rounds the ledger's amounts to satoshis and ties the commitment and closing amounts to the balances; two of its choices are recorded, not specified: the rounded-off millisatoshis go to the miner, not to the anchor CT9 describes, and the closing split is BOLT 2's simple close as recalled | [`lean/README.md`](lean/README.md#amounts), [the ledger in Flow](chain/README.md#the-ledger), [Flow](chain/README.md#what-this-layer-does-not-do-1) |
| That a step exists | Closed on 2026-12-14 by `PqChain.Know.Who`, under named hypotheses. For every output of a published commitment, the party holding the material has a step that `fire` takes and whose witness the rule with libp521's and the reference SHRINCS verifiers accepts: `toLocal_owner` (after `to_self_delay`), `toLocal_revoked` and `entry_revoked` (the owner's per-commitment secret received), `toRemote_remote`, `offeredHtlc_remote` (preimage known), `receivedEntry_remote` (at `cltv_expiry`), `secondLevel_owner` and `offeredPtlc_remote`. For the anchor, `bump_exists` says only that `step` returns a move when the wallet coin's leaf is ready. What remains as hypotheses: the signer returns a signature on the step's own signature hash (`SignsP521`, `SignsShrincs`, through `HoldsP521` and `HoldsShrincs` at `StepSighash`), since each signer refuses some messages; the counterparty's second-level and claim signatures are held (`Countersigned`), which `commitment_signed` would hand over but no model of the message flow derives; the outpoint was not spent before, since a run does not prove transaction ids unique; the lock conditions are on the spending transaction, and that the chain reached them is `PqChain.Chain`'s; the hash to a scalar is a parameter. `PqChain.Know.Run` checks every step on one channel with real P-521 signatures; no SHRINCS leaf is spent in that run | [Know](chain/README.md#what-each-party-knows-and-that-a-step-exists) |
| The open points of the spec | Appendix B lists 34 provisional choices and 18 open points, and seven resolutions of 2026-12-12 that await the owner's review. The Lean package records its own choices where the spec is silent | [appendix B](../spec/appendix-open.md), [choices in Script and Tx](chain/README.md#choices-where-the-spec-is-silent-or-ambiguous-1), [choices in Flow](chain/README.md#choices-where-the-spec-is-silent) |

## Check it yourself

All commands run from the repository root. Only `make check` is needed
before a change is called done; the others are run when their layer changes
and are not part of it.

| Command | Checks | Needs | Time |
|---|---|---|---|
| `make check` | `gofmt`, `go vet`, the Go tests under the race detector with coverage, and the documentation check | Go 1.27 | 122 seconds on the run made for this page, and 99 seconds on a run of 2026-12-09, as [the handoff](../next.md) records |
| `make chain` | The Lean package on btclean and libp521: the wire codecs, trees, transactions, properties, state machine, SHRINCS, P-521 and chain modules, examples and axiom audits, then the SHRINCS vectors and the run with real signatures, and last `make vectors-check`. Fails on any `sorry`, on stale vectors or on a failed check | [elan](https://github.com/leanprover/elan) and Go. The first run fetches btclean, libp521, mathlib and mathlib's build cache | 1 minute 53 seconds from a fresh clone with mathlib's cache files already on the machine, and 13 seconds after a change to one module, as [`chain/README.md`](chain/README.md#building-it) records. The download of the cache was not timed. The run made for this page built 2208 jobs. On 2026-12-14 the SHRINCS modules alone built 2237 jobs, libp521 alone 3227 and the chain layer alone 2301, and `lake exe pqchain-shrincs` took 89 seconds of wall time on a run of its own; after the run's keys moved to successive leaves it took 64.82 seconds, on arm64 macOS on a run of its own, of which the channel run was 9713 ms |
| `make goose` | Checks that the Goose snapshot of `pqwire`, `pqscript`, `pqtx` and `ledger` matches the Go source, then builds the Goose proofs of the Lean package on btclean and their axiom audit. Fails on a stale snapshot, on any `sorry` in them, or on an axiom outside the allowlist | elan and Go. The first run builds Perennial from source | 141 seconds on an Apple M4 Max with btclean and mathlib already built and Perennial's build output deleted, and 13 seconds with nothing changed, as [`chain/README.md`](chain/README.md#the-gate) records (119 and 7 seconds before the ledger proofs). Not timed from a fresh clone |
| `make vectors-check` | Recomputes the vectors under `testdata/vectors` from the Lean package into `docs/formal/chain/.lake/vectors-fresh` and fails if they differ from the committed ones. `make chain` runs it last | elan | 3 minutes 48 seconds of wall time and 57 seconds of user CPU on one run, under load from another build |
| `make vectors` | Rewrites `testdata/vectors` from the Lean package. Run on purpose after a change to the Lean definitions, never to make a test pass | elan | as `make vectors-check` |
| `make lean` | The leaf-reuse models, the ledger model, its axiom audit and the replay of the calls recorded from Go. Fails if the recorded file is stale | elan, Go | 19 seconds on the run made for this page, from an empty build directory with the toolchain installed |
| `make tla` | Re-translates the PlusCal, then runs TLC on ten configurations: three must hold, and the witness and six mutants must be refuted | Java 11 or newer and `tla2tools.jar` (TLC 2.19) at `~/.local/share/tlaplus/tla2tools.jar`, or `JAVA` and `TLA2TOOLS` set | 493 seconds on the run [`tla/README.md`](../../tla/README.md) quotes, which shared the machine with a P run, and 199 seconds on the run made for this page, which shared it with the Lean builds |
| `make vcvio` | The signature reductions on VCVio and libp521: the P-521 bound, the SHRINCS reductions and vectors, the channel game, its instances, the two-path and several-key games, and the axiom audit. Fails on any `sorry` | elan. The first run fetches VCVio, libp521 and mathlib and builds VCVio's HashSig library | Not timed from a fresh clone. The run made for this page used an existing build directory and built 8274 jobs |
| `make pmodel` | Compiles the P model, runs three honest cases and six mutant cases, and records the honest traces twice and compares them | P 3.0.4 and a .NET SDK, with `$HOME/.dotnet` and `$HOME/.dotnet/tools` on `PATH` and `DOTNET_ROOT=$HOME/.dotnet` when .NET is installed there | 9 minutes 30 seconds alone and 41 minutes 9 seconds sharing the machine with TLC, as [`pmodel/README.md`](../../pmodel/README.md) records, and 372 seconds on the run made for this page |

```sh
export PATH="$HOME/.elan/bin:$PATH"
make check
make chain
make lean
make tla
make pmodel
make vcvio
make goose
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
inherited from btclean's CompactSize codec. The theorems about blocks carry
a second certificate from the same codec, which enters through btclean's
transaction codec. btclean's own audit admits both, and no proof in this
repository uses `bv_decide`.

## Where to go next

| For | Read |
|---|---|
| The rules | [The spec README](../spec/README.md), which gives the reading order of its documents |
| The Lean definitions of the keys, scripts, transactions and messages, quoted, with links | [`definitions.md`](definitions.md) |
| Every theorem of the Lean package on btclean, with hypotheses | [`chain/README.md`](chain/README.md) |
| The leaf-reuse models and the ledger model | [`lean/README.md`](lean/README.md) |
| The signature reductions and their bounds | [`vcvio/README.md`](vcvio/README.md) |
| The turn protocol's models | [`tla/README.md`](../../tla/README.md), [`pmodel/README.md`](../../pmodel/README.md) |
| How the checks of the turn protocol relate | [Verification layers](../wiki/concepts/verification-layers.md) |
| What is undecided | [Open questions](../wiki/open-questions.md), [appendix B](../spec/appendix-open.md) |
| Where the work stands | [The handoff](../next.md) |
