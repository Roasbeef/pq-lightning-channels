import PqChain.Flow.Resolution
import PqChain.Flow.Ledger
import PqChain.Tx.Tests

/-!
  # The channel's life, run on the toy channel

  **The base layer is a proposal with no BIP text.** The signature schemes
  here are the toys of `PqChain/Tx/Tests.lean`: anyone can make a
  signature. The runs exercise the machine, the builders and the rule.
  They say nothing about any signature scheme, and nothing about who could
  take a step.

  Four runs, each through ECC leaves and through hybrid leaves:

  1. **A cooperative life.** `fund`, an `update` that adds an HTLC, an
     `update` that adds a PTLC, an `update` that fulfils both, and `close`.
  2. **A unilateral close by the opener**, with every output resolved: the
     fee-paying child, the remote node's timeout of a received HTLC, the
     owner's PTLC-success transaction, the remote node's PTLC-claim
     transaction and success spend of an offered HTLC, the sweeps of
     `to_remote` and `to_local`, and the sweeps of the second-level and
     PTLC-claim outputs.
  3. **A unilateral close by the acceptor**, in which the same four entries
     are seen from the other side: the owner's HTLC-timeout and
     HTLC-success transactions, a PTLC-claim and a PTLC timeout.
  4. **A revoked commitment, published and punished.** After one more
     `update`, the opener's revoked commitment is published. Every output
     with a revocation leaf is taken through it, one of them after the
     owner's second-level transaction.

  In every run the commitments are not written by hand: each is
  `ofLedger` of a ledger whose table the ledger model's own `Table.apply`
  produced, with the terms and parameters below.

  For each run the checks are that it is a run of the machine and ends in
  the state named, and, as evidence that the theorems of `PqChain.Flow`
  have instances:

  * every input of every transaction is accepted by the consensus rule and
    the base-layer rule with every flag set (`Run.accepted`);
  * every output a transaction spends is an output of an earlier
    transaction of the run, at the outpoint it names (`Run.lineage`);
  * the inputs of all the transactions are pairwise distinct outpoints
    (`Run.no_double_spend`);
  * what the wallets put in is what was paid out and what was left as fee
    (`Run.whole`).

  The toy rule satisfies `Active` with every flag set
  (`PqChain.Tx.Tests.active`), and `Solvent` is proved at every table of
  the runs. No check instantiates a tree's binding hypothesis, which no
  hash function meets.

  The checks at the end are steps the machine refuses.
-/

namespace PqChain.Flow.Tests

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChain.Tx.Tests PqChannels

/-! ## The channel's terms -/

/-- The per-commitment secret of a party's commitment at a height. -/
def secretOf (owner : Ledger.Party) (height : Nat) : List UInt8 :=
  List.replicate 32 (UInt8.ofNat (2 * height + if owner = .local then 0 else 1))

/-- The keys of a party's commitment at a height: the toy keys, with the
`per_commitment_hash` of that commitment's secret. -/
def keysOf (s : Setup) (owner : Ledger.Party) (height : Nat) : CommitKeys :=
  { ckeys s.dh s.dx with perCommitmentHash := digest (secretOf owner height) }

/-- The amount of each entry, in satoshis. The opener's third entry is
below the dust limit. -/
def amounts : Ledger.HtlcKey → Nat
  | ⟨.local, 0⟩ => 5000000
  | ⟨.local, 1⟩ => 4000000
  | ⟨.local, 2⟩ => 300000
  | ⟨.remote, 0⟩ => 3000000
  | ⟨.remote, 1⟩ => 2000000
  | _ => 0

/-- The `cltv_expiry` of each entry. -/
def expiries : Ledger.HtlcKey → LockValue
  | ⟨.local, 0⟩ => ⟨500000, by decide⟩
  | ⟨.local, 1⟩ => ⟨500020, by decide⟩
  | ⟨.local, 2⟩ => ⟨500040, by decide⟩
  | ⟨.remote, 0⟩ => ⟨500030, by decide⟩
  | ⟨.remote, 1⟩ => ⟨500010, by decide⟩
  | _ => ⟨500050, by decide⟩

/-- What the ledger does not hold: the opener starts with 60,000 satoshis
and the acceptor with 40,000, in millisatoshis, and every hash lock is of
the one toy preimage. Every amount is a whole number of satoshis, so
nothing is rounded. -/
def terms : Terms := ⟨⟨amounts, 60000000, 40000000⟩, fun _ => digest preimage, expiries⟩

/-- The channel's parameters, given its funding outpoint. -/
def params (s : Setup) (funding : OutPoint) : Params :=
  ⟨funding, fkeys s.d1 s.d2, 100000, fun _ => 546, obscuringFactor [1] [2]⟩

/-! ## The ledger's tables, by the ledger model's `Table.apply` -/

/-- No entry. -/
def t0 : Ledger.Table := .empty

/-- The opener adds an HTLC. -/
def t1 : Ledger.Table := t0.apply .local [⟨.add, 0, .hash⟩]

/-- The acceptor adds a PTLC. -/
def t2 : Ledger.Table := t1.apply .remote [⟨.add, 0, .point⟩]

/-- Each node fulfils the other's entry. -/
def tDone : Ledger.Table :=
  (t2.apply .remote [⟨.fulfill, 0, .hash⟩]).apply .local [⟨.fulfill, 0, .point⟩]

/-- The opener adds a PTLC and an HTLC below the dust limit. -/
def t3 : Ledger.Table := t2.apply .local [⟨.add, 1, .point⟩, ⟨.add, 2, .hash⟩]

/-- The acceptor adds an HTLC. -/
def t4 : Ledger.Table := t3.apply .remote [⟨.add, 1, .hash⟩]

/-- The acceptor fulfils the opener's first HTLC. -/
def t5 : Ledger.Table := t4.apply .remote [⟨.fulfill, 0, .hash⟩]

/-- A node's ledger at rest, with both commitments at a height and a
table. The node is the opener, so `local` is the opener. -/
def ledgerAt (height : Nat) (t : Ledger.Table) : Ledger.Ledger :=
  ⟨true, ⟨height, t⟩, ⟨height, t⟩, .holdIdle⟩

/-- A party's commitment at a height and a table, from the ledger. -/
def commitOf (s : Setup) (funding : OutPoint) (owner : Ledger.Party) (height : Nat)
    (t : Ledger.Table) : Commitment :=
  ofLedger (params s funding) terms (keysOf s owner height) owner (ledgerAt height t)

/-! ## The hypothesis of conservation holds at every table of the runs -/

example (s : Setup) (o : OutPoint) : Solvent (params s o) terms ⟨0, t0⟩ := ⟨by decide, by decide, rfl⟩
example (s : Setup) (o : OutPoint) : Solvent (params s o) terms ⟨1, t1⟩ := ⟨by decide, by decide, rfl⟩
example (s : Setup) (o : OutPoint) : Solvent (params s o) terms ⟨2, t2⟩ := ⟨by decide, by decide, rfl⟩
example (s : Setup) (o : OutPoint) : Solvent (params s o) terms ⟨3, tDone⟩ :=
  ⟨by decide, by decide, rfl⟩
example (s : Setup) (o : OutPoint) : Solvent (params s o) terms ⟨3, t3⟩ := ⟨by decide, by decide, rfl⟩
example (s : Setup) (o : OutPoint) : Solvent (params s o) terms ⟨4, t4⟩ := ⟨by decide, by decide, rfl⟩
example (s : Setup) (o : OutPoint) : Solvent (params s o) terms ⟨5, t5⟩ := ⟨by decide, by decide, rfl⟩

/-! ## The steps -/

/-- `fund`: two wallet coins of 60,000 satoshis, a funding output of
100,000 and 1,000 of change. -/
def opening (s : Setup) (o : OutPoint) : Action :=
  .fund 2 0 [s.coin 1, s.coin 2] (fkeys s.d1 s.d2) 100000 (obscuringFactor [1] [2]) [payOut]
    (commitOf s o .local 0 t0) (commitOf s o .remote 0 t0)

/-- `update` from a height to the next, with the table of the next. Each
node hands over the secret of its commitment at the old height. -/
def turn (s : Setup) (o : OutPoint) (height : Nat) (t : Ledger.Table) : Action :=
  .update (commitOf s o .local (height + 1) t) (commitOf s o .remote (height + 1) t)
    (secretOf .local height) (secretOf .remote height)

/-- A wallet output of an amount. -/
def pay (s : Setup) (value : UInt64) : TxOut := txOut rule (wallet s.dx).output value

/-- The steps that fund the channel and bring it to height 4, with five
entries pending. -/
def toFour (s : Setup) (o : OutPoint) : List Action :=
  [opening s o, turn s o 0 t1, turn s o 1 t2, turn s o 2 t3, turn s o 3 t4]

/-- The remote node's signatures on a second-level transaction are
`SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`. -/
def htlcMat (s : Setup) : Mat := mat s.remoteHtlcKeys [preimage]

/-- **Run 1: a cooperative life.** The closing transaction pays the
acceptor its ledger balance of 42,000 and the opener, the closer, its
balance of 58,000 less 1,000 satoshis of fee. -/
def cooperative (s : Setup) (o : OutPoint) : List Action :=
  [opening s o, turn s o 0 t1, turn s o 1 t2, turn s o 2 tDone,
    .close 2 0 0xfffffffd s.pairLeaf (mat [] []) [pay s 57000, pay s 42000]]

/-- **Run 2: the opener closes unilaterally.** The outputs of its
commitment, in order of amount, are the anchor, a received HTLC of 2,000,
a received PTLC of 3,000, an offered PTLC of 4,000, an offered HTLC of
5,000, `to_remote` and `to_local`. Each step takes the first output
left. -/
def openerCloses (s : Setup) (o : OutPoint) : List Action :=
  toFour s o ++
  [.forceClose .opener s.pairLeaf (mat [] []),
    .bump 0 0 (s.coin 3) payOut,
    .remoteTimeout 0 2 500010 0 s.hybrid (mat [] []) payOut,
    .secondLevel 0 s.hybrid (htlcMat s),
    .ptlcClaim 0 s.hybrid (mat [(ckeys s.dh s.dx).localHtlc.1] []),
    .remoteSuccess 0 2 0 0 s.hybrid (mat [] [preimage]) payOut,
    .sweepRemote 0 2 0 0xfffffffd s.hybrid (mat [] []) payOut,
    .sweepLocal 0 2 0 s.hybrid (mat [] []) payOut,
    .sweepLocal 0 2 0 s.hybrid (mat [] []) payOut,
    .sweepRemote 0 2 0 0xfffffffd s.hybrid (mat [] []) payOut]

/-- **Run 3: the acceptor closes unilaterally.** The outputs of its
commitment are the anchor, an offered HTLC of 2,000, an offered PTLC of
3,000, a received PTLC of 4,000, a received HTLC of 5,000, `to_local` and
`to_remote`. -/
def acceptorCloses (s : Setup) (o : OutPoint) : List Action :=
  toFour s o ++
  [.forceClose .acceptor s.pairLeaf (mat [] []),
    .bump 0 0 (s.coin 3) payOut,
    .secondLevel 0 s.hybrid (htlcMat s),
    .ptlcClaim 0 s.hybrid (mat [(ckeys s.dh s.dx).localHtlc.1] []),
    .remoteTimeout 0 2 500020 0 s.hybrid (mat [] []) payOut,
    .secondLevel 0 s.hybrid (htlcMat s),
    .sweepLocal 0 2 0 s.hybrid (mat [] []) payOut,
    .sweepRemote 0 2 0 0xfffffffd s.hybrid (mat [] []) payOut,
    .sweepLocal 0 2 0 s.hybrid (mat [] []) payOut,
    .sweepRemote 0 2 0 0xfffffffd s.hybrid (mat [] []) payOut,
    .sweepLocal 0 2 0 s.hybrid (mat [] []) payOut]

/-- A revocation spend of the first output left, with a secret. -/
def punishFirst (s : Setup) (secret : List UInt8) : Action :=
  .punish 0 2 0 0xfffffffd s.hybrid (mat [] [secret]) payOut

/-- **Run 4: a revoked commitment is published and punished.** After the
turn to height 5 the opener's commitment at height 4 is revoked, and it is
the first of the revoked commitments. Its outputs are those of run 2. The
owner gets its PTLC-success transaction in, and its output is taken
through the revocation leaf like the rest. -/
def revokedPublished (s : Setup) (o : OutPoint) : List Action :=
  toFour s o ++
  [turn s o 4 t5,
    .publishRevoked 0 s.pairLeaf (mat [] []),
    .bump 0 0 (s.coin 3) payOut,
    punishFirst s (secretOf .local 4),
    .secondLevel 0 s.hybrid (htlcMat s),
    punishFirst s (secretOf .local 4),
    punishFirst s (secretOf .local 4),
    .sweepRemote 0 2 0 0xfffffffd s.hybrid (mat [] []) payOut,
    punishFirst s (secretOf .local 4),
    punishFirst s (secretOf .local 4)]

/-! ## The checks -/

/-- Runs actions from the first state. The actions take the funding outpoint,
which is known before the funding transaction is signed. -/
def run (s : Setup) (actions : OutPoint → List Action) : Option (List Move × State) := do
  let t ← s.funding
  runFrom rule .start (actions ⟨t.txid, 0⟩)

/-- Whether every input of a move's transaction is accepted by the
consensus rule and the base-layer rule, with every flag set. -/
def accepted (m : Move) : Bool :=
  match m.tx with
  | some t => (List.range (m.prevouts rule).length).all fun i => accepts rule (m.prevouts rule) i t
  | none => true

/-- Whether every channel output a move spends is an output of an earlier
transaction, at the outpoint the move names. -/
def lineage : List Move → List Tx → Bool
  | [], _ => true
  | m :: ms, earlier =>
    (m.spends.all fun slot => earlier.any fun t =>
      t.txid == slot.outpoint.txid &&
        t.body.outputs.val[slot.outpoint.vout.toNat]? == some (slot.kind.txOut rule)) &&
    lineage ms (m.tx.toList ++ earlier)

/-- Whether what the wallets put in is what was paid out and what was left
as fee. -/
def balanced (ms : List Move) : Bool :=
  (ms.map (·.walletIn)).sum == (ms.map (·.paid)).sum + (ms.map (·.fee)).sum

/-- Whether a state is the end of a channel: closed, or published with no
output left. -/
def ended (s : State) : Bool :=
  match s.phase with
  | .closed => true
  | .published [] => true
  | _ => false

/-- Whether the inputs of all the transactions, taken together, are
pairwise distinct outpoints. -/
def distinct (ms : List Move) : Bool := decide (ms.flatMap Move.inputs).Nodup

/-- **A whole life.** The actions are a run from the first state to the
end of the channel, of the given number of transactions, every input is
accepted, every spent output comes from an earlier transaction of the run,
no outpoint is spent twice, and the amounts balance. -/
def wholeLife (s : Setup) (actions : OutPoint → List Action) (transactions : Nat) : Bool :=
  match run s actions with
  | some (ms, final) =>
    ended final && (ms.filterMap (·.tx)).length == transactions && ms.all accepted &&
      lineage ms [] && distinct ms && balanced ms
  | none => false

-- Run 1: the funding and the closing transaction.
#guard wholeLife eccSetup (cooperative eccSetup) 2
#guard wholeLife statefulSetup (cooperative statefulSetup) 2

-- Run 2: the funding transaction, the commitment and nine that resolve it.
#guard wholeLife eccSetup (openerCloses eccSetup) 11
#guard wholeLife statefulSetup (openerCloses statefulSetup) 11

-- Run 3: the funding transaction, the commitment and ten that resolve it.
#guard wholeLife eccSetup (acceptorCloses eccSetup) 12
#guard wholeLife statefulSetup (acceptorCloses statefulSetup) 12

-- Run 4: the funding transaction, the revoked commitment and eight that
-- resolve it.
#guard wholeLife eccSetup (revokedPublished eccSetup) 10
#guard wholeLife statefulSetup (revokedPublished statefulSetup) 10

/-! ## The amounts of the runs -/

/-- The wallet's inputs, the payments and the fees of a run, added up. -/
def sums (s : Setup) (actions : OutPoint → List Action) : Option (Nat × Nat × Nat) :=
  (run s actions).map fun r =>
    ((r.1.map (·.walletIn)).sum, (r.1.map (·.paid)).sum, (r.1.map (·.fee)).sum)

-- Run 1: 120,000 in from two coins. Paid out: 1,000 of change and 99,000
-- at the close. Fees: 19,000 on the funding transaction and 1,000 on the
-- closing transaction.
#guard sums eccSetup (cooperative eccSetup) == some (120000, 100000, 20000)

-- Run 2: 180,000 in from three coins. Paid out: 1,000 of change and seven
-- outputs of 1,000, of the child, the timeout, the success spend and the
-- four sweeps. The rest is fee, 60 satoshis of it on the commitment
-- transaction.
#guard sums eccSetup (openerCloses eccSetup) == some (180000, 8000, 172000)

/-! ## The commitment from the ledger -/

/-- The opener's commitment at height 4, for a funding outpoint that the
amounts do not depend on. -/
def four (owner : Ledger.Party) : Commitment := commitOf eccSetup ⟨1, 0⟩ owner 4 t4

-- The opener's balance is 60,000 less its three entries, and the
-- acceptor's is 40,000 less its two.
#guard ((four .local).toLocal, (four .local).toRemote) == (50700, 35000)
#guard ((four .remote).toLocal, (four .remote).toRemote) == (35000, 50700)

-- The entries are the table's five live entries, the opener's first, and
-- an entry one node offered is one the other received.
#guard (four .local).entries.map (fun e => (e.offered, e.amount)) ==
  [(true, 5000), (true, 4000), (true, 300), (false, 3000), (false, 2000)]
#guard (four .remote).entries.map (·.offered) == [false, false, false, true, true]

-- The lock kinds are the ledger's: the opener's second entry and the
-- acceptor's first are PTLCs.
#guard (four .local).entries.map (fun e => e.lock matches .point) ==
  [false, true, false, true, false]

-- The outputs of the commitment transaction (`outputs_iff`): the anchor
-- with the 300 trimmed satoshis capped at 240, the four entries above the
-- dust limit, and the two balances.
#guard ((four .local).outputs rule).map (·.value) == [240, 2000, 3000, 4000, 5000, 35000, 50700]

-- The outputs and the fee add up to the funding amount
-- (`outputs_conserved`). The fee is the 60 trimmed satoshis beyond the
-- anchor's cap.
#guard (four .local).fee == 60
#guard outSum ((four .local).outputs rule) + (four .local).fee == 100000

-- After the fulfilment the HTLC's 5,000 are the acceptor's.
#guard ((commitOf eccSetup ⟨1, 0⟩ .local 5 t5).toLocal,
  (commitOf eccSetup ⟨1, 0⟩ .local 5 t5).toRemote) == (50700, 40000)

/-- The transaction of the step at an index of a run. -/
def txAt (s : Setup) (actions : OutPoint → List Action) (n : Nat) : Option Tx := do
  let r ← run s actions
  let m ← r.1[n]?
  m.tx

-- The commitment number read back from the published commitment
-- transaction is the ledger's height, 4 (`commitmentNumber_tx`).
#guard ((txAt eccSetup (openerCloses eccSetup) 5).bind obscuredOf).map
  (· ^^^ obscuringFactor [1] [2]) == some 4
#guard obscuringFactor [1] [2] < 2 ^ 48

/-! ## The revocation hand-off -/

/-- The state after the steps at the front of a run. -/
def stateAfter (s : Setup) (actions : OutPoint → List Action) (n : Nat) : Option State :=
  (run s fun o => (actions o).take n).map (·.2)

-- After the turn to height 5 the channel holds ten revoked commitments
-- with their secrets, the newest first (`update_hands_over`).
#guard
  match stateAfter eccSetup (revokedPublished eccSetup) 6 with
  | some ⟨.funded ch, _⟩ =>
    ch.revoked.map (·.secret) ==
      [secretOf .local 4, secretOf .remote 4, secretOf .local 3, secretOf .remote 3,
        secretOf .local 2, secretOf .remote 2, secretOf .local 1, secretOf .remote 1,
        secretOf .local 0, secretOf .remote 0]
  | _ => false

-- Every output of the published revoked commitment that has revocation
-- leaves has the `per_commitment_hash` of the secret the channel holds
-- for it (`publishRevoked_secret`).
#guard
  match stateAfter eccSetup (revokedPublished eccSetup) 7 with
  | some ⟨.published unspent, _⟩ =>
    unspent.length == 7 &&
      (unspent.filterMap (·.kind.commitKeys)).map (·.perCommitmentHash.1) ==
        List.replicate 5 (Sha256.sha256 (secretOf .local 4))
  | _ => false

/-! ## Steps the machine refuses -/

/-- Whether the actions are not a run. -/
def refused (s : Setup) (actions : OutPoint → List Action) : Bool := (run s actions).isNone

-- A turn with a secret that is not the revoked commitment's (MV3).
#guard refused eccSetup fun o =>
  [opening eccSetup o,
    .update (commitOf eccSetup o .local 1 t1) (commitOf eccSetup o .remote 1 t1)
      (secretOf .local 7) (secretOf .remote 0)]

-- A turn to a commitment whose amounts are not the channel's (C7).
#guard refused eccSetup fun o =>
  [opening eccSetup o,
    .update { commitOf eccSetup o .local 1 t1 with toLocal := 60000 }
      (commitOf eccSetup o .remote 1 t1) (secretOf .local 0) (secretOf .remote 0)]

-- A turn whose commitments give 30,000 satoshis to no one: the two sides
-- agree, and they fall short of the funding amount by more than rounding.
#guard refused eccSetup fun o =>
  [opening eccSetup o,
    .update { commitOf eccSetup o .local 1 t1 with toLocal := 25000 }
      { commitOf eccSetup o .remote 1 t1 with toRemote := 25000 }
      (secretOf .local 0) (secretOf .remote 0)]

-- A cooperative close with an HTLC pending.
#guard refused eccSetup fun o =>
  [opening eccSetup o, turn eccSetup o 0 t1,
    .close 2 0 0xfffffffd 0 (mat [] []) [pay eccSetup 54500, pay eccSetup 39500]]

-- A closing transaction that pays more than the funding amount.
#guard refused eccSetup fun o =>
  [opening eccSetup o,
    .close 2 0 0xfffffffd 0 (mat [] []) [pay eccSetup 60000, pay eccSetup 40001]]

-- A commitment that was never revoked is not among the revoked ones.
#guard refused eccSetup fun o => [opening eccSetup o, .publishRevoked 0 0 (mat [] [])]

-- A delayed sweep of an output that is not `to_local`: the first output
-- left is the anchor.
#guard refused eccSetup fun o =>
  toFour eccSetup o ++
    [.forceClose .opener 0 (mat [] []), .sweepLocal 0 2 0 false (mat [] []) payOut]

-- The remote node's timeout of the received HTLC with a lock time before
-- its expiry of 500,010 (HT2).
#guard refused eccSetup fun o =>
  toFour eccSetup o ++
    [.forceClose .opener 0 (mat [] []), .bump 0 0 (eccSetup.coin 3) payOut,
      .remoteTimeout 0 2 500009 0 false (mat [] []) payOut]

-- The remote node's success spend of the offered HTLC without the
-- preimage (HT1). The offered HTLC is the fourth output left.
#guard !refused eccSetup fun o =>
  toFour eccSetup o ++
    [.forceClose .opener 0 (mat [] []), .bump 0 0 (eccSetup.coin 3) payOut,
      .remoteSuccess 3 2 0 0 false (mat [] [preimage]) payOut]
#guard refused eccSetup fun o =>
  toFour eccSetup o ++
    [.forceClose .opener 0 (mat [] []), .bump 0 0 (eccSetup.coin 3) payOut,
      .remoteSuccess 3 2 0 0 false (mat [] [wrongPreimage]) payOut]

-- A revocation spend through the hybrid leaf with a secret that is not
-- the published commitment's (FC6). Through the ECC leaf the toy schemes
-- would let it pass, because anyone can sign under `revocation_pubkey`.
#guard refused statefulSetup fun o =>
  toFour statefulSetup o ++
    [turn statefulSetup o 4 t5, .publishRevoked 0 1 (mat [] []),
      .bump 0 0 (statefulSetup.coin 3) payOut, punishFirst statefulSetup (secretOf .local 3)]

-- The current commitment, published, has no secret in the channel's
-- state (`forceClose_unrevoked`): a revocation spend through the hybrid
-- leaf with every secret the channel holds is refused.
#guard refused statefulSetup fun o =>
  toFour statefulSetup o ++
    [.forceClose .opener 1 (mat [] []), .bump 0 0 (statefulSetup.coin 3) payOut,
      .punish 0 2 0 0xfffffffd true
        (mat [] ((List.range 4).flatMap fun h => [secretOf .local h, secretOf .remote h]))
        payOut]

/-! ## No outpoint twice -/

/-- Runs actions from the first state, and then more actions chosen from
the state reached. -/
def runThen (s : Setup) (actions : OutPoint → List Action) (more : State → Option (List Action)) :
    Option (List Move × State) := do
  let r ← run s actions
  runFrom rule r.2 (← more r.2)

/-- The opener's commitment at height 4, published. -/
def published (s : Setup) (o : OutPoint) : List Action :=
  toFour s o ++ [.forceClose .opener s.pairLeaf (mat [] [])]

/-- A wallet coin that names the outpoint of the unspent `to_remote`
output and has its tree and amount. -/
def aliasCoin (st : State) : Option Tx.Coin :=
  st.slots.findSome? fun slot =>
    match slot with
    | ⟨outpoint, .toRemote keys value⟩ =>
      some ⟨outpoint, value, keys.output, 0, 0xfffffffd, mat [] []⟩
    | _ => none

-- A fee-paying child whose wallet coin is the channel's `to_remote`
-- output. Without the check the child was a step, and so was the sweep of
-- the same output after it.
#guard (runThen eccSetup (published eccSetup) fun st =>
  (aliasCoin st).map fun c => [.bump 0 0 c payOut]).isNone
#guard (runThen eccSetup (published eccSetup) fun _ =>
  some [.bump 0 0 (eccSetup.coin 3) payOut]).isSome

-- A fee-paying child whose wallet coin names the anchor's own outpoint:
-- one transaction with one outpoint as two inputs.
#guard (runThen eccSetup (published eccSetup) fun st =>
  match st.slots with
  | ⟨outpoint, .anchor _⟩ :: _ =>
    some [.bump 0 0 { eccSetup.coin 3 with prevout := outpoint } payOut]
  | _ => none).isNone

-- A fee-paying child that spends a wallet coin the funding transaction
-- spent.
#guard (runThen eccSetup (published eccSetup) fun _ =>
  some [.bump 0 0 (eccSetup.coin 1) payOut]).isNone

-- A funding transaction that spends one wallet coin twice. The funding
-- outpoint is that of the transaction with those inputs.
#guard ((fundingTx rule 2 0 [eccSetup.coin 1, eccSetup.coin 1] (fkeys 20 20) 100000 [payOut]).bind
  fun t =>
    let o : OutPoint := ⟨t.txid, 0⟩
    runFrom rule .start
      [.fund 2 0 [eccSetup.coin 1, eccSetup.coin 1] (fkeys 20 20) 100000 (obscuringFactor [1] [2])
        [payOut] (commitOf eccSetup o .local 0 t0) (commitOf eccSetup o .remote 0 t0)]).isNone

/-! ## Turns the machine refuses -/

-- A turn that installs again the commitments it revokes. Without the
-- check the opener's current commitment could then be published and
-- punished through the hybrid leaf with a secret the channel held.
#guard refused statefulSetup fun o =>
  [opening statefulSetup o,
    .update (commitOf statefulSetup o .local 0 t0) (commitOf statefulSetup o .remote 0 t0)
      (secretOf .local 0) (secretOf .remote 0)]

-- A turn that goes back to an earlier commitment number.
#guard refused eccSetup fun o =>
  [opening eccSetup o, turn eccSetup o 0 t1,
    .update (commitOf eccSetup o .local 0 t0) (commitOf eccSetup o .remote 0 t0)
      (secretOf .local 1) (secretOf .remote 1)]

-- A turn that skips a commitment number.
#guard refused eccSetup fun o =>
  [opening eccSetup o,
    .update (commitOf eccSetup o .local 2 t1) (commitOf eccSetup o .remote 2 t1)
      (secretOf .local 0) (secretOf .remote 0)]

-- A turn to a new number that uses again a `per_commitment_hash` the
-- channel has revoked.
#guard refused eccSetup fun o =>
  [opening eccSetup o, turn eccSetup o 0 t1,
    .update
      { commitOf eccSetup o .local 2 t2 with keys := keysOf eccSetup .local 0 }
      (commitOf eccSetup o .remote 2 t2) (secretOf .local 1) (secretOf .remote 1)]
#guard !refused eccSetup fun o =>
  [opening eccSetup o, turn eccSetup o 0 t1,
    .update
      { commitOf eccSetup o .local 2 t2 with keys := keysOf eccSetup .local 9 }
      (commitOf eccSetup o .remote 2 t2) (secretOf .local 1) (secretOf .remote 1)]

-- A turn after which the two nodes' commitments disagree: the opener's
-- has the new HTLC and the acceptor's does not.
#guard refused eccSetup fun o =>
  [opening eccSetup o,
    .update (commitOf eccSetup o .local 1 t1) (commitOf eccSetup o .remote 1 t0)
      (secretOf .local 0) (secretOf .remote 0)]

-- A closing transaction that pays the whole funding amount to one
-- output: the opener's balance is 60,000 and the acceptor's 40,000, above
-- its dust limit, so the acceptor must be paid (`ClosePays`).
#guard refused eccSetup fun o =>
  [opening eccSetup o, .close 2 0 0xfffffffd 0 (mat [] []) [pay eccSetup 100000]]

-- A closing transaction that pays the closee less than its balance.
#guard refused eccSetup fun o =>
  [opening eccSetup o, .close 2 0 0xfffffffd 0 (mat [] []) [pay eccSetup 59000, pay eccSetup 39000]]

-- The same amounts with the closer paying the fee, either node closing.
#guard !refused eccSetup fun o =>
  [opening eccSetup o, .close 2 0 0xfffffffd 0 (mat [] []) [pay eccSetup 59000, pay eccSetup 40000]]
#guard !refused eccSetup fun o =>
  [opening eccSetup o, .close 2 0 0xfffffffd 0 (mat [] []) [pay eccSetup 60000, pay eccSetup 39000]]

-- The closer may leave its own output out.
#guard !refused eccSetup fun o =>
  [opening eccSetup o, .close 2 0 0xfffffffd 0 (mat [] []) [pay eccSetup 40000]]

/-! ## Millisatoshis, rounded down -/

/-- Amounts that are not whole satoshis: the opener starts with 60,000.5
satoshis and the acceptor with 39,999.5, the opener's first HTLC is
5,000.7 satoshis and the acceptor's first PTLC 2,999.9. -/
def msatTerms : Terms :=
  ⟨⟨fun k => match k with
      | ⟨.local, 0⟩ => 5000700
      | ⟨.remote, 0⟩ => 2999900
      | _ => 0, 60000500, 39999500⟩, fun _ => digest preimage, expiries⟩

/-- The opener's commitment over table `t2`, with those amounts. -/
def msatCommit : Commitment :=
  commitmentOf (params eccSetup ⟨1, 0⟩) msatTerms (keysOf eccSetup .local 2) .local ⟨2, t2⟩

example : Solvent (params eccSetup ⟨1, 0⟩) msatTerms ⟨2, t2⟩ := ⟨by decide, by decide, rfl⟩

-- The balances are 54,999.8 and 36,999.6 satoshis, and the entries
-- 5,000.7 and 2,999.9: each amount is rounded down.
#guard (msatCommit.toLocal, msatCommit.toRemote) == (54999, 36999)
#guard msatCommit.entries.map (·.amount) == [5000, 2999]

-- The rounding leaves out 800 + 600 + 700 + 900 = 3,000 millisatoshis, so
-- the balances and entries are 3 satoshis short of the funding amount
-- (`total_commitmentOf`, `shortfall_commitmentOf`), and that goes to the
-- miner with the fee (`outputs_conserved`).
#guard residue msatTerms .local ⟨2, t2⟩ == 3000
#guard msatCommit.total == 99997
#guard outSum (msatCommit.outputs rule) + msatCommit.fee + (100000 - msatCommit.total) == 100000

end PqChain.Flow.Tests
