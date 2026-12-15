import PqChain.Know.View
import PqChain.Flow.Run

/-!
  # A step exists, given ready material

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain.Flow.Sound` proves that the transaction of every step is
  accepted, and says in its own words that it does not say a step can be
  taken. This module says when one can: for every step that spends an
  output of a published commitment, the step returns a move as soon as its
  output is the kind the step is for, the step's output does not exceed
  the spent one, and the leaf it spends through is ready on the spend its
  builder signs. With `fire_one`, the move is a step of the machine as
  soon as the outpoint was not spent before, and the base-layer rule
  accepts its witness.

  | Name | Step | Output | Leaf |
  |---|---|---|---|
  | `sweepLocal_exists` | `sweepLocal` | `to_local`, second-level | delay, 0 or 2 |
  | `sweepRemote_exists` | `sweepRemote` | `to_remote`, PTLC claim | payment, 0 or 1 |
  | `secondLevel_exists` | `secondLevel` | HTLC or PTLC | two-key or owner success, `secondLevelLeaf` |
  | `remoteSuccess_exists` | `remoteSuccess` | offered HTLC | success, 2 or 5 |
  | `remoteTimeout_exists` | `remoteTimeout` | received HTLC or PTLC | timeout, 1 or 4 |
  | `ptlcClaim_exists` | `ptlcClaim` | offered PTLC | claim, 2 or 5 |
  | `punishLocal_exists` | `punish` | `to_local`, second-level | revocation, 1 or 3 |
  | `punishEntry_exists` | `punish` | HTLC or PTLC | revocation, 0 or 3 |
  | `bump_exists` | `bump` | anchor | none; the wallet coin's leaf |

  The hypothesis each takes about the leaf is `ReadyOn`: on every spend
  the builder signs (`OneSpend`), the leaf's satisfier returns items that
  fit. Which material makes it so is `PqChain.Know.Who`.
-/

namespace PqChain.Know

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
  PqChain.Script PqChain.Tx PqChain.Flow

variable {rule : Rule}

/-- **A leaf is ready on every spend a one-input builder signs.** -/
def ReadyOn (rule : Rule) (version lockTime : UInt32) (p : InputPlan) (outputs : List TxOut)
    (l : Leaf) (material : Mat) : Prop :=
  ∀ ctx, OneSpend version lockTime p outputs ctx →
    Ready l (Output.leafEnv rule ctx l) (material ctx l)

/-! ## The spend a builder signs -/

/-- On a spend a one-input builder signs, the input is the plan's. -/
theorem OneSpend.input {version lockTime : UInt32} {p : InputPlan} {outputs : List TxOut}
    {ctx : SpendContext} (h : OneSpend version lockTime p outputs ctx) :
    ctx.input = some p.txIn := by
  obtain ⟨-, hi, -, -, hin, -⟩ := h
  simp [SpendContext.input, hi, hin]

/-- **On a spend a one-input builder signs, every leaf's signature hash is
defined**: hash type 0 is valid, there is one spent output for the one
input, and hash type 0 is not `SIGHASH_SINGLE`. -/
theorem OneSpend.sighash {version lockTime : UInt32} {p : InputPlan} {outputs : List TxOut}
    {ctx : SpendContext} (h : OneSpend version lockTime p outputs ctx) (l : Leaf) :
    ∃ m, Output.leafSighash rule ctx l = some m := by
  obtain ⟨hs, hi, -, -, hin, -⟩ := h
  have hd : Sighash.Taproot.MessageDefined ctx.tx.body ctx.spentOutputs ctx.index 0 :=
    ⟨by decide, by simp [hs, hin], fun h => absurd h (by decide)⟩
  have key : ∀ ext, ∃ m, Sighash.taproot ctx.spentOutputs ctx.tx ctx.index 0 none ext = some m := by
    intro ext
    have := Sighash.Taproot.taproot_eq_some none ext hd (input := (p.txIn.prevout, p.txIn.sequence))
      (spentOutput := p.spent) (by simp [Sighash.inputCommitments, hi, hin]) (by simp [hs, hi])
    cases hx : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index 0 none ext with
    | none => rw [hx] at this; cases this
    | some m => exact ⟨m, rfl⟩
  exact key _

/-- **The relative lock of an input whose sequence is the lock is met** in
a transaction of version 2 or more. -/
theorem sequenceMet_self {ctx : SpendContext} {input : TxIn} {n : Nat}
    (hin : ctx.input = some input) (hv : 2 ≤ ctx.tx.body.version)
    (hseq : input.sequence.toNat = n) (hn : n < 2 ^ 31) : Props.SequenceMet ctx n := by
  refine ⟨input, hin, hv, ?_, ?_, ?_⟩
  · rw [hseq]; exact Nat.testBit_lt_two_pow hn
  · rw [hseq]
    by_cases hc : n &&& SpendContext.sequenceLockTimeMask < SpendContext.sequenceLockTimeTypeFlag
    · exact .inl ⟨hc, hc⟩
    · exact .inr ⟨Nat.le_of_not_lt hc, Nat.le_of_not_lt hc⟩
  · rw [hseq]

/-- **The absolute lock is met** by a transaction whose lock time is of the
lock's type and not before it, at an input that is not final. -/
theorem lockTimeMet_of {ctx : SpendContext} {input : TxIn} {n : Nat}
    (hin : ctx.input = some input) (hfin : input.sequence ≠ 0xffffffff)
    (htype : (ctx.tx.body.lockTime.toNat < 500000000 ∧ n < 500000000) ∨
      (500000000 ≤ ctx.tx.body.lockTime.toNat ∧ 500000000 ≤ n))
    (hle : n ≤ ctx.tx.body.lockTime.toNat) : Props.LockTimeMet ctx n :=
  ⟨input, hin, hfin, htype, hle⟩

/-! ## One input -/

/-- **`spendTx` with one coin returns a transaction** when the coin's leaf
is not a disabled ECC leaf, its script fits, the tree is within the proof
depth and the leaf is ready on every spend the builder signs. -/
theorem spendTx_one {version lockTime : UInt32} {c : Tx.Coin} {out : TxOut} {l : Leaf}
    {proof : List UInt8} (hdepth : c.tree.tree.depth ≤ 128)
    (hget : (c.tree.proofs rule)[c.leaf]? = some (l, proof))
    (hen : ¬ (l.kind = .ecc ∧ rule.eccDisabled = true)) (hscript : Short l.script)
    (hr : ReadyOn rule version lockTime (c.plan rule) [out] l c.material) :
    ∃ t, spendTx rule version lockTime [c] [out] = some t :=
  assemble_spendPlan (by simp) hdepth hget hen hscript hr

/-- An ECC leaf is enabled when ECC leaves are, and a PQC leaf always. -/
theorem enabled_of {l : Leaf} {hybrid : Bool} (hkind : l.kind = if hybrid then .pqc else .ecc)
    (hen : hybrid = false → rule.eccDisabled = false) :
    ¬ (l.kind = .ecc ∧ rule.eccDisabled = true) := by
  cases hybrid
  · simp [hen rfl]
  · simp [hkind]

/-! ## Where each leaf is -/

section Leaves

variable (k : CommitKeys) (rule : Rule)

/-- The delay leaves of `to_local` are at 0 and 2. -/
theorem toLocal_delay_at (hybrid : Bool) : ∃ proof,
    (k.toLocalOutput.proofs rule)[if hybrid then 2 else 0]? =
      some (if hybrid then k.toLocal.delayHybrid else k.toLocal.delayEcc, proof) := by
  cases hybrid <;> simp [CommitKeys.toLocalOutput_eq_core, Output.proofs, TapTree.paths]

/-- The revocation leaves of `to_local` are at 1 and 3. -/
theorem toLocal_revoke_at (hybrid : Bool) : ∃ proof,
    (k.toLocalOutput.proofs rule)[if hybrid then 3 else 1]? =
      some (if hybrid then k.revokeHybrid else k.revokeEcc, proof) := by
  cases hybrid <;> simp [CommitKeys.toLocalOutput_eq_core, Output.proofs, TapTree.paths]

/-- The leaves of `to_remote` are at 0 and 1. -/
theorem toRemote_at (p : PaymentKeys) (hybrid : Bool) : ∃ proof,
    (p.output.proofs rule)[if hybrid then 1 else 0]? =
      some (if hybrid then p.hybrid else p.ecc, proof) := by
  cases hybrid <;> simp [PaymentKeys.output_eq_core, Output.proofs, TapTree.paths]

/-- The leaf a second-level transaction spends through: the two-key leaf,
except for a received HTLC, whose owner spends through the success leaf. -/
def secondLeaf (e : Entry) (hybrid : Bool) : Leaf :=
  match e.offered, e.lock with
  | false, .hash h => if hybrid then k.receivedSuccessHybrid h else k.receivedSuccessEcc h
  | _, _ => if hybrid then k.timeoutHybrid else k.timeoutEcc

/-- The second-level leaf is at `secondLevelLeaf`. -/
theorem secondLeaf_at (e : Entry) (hybrid : Bool) : ∃ proof,
    ((e.tree k).proofs rule)[secondLevelLeaf e hybrid]? = some (secondLeaf k e hybrid, proof) := by
  obtain ⟨offered, lock, amount, expiry⟩ := e
  cases offered <;> cases lock <;> cases hybrid <;>
    simp [Entry.tree, secondLevelLeaf, secondLeaf, CommitKeys.offeredHtlc_eq_htlcTree,
      CommitKeys.receivedHtlc_eq_htlcTree, CommitKeys.offeredPtlc_eq_htlcTree,
      CommitKeys.receivedPtlc_eq_htlcTree, htlcTree, Output.proofs, TapTree.paths]

/-- The success leaves of an offered HTLC are at 2 and 5. -/
theorem offeredSuccess_at (hash : Hash256) (hybrid : Bool) : ∃ proof,
    ((k.offeredHtlc hash).proofs rule)[if hybrid then 5 else 2]? =
      some (if hybrid then k.offeredSuccessHybrid hash else k.offeredSuccessEcc hash, proof) := by
  cases hybrid <;>
    simp [CommitKeys.offeredHtlc_eq_htlcTree, htlcTree, Output.proofs, TapTree.paths]

/-- The timeout leaves of a received entry are at 1 and 4. -/
theorem receivedTimeout_at (lock : Lock) (amount : UInt64) (expiry : LockValue) (hybrid : Bool) :
    ∃ proof, ((Entry.tree k ⟨false, lock, amount, expiry⟩).proofs rule)[if hybrid then 4 else 1]? =
      some (if hybrid then k.receivedTimeoutHybrid expiry else k.receivedTimeoutEcc expiry,
        proof) := by
  cases lock <;> cases hybrid <;>
    simp [Entry.tree, CommitKeys.receivedHtlc_eq_htlcTree, CommitKeys.receivedPtlc_eq_htlcTree,
      htlcTree, Output.proofs, TapTree.paths]

/-- The claim leaves of an offered PTLC are at 2 and 5. -/
theorem claim_at (hybrid : Bool) : ∃ proof,
    (k.offeredPtlc.proofs rule)[if hybrid then 5 else 2]? =
      some (if hybrid then k.claimHybrid else k.claimEcc, proof) := by
  cases hybrid <;>
    simp [CommitKeys.offeredPtlc_eq_htlcTree, htlcTree, Output.proofs, TapTree.paths]

/-- The revocation leaves of an entry are at 0 and 3. -/
theorem entryRevoke_at (e : Entry) (hybrid : Bool) : ∃ proof,
    ((e.tree k).proofs rule)[if hybrid then 3 else 0]? =
      some (if hybrid then k.revokeHybrid else k.revokeEcc, proof) := by
  obtain ⟨offered, lock, amount, expiry⟩ := e
  cases offered <;> cases lock <;> cases hybrid <;>
    simp [Entry.tree, CommitKeys.offeredHtlc_eq_htlcTree,
      CommitKeys.receivedHtlc_eq_htlcTree, CommitKeys.offeredPtlc_eq_htlcTree,
      CommitKeys.receivedPtlc_eq_htlcTree, htlcTree, Output.proofs, TapTree.paths]

end Leaves

/-! ## The steps -/

variable {unspent : List Slot} {i : Nat} {prevout : OutPoint} {material : Mat}
  {version lockTime sequence : UInt32} {hybrid : Bool} {out : TxOut}

/-- **The owner's delayed sweep exists** for a `to_local` or second-level
output whose delay leaf is ready. -/
theorem sweepLocal_exists {k : CommitKeys} {value : UInt64}
    (hslot : unspent[i]? = some ⟨prevout, .toLocal k value⟩) (hout : out.value ≤ value)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hr : ReadyOn rule version lockTime
      (spendPlan rule k.toLocalOutput (if hybrid then 2 else 0) prevout
        (UInt32.ofNat k.toSelfDelay.1) value material) [out]
      (if hybrid then k.toLocal.delayHybrid else k.toLocal.delayEcc) material) :
    ∃ m, step rule (.published unspent) (.sweepLocal i version lockTime hybrid material out) =
      some m ∧ m.spends = [⟨prevout, .toLocal k value⟩] ∧ m.wallet = [] ∧ m.tx.isSome := by
  obtain ⟨proof, hget⟩ := toLocal_delay_at k rule hybrid
  obtain ⟨t, ht⟩ := spendTx_one (c := ⟨prevout, value, k.toLocalOutput, if hybrid then 2 else 0,
      UInt32.ofNat k.toSelfDelay.1, material⟩) (version := version) (lockTime := lockTime)
    (out := out) (by simp [CommitKeys.toLocalOutput_eq_core, TapTree.depth]) hget
    (enabled_of (by cases hybrid <;> rfl) hen)
    (by cases hybrid
        · exact CommitKeys.delayEcc_script_short k
        · exact CommitKeys.delayHybrid_script_short k) hr
  refine ⟨resolve unspent i ⟨prevout, .toLocal k value⟩ [] t, ?_, rfl, rfl, rfl⟩
  simp [step, Flow.sweepLocal, hslot, hout, toLocalSweep, ht]

/-- **The remote node's sweep exists** for a `to_remote` or PTLC-claim
output whose payment leaf is ready. -/
theorem sweepRemote_exists {p : PaymentKeys} {value : UInt64}
    (hslot : unspent[i]? = some ⟨prevout, .toRemote p value⟩) (hout : out.value ≤ value)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hr : ReadyOn rule version lockTime
      (spendPlan rule p.output (if hybrid then 1 else 0) prevout sequence value material) [out]
      (if hybrid then p.hybrid else p.ecc) material) :
    ∃ m, step rule (.published unspent)
        (.sweepRemote i version lockTime sequence hybrid material out) =
      some m ∧ m.spends = [⟨prevout, .toRemote p value⟩] ∧ m.wallet = [] ∧ m.tx.isSome := by
  obtain ⟨proof, hget⟩ := toRemote_at rule p hybrid
  obtain ⟨t, ht⟩ := spendTx_one (c := ⟨prevout, value, p.output, if hybrid then 1 else 0,
      sequence, material⟩) (version := version) (lockTime := lockTime)
    (out := out) (by simp [PaymentKeys.output_eq_core, TapTree.depth]) hget
    (enabled_of (by cases hybrid <;> rfl) hen)
    (by cases hybrid
        · exact PaymentKeys.ecc_script_short p
        · exact PaymentKeys.hybrid_script_short p) hr
  refine ⟨resolve unspent i ⟨prevout, .toRemote p value⟩ [] t, ?_, rfl, rfl, rfl⟩
  simp [step, Flow.sweepRemote, hslot, hout, toRemoteSweep, ht]

/-- The second-level leaf is ECC exactly when the spend is not hybrid. -/
theorem secondLeaf_kind (k : CommitKeys) (e : Entry) (hybrid : Bool) :
    (secondLeaf k e hybrid).kind = if hybrid then .pqc else .ecc := by
  obtain ⟨offered, lock, amount, expiry⟩ := e
  cases offered <;> cases lock <;> cases hybrid <;> rfl

/-- The second-level leaf's script fits a witness. -/
theorem secondLeaf_short (k : CommitKeys) (e : Entry) (hybrid : Bool) :
    Short (secondLeaf k e hybrid).script := by
  obtain ⟨offered, lock, amount, expiry⟩ := e
  cases offered <;> cases lock <;> cases hybrid <;> simp only [secondLeaf, Bool.false_eq_true,
    ↓reduceIte]
  all_goals first
    | exact CommitKeys.timeoutEcc_script_short k
    | exact CommitKeys.timeoutHybrid_script_short k
    | exact CommitKeys.receivedSuccessEcc_script_short k _
    | exact CommitKeys.receivedSuccessHybrid_script_short k _

/-- **The owner's second-level transaction exists** for an HTLC or PTLC
output whose two-key leaf, or for a received HTLC whose success leaf, is
ready on the HTLC-timeout, HTLC-success, PTLC-timeout or PTLC-success
transaction. -/
theorem secondLevel_exists {k : CommitKeys} {e : Entry}
    (hslot : unspent[i]? = some ⟨prevout, .entry k e⟩)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hr : ReadyOn rule 3 (if e.offered then UInt32.ofNat e.expiry.1 else 0)
      (spendPlan rule (e.tree k) (secondLevelLeaf e hybrid) prevout 0 e.amount material)
      [txOut rule k.secondLevel e.amount] (secondLeaf k e hybrid) material) :
    ∃ m, step rule (.published unspent) (.secondLevel i hybrid material) = some m ∧
      m.spends = [⟨prevout, .entry k e⟩] ∧ m.wallet = [] ∧ m.tx.isSome := by
  obtain ⟨proof, hget⟩ := secondLeaf_at k rule e hybrid
  obtain ⟨t, ht⟩ := assemble_spendPlan (by simp) (e.tree_depth k) hget
    (enabled_of (secondLeaf_kind k e hybrid) hen) (secondLeaf_short k e hybrid) hr
  refine ⟨resolve unspent i ⟨prevout, .entry k e⟩ [⟨⟨t.txid, 0⟩, .toLocal k e.amount⟩] t, ?_,
    rfl, rfl, rfl⟩
  simp [step, Flow.secondLevel, hslot, secondLevelTx, ht]

/-- **The remote node's success spend of an offered HTLC exists** when its
success leaf is ready: it holds the preimage and can sign. -/
theorem remoteSuccess_exists {k : CommitKeys} {h : Hash256} {amount : UInt64}
    {expiry : LockValue}
    (hslot : unspent[i]? = some ⟨prevout, .entry k ⟨true, .hash h, amount, expiry⟩⟩)
    (hout : out.value ≤ amount) (hen : hybrid = false → rule.eccDisabled = false)
    (hr : ReadyOn rule version lockTime
      (spendPlan rule (k.offeredHtlc h) (if hybrid then 5 else 2) prevout sequence amount material)
      [out] (if hybrid then k.offeredSuccessHybrid h else k.offeredSuccessEcc h) material) :
    ∃ m, step rule (.published unspent)
        (.remoteSuccess i version lockTime sequence hybrid material out) = some m ∧
      m.spends = [⟨prevout, .entry k ⟨true, .hash h, amount, expiry⟩⟩] ∧ m.wallet = [] ∧
      m.tx.isSome := by
  obtain ⟨proof, hget⟩ := offeredSuccess_at k rule h hybrid
  obtain ⟨t, ht⟩ := spendTx_one (c := ⟨prevout, amount, k.offeredHtlc h,
      if hybrid then 5 else 2, sequence, material⟩) (version := version) (lockTime := lockTime)
    (out := out) (htlcTree_depth ..) hget (enabled_of (by cases hybrid <;> rfl) hen)
    (by cases hybrid
        · exact CommitKeys.offeredSuccessEcc_script_short k h
        · exact CommitKeys.offeredSuccessHybrid_script_short k h) hr
  refine ⟨resolve unspent i ⟨prevout, .entry k ⟨true, .hash h, amount, expiry⟩⟩ [] t, ?_,
    rfl, rfl, rfl⟩
  simp [step, Flow.remoteSuccess, hslot, hout, ht]

/-- **The remote node's timeout spend of a received HTLC or PTLC exists**
when its timeout leaf is ready: the lock time has reached `cltv_expiry`
and it can sign. -/
theorem remoteTimeout_exists {k : CommitKeys} {lock : Lock} {amount : UInt64}
    {expiry : LockValue}
    (hslot : unspent[i]? = some ⟨prevout, .entry k ⟨false, lock, amount, expiry⟩⟩)
    (hout : out.value ≤ amount) (hen : hybrid = false → rule.eccDisabled = false)
    (hr : ReadyOn rule version lockTime
      (spendPlan rule (Entry.tree k ⟨false, lock, amount, expiry⟩) (if hybrid then 4 else 1)
        prevout sequence amount material)
      [out] (if hybrid then k.receivedTimeoutHybrid expiry else k.receivedTimeoutEcc expiry)
      material) :
    ∃ m, step rule (.published unspent)
        (.remoteTimeout i version lockTime sequence hybrid material out) = some m ∧
      m.spends = [⟨prevout, .entry k ⟨false, lock, amount, expiry⟩⟩] ∧ m.wallet = [] ∧
      m.tx.isSome := by
  obtain ⟨proof, hget⟩ := receivedTimeout_at k rule lock amount expiry hybrid
  obtain ⟨t, ht⟩ := spendTx_one (c := ⟨prevout, amount, Entry.tree k ⟨false, lock, amount, expiry⟩,
      if hybrid then 4 else 1, sequence, material⟩) (version := version) (lockTime := lockTime)
    (out := out) (Entry.tree_depth k _) hget (enabled_of (by cases hybrid <;> rfl) hen)
    (by cases hybrid
        · exact CommitKeys.receivedTimeoutEcc_script_short k expiry
        · exact CommitKeys.receivedTimeoutHybrid_script_short k expiry) hr
  refine ⟨resolve unspent i ⟨prevout, .entry k ⟨false, lock, amount, expiry⟩⟩ [] t, ?_,
    rfl, rfl, rfl⟩
  simp [step, Flow.remoteTimeout, hslot, hout, ht]

/-- **The remote node's PTLC-claim transaction exists** when the claim
leaf is ready: it can sign, and holds a signature for the owner's key,
which is the owner's pre-signature it completed. -/
theorem ptlcClaim_exists {k : CommitKeys} {amount : UInt64} {expiry : LockValue}
    (hslot : unspent[i]? = some ⟨prevout, .entry k ⟨true, .point, amount, expiry⟩⟩)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hr : ReadyOn rule 3 0
      (spendPlan rule k.offeredPtlc (if hybrid then 5 else 2) prevout 0 amount material)
      [txOut rule k.toRemote.output amount] (if hybrid then k.claimHybrid else k.claimEcc)
      material) :
    ∃ m, step rule (.published unspent) (.ptlcClaim i hybrid material) = some m ∧
      m.spends = [⟨prevout, .entry k ⟨true, .point, amount, expiry⟩⟩] ∧ m.wallet = [] ∧
      m.tx.isSome := by
  obtain ⟨proof, hget⟩ := claim_at k rule hybrid
  obtain ⟨t, ht⟩ := assemble_spendPlan (d := k.offeredPtlc) (by simp) (htlcTree_depth ..) hget
    (enabled_of (by cases hybrid <;> rfl) hen)
    (by cases hybrid
        · exact CommitKeys.claimEcc_script_short k
        · exact CommitKeys.claimHybrid_script_short k) hr
  refine ⟨resolve unspent i ⟨prevout, .entry k ⟨true, .point, amount, expiry⟩⟩
    [⟨⟨t.txid, 0⟩, .toRemote k.toRemote amount⟩] t, ?_, rfl, rfl, rfl⟩
  simp [step, Flow.ptlcClaim, hslot, ptlcClaimTx, ht]

/-- **The revocation spend of a `to_local` or second-level output exists**
when its revocation leaf is ready. -/
theorem punishLocal_exists {k : CommitKeys} {value : UInt64}
    (hslot : unspent[i]? = some ⟨prevout, .toLocal k value⟩) (hout : out.value ≤ value)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hr : ReadyOn rule version lockTime
      (spendPlan rule k.toLocalOutput (if hybrid then 3 else 1) prevout sequence value material)
      [out] (if hybrid then k.revokeHybrid else k.revokeEcc) material) :
    ∃ m, step rule (.published unspent)
        (.punish i version lockTime sequence hybrid material out) = some m ∧
      m.spends = [⟨prevout, .toLocal k value⟩] ∧ m.wallet = [] ∧ m.tx.isSome := by
  obtain ⟨proof, hget⟩ := toLocal_revoke_at k rule hybrid
  obtain ⟨t, ht⟩ := spendTx_one (c := ⟨prevout, value, k.toLocalOutput, if hybrid then 3 else 1,
      sequence, material⟩) (version := version) (lockTime := lockTime)
    (out := out) (by simp [CommitKeys.toLocalOutput_eq_core, TapTree.depth]) hget
    (enabled_of (by cases hybrid <;> rfl) hen)
    (by cases hybrid
        · exact CommitKeys.revokeEcc_script_short k
        · exact CommitKeys.revokeHybrid_script_short k) hr
  refine ⟨resolve unspent i ⟨prevout, .toLocal k value⟩ [] t, ?_, rfl, rfl, rfl⟩
  simp [step, Flow.punish, hslot, hout, ht]

/-- **The revocation spend of an HTLC or PTLC output exists** when its
revocation leaf is ready. -/
theorem punishEntry_exists {k : CommitKeys} {e : Entry}
    (hslot : unspent[i]? = some ⟨prevout, .entry k e⟩) (hout : out.value ≤ e.amount)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hr : ReadyOn rule version lockTime
      (spendPlan rule (e.tree k) (if hybrid then 3 else 0) prevout sequence e.amount material)
      [out] (if hybrid then k.revokeHybrid else k.revokeEcc) material) :
    ∃ m, step rule (.published unspent)
        (.punish i version lockTime sequence hybrid material out) = some m ∧
      m.spends = [⟨prevout, .entry k e⟩] ∧ m.wallet = [] ∧ m.tx.isSome := by
  obtain ⟨proof, hget⟩ := entryRevoke_at k rule e hybrid
  obtain ⟨t, ht⟩ := spendTx_one (c := ⟨prevout, e.amount, e.tree k, if hybrid then 3 else 0,
      sequence, material⟩) (version := version) (lockTime := lockTime)
    (out := out) (e.tree_depth k) hget (enabled_of (by cases hybrid <;> rfl) hen)
    (by cases hybrid
        · exact CommitKeys.revokeEcc_script_short k
        · exact CommitKeys.revokeHybrid_script_short k) hr
  refine ⟨resolve unspent i ⟨prevout, .entry k e⟩ [] t, ?_, rfl, rfl, rfl⟩
  simp [step, Flow.punish, hslot, hout, ht]

/-! ## From the table to the machine -/

/-- **A step that spends one channel output is a step of the machine**
when that output's outpoint was not spent before, and the base-layer rule
accepts the witness of its input for the output's tree. -/
theorem fire_one {s : State} {unspent : List Slot} (hs : s.phase = .published unspent)
    {a : Action} {m : Move} {slot : Slot} (hstep : step rule (.published unspent) a = some m)
    (hsp : m.spends = [slot]) (hw : m.wallet = []) (htx : m.tx.isSome)
    (hfresh : slot.outpoint ∉ s.spent) :
    fire rule s a = some m ∧ ∃ t, m.tx = some t ∧ ∀ flags, Active rule flags →
      ∀ d, slot.kind.tree = some d →
        verifyOutput rule flags ⟨[slot.kind.txOut rule], 0, t⟩ (t.inputWitness 0)
          (d.root rule) = .ok () := by
  have hfire : fire rule s a = some m := by
    have hfr : m.Fresh s := by
      refine ⟨?_, ?_, ?_⟩
      · simp [Move.outpoints, hsp, hw]
      · simp [Move.outpoints, hsp, hw, hfresh]
      · simp [hw]
    simp [fire, hs, hstep, hfr]
  refine ⟨hfire, ?_⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp htx
  refine ⟨t, ht, fun flags hact d hd => ?_⟩
  have hsound := fire_sound (show s.Wf by simp [State.Wf, hs, Phase.Wf]) hfire
  have := hsound.accepted t ht flags hact (by simp [hw]) 0 d (by simp [Move.trees, hsp, hw, hd])
  simpa [Move.prevouts, hsp, hw] using this

/-! ## The anchor -/

/-- **The spend a fee-paying child's builder signs for its wallet input**:
input 1 of a transaction whose inputs are the anchor's and the coin's. -/
def AnchorSpend (lockTime : UInt32) (a p : InputPlan) (out : TxOut) (ctx : SpendContext) :
    Prop :=
  ctx.spentOutputs = [a.spent, p.spent] ∧ ctx.index = 1 ∧ ctx.tx.body.version = 3 ∧
    ctx.tx.body.lockTime = lockTime ∧ ctx.tx.body.inputs.val = [a.txIn, p.txIn] ∧
    ctx.tx.body.outputs.val = [out]

/-- **The assembler returns a fee-paying child** when the anchor's plan
gives the empty witness and the coin's plan a witness it can carry on every
spend of its input. -/
theorem assemble_anchor {lockTime : UInt32} {a p : InputPlan} {out : TxOut}
    (ha : ∀ ctx, a.witness ctx = some [])
    (hw : ∀ ctx, AnchorSpend lockTime a p out ctx → ∃ w, p.witness ctx = some w ∧ Carriable w) :
    ∃ t, assemble 3 lockTime [a, p] [out] = some t := by
  let body : TxBody := ⟨3, ⟨[a.txIn, p.txIn], by simp⟩, ⟨[out], by simp⟩, lockTime⟩
  have hb : unsignedBody 3 lockTime [a, p] [out] = some body := by
    simp only [unsignedBody, List.map_cons, List.map_nil,
      CountedList.ofList?_eq_some (show [out].length < 2 ^ 64 by simp),
      CountedList.ofList?_eq_some (show [a.txIn, p.txIn].length < 2 ^ 64 by simp)]
    rfl
  have hne : body.inputs.val ≠ [] := by simp [body]
  obtain ⟨w, hwit, hwne, hlen, hshort⟩ :=
    hw ⟨[a.spent, p.spent], 1, Tx.legacy body hne⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfit : w.length < 2 ^ 64 ∧ ∀ e ∈ w, e.length < 2 ^ 64 := ⟨by omega, hshort⟩
  have hws : toWitnessStack w =
      some ⟨w.attach.map fun e => ⟨e.1, hfit.2 _ e.2⟩, by simpa using hfit.1⟩ := by
    unfold toWitnessStack
    rw [dite_eq_left_of_eq_true (eq_true hfit)]
  have hfit0 : ([] : List (List UInt8)).length < 2 ^ 64 ∧
      ∀ e ∈ ([] : List (List UInt8)), e.length < 2 ^ 64 := by simp
  have hws0 : toWitnessStack [] = some ⟨[], by simp⟩ := by
    unfold toWitnessStack
    rw [dite_eq_left_of_eq_true (eq_true hfit0)]
    rfl
  unfold assemble
  simp only [hb, Option.bind_eq_bind, Option.bind_some, Tx.legacy?_eq_some hne,
    collectWitnesses, List.map_cons, List.map_nil, ha, hwit, hws, hws0, Option.pure_def]
  split
  · split
    · exact ⟨_, rfl⟩
    · rename_i hno
      exfalso; apply hno
      refine ⟨⟨p.txIn, ⟨w.attach.map fun e => ⟨e.1, hfit.2 _ e.2⟩, by simpa using hfit.1⟩⟩,
        by simp [body], ?_⟩
      simpa [WitnessStack.NonEmpty] using hwne
  · rename_i hno
    exact absurd (by simp [body]) hno

/-- **The fee-paying child exists** for the anchor, given a wallet coin
whose leaf is ready on the child's spend of it and whose tree is within
the proof depth, when the child's output does not exceed the anchor and
the coin together. -/
theorem bump_exists {value : UInt64} {coin : Tx.Coin} {l : Leaf} {proof : List UInt8}
    (hslot : unspent[i]? = some ⟨prevout, .anchor value⟩)
    (hout : out.value.toNat ≤ value.toNat + coin.value.toNat)
    (hdepth : coin.tree.tree.depth ≤ 128)
    (hget : (coin.tree.proofs rule)[coin.leaf]? = some (l, proof))
    (hen : ¬ (l.kind = .ecc ∧ rule.eccDisabled = true)) (hscript : Short l.script)
    (hr : ∀ ctx, AnchorSpend lockTime (anchorPlan prevout coin.sequence value) (coin.plan rule)
      out ctx → Ready l (Output.leafEnv rule ctx l) (coin.material ctx l)) :
    ∃ m, step rule (.published unspent) (.bump i lockTime coin out) = some m ∧
      m.spends = [⟨prevout, .anchor value⟩] ∧ m.wallet = [coin] ∧ m.tx.isSome := by
  obtain ⟨t, ht⟩ := assemble_anchor (a := anchorPlan prevout coin.sequence value)
    (p := coin.plan rule) (lockTime := lockTime) (out := out) (fun _ => rfl) fun ctx hctx => by
      obtain ⟨w, hw, hroom, hfit⟩ := hr ctx hctx
      have hwit : leafWitness rule coin.tree coin.leaf coin.material ctx =
          some (Output.witness w l proof) := by
        unfold leafWitness
        simp [hget, hen, hw, hroom]
      have hproof := proof_short (List.mem_of_getElem? hget) hdepth
      refine ⟨_, hwit, by simp [Output.witness], by simp [Output.witness]; omega, ?_⟩
      intro x hx
      simp only [Output.witness, List.mem_append, List.mem_reverse, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl
      · exact hfit x hx
      · exact hscript
      · exact hproof
  refine ⟨⟨some t, [⟨prevout, .anchor value⟩], [coin], [], .published (unspent.eraseIdx i)⟩,
    ?_, rfl, rfl, rfl⟩
  simp [step, Flow.bump, hslot, hout, feeChild, ht]

end PqChain.Know
