import PqChain.Props.Sighash
import PqChain.Tx.Channel

/-!
  # What the transaction builder's leaf choice gives

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain.Tx` proves that the input of each transaction it builds is
  accepted (`assemble_accepted`). Acceptance alone gives only the output's
  list of paths, which holds of any accepted witness. The builder knows
  more: it spends through the leaf at an index it chose. This module
  recovers that.

  * `leafEnv_eq_of_body_eq`: a leaf's answers read the spending transaction
    only through its witness-free body. The builder makes a witness against
    the unsigned transaction, and this moves the leaf's meaning to the
    assembled one.
  * `leafWitness_spends` and `assemble_spends`: the witness the builder
    makes for leaf `j` of a tree is a spend through the leaf at index `j` of
    the tree's proofs, that leaf is not a disabled ECC leaf, and its meaning
    holds on the witness items in the spend of the assembled transaction.
  * `offeredHtlc_leaf`, `offeredPtlc_leaf`, `toLocal_leaf`: which leaf is
    at which index.

  These lemmas are about `PqChain.Tx.leafWitness` and `LeanScript.assemble`
  and would sit in `PqChain/Tx/Build.lean`. They are here because this
  layer does not edit that module.
-/

namespace PqChain.Props

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx

/-- A leaf's answers read the spending transaction only through its
witness-free body. -/
theorem leafEnv_eq_of_body_eq {spent : List TxOut} {index : Nat} {tx₁ tx₂ : Tx}
    (h : tx₁.body = tx₂.body) (rule : Rule) (l : Leaf) :
    Output.leafEnv rule ⟨spent, index, tx₁⟩ l = Output.leafEnv rule ⟨spent, index, tx₂⟩ l := by
  have hs : ∀ leaf, verifySignature rule l.kind ⟨spent, index, tx₁⟩ leaf =
      verifySignature rule l.kind ⟨spent, index, tx₂⟩ leaf := by
    intro leaf
    funext sig key pos
    simp only [verifySignature, sigMessage, Sighash.Taproot.taproot_eq_of_body_eq h]
  have hl : (⟨spent, index, tx₁⟩ : SpendContext).checkLockTime =
      (⟨spent, index, tx₂⟩ : SpendContext).checkLockTime := by
    funext n
    simp only [SpendContext.checkLockTime, SpendContext.input, h]
  have hq : (⟨spent, index, tx₁⟩ : SpendContext).checkSequence =
      (⟨spent, index, tx₂⟩ : SpendContext).checkSequence := by
    funext n
    simp only [SpendContext.checkSequence, SpendContext.input, h]
  simp only [Output.leafEnv, Output.leafChecker, signatureChecker, hs, hl, hq]

/-- **The builder's witness is a spend through the leaf it chose.** A
witness `leafWitness` returns for index `j` is a spend through the leaf at
index `j` of the tree's proofs, that leaf is not a disabled ECC leaf, and
its meaning holds on the witness items. -/
theorem leafWitness_spends {rule : Rule} {d : Output} {j : Nat}
    {material : SpendContext → Leaf → Material} {ctx : SpendContext} {wit : List (List UInt8)}
    (h : leafWitness rule d j material ctx = some wit) :
    ∃ l proof, (d.proofs rule)[j]? = some (l, proof) ∧
      ¬ (l.kind = .ecc ∧ rule.eccDisabled = true) ∧ SpendsLeaf rule ctx d wit l := by
  unfold leafWitness at h
  split at h
  · cases h
  rename_i l proof hget
  split at h
  · cases h
  rename_i hen
  split at h
  · cases h
  rename_i stack hsat
  split at h
  · cases h
    exact ⟨l, proof, hget, hen, stack, Leaf.satisfy_sound hsat, proof,
      List.mem_of_getElem? hget, rfl⟩
  · cases h

/-- **The assembled input is a spend through the leaf the plan chose.** In
a transaction the assembler returns, an input whose plan makes its witness
with `leafWitness` for index `j` of a tree is a spend through the leaf at
index `j` of the tree's proofs, in the spend of that input by the assembled
transaction. -/
theorem assemble_spends {version lockTime : UInt32} {plans : List InputPlan}
    {outputs : List TxOut} {tx : Tx} (h : assemble version lockTime plans outputs = some tx)
    {rule : Rule} {d : Output} {i j : Nat} (hi : i < plans.length)
    {material : SpendContext → Leaf → Material}
    (hplan : plans[i].witness = leafWitness rule d j material) :
    ∃ l proof, (d.proofs rule)[j]? = some (l, proof) ∧
      ¬ (l.kind = .ecc ∧ rule.eccDisabled = true) ∧
      SpendsLeaf rule ⟨plans.map InputPlan.spent, i, tx⟩ d (tx.inputWitness i) l := by
  obtain ⟨body, unsigned, hb, hu, hw⟩ := inputWitness_assemble h hi
  obtain ⟨body', unsigned', hb', hu', hub, htb⟩ := body_assemble h
  rw [hb] at hb'
  cases hb'
  rw [hu] at hu'
  cases hu'
  rw [hplan] at hw
  obtain ⟨l, proof, hget, hen, stack, hev, hvia⟩ := leafWitness_spends hw
  refine ⟨l, proof, hget, hen, stack, ?_, hvia⟩
  rw [leafEnv_eq_of_body_eq (htb.trans hub.symm) rule l]
  exact hev

/-! ## Which leaf is at which index -/

variable {k : CommitKeys} {hash : Digest} {rule : Rule} {l : Leaf} {proof : List UInt8}

/-- The two-key leaves of an offered HTLC output are at indices 1 and 4 of
its proofs: the revocation leaf of each half is first. -/
theorem offeredHtlc_leaf {hybrid : Bool}
    (h : ((k.offeredHtlc hash).proofs rule)[if hybrid then 4 else 1]? = some (l, proof)) :
    l = if hybrid then k.timeoutHybrid else k.timeoutEcc := by
  cases hybrid <;>
    simp [CommitKeys.offeredHtlc_eq_htlcTree, htlcTree, Output.proofs, TapTree.paths] at h <;> simp [h.1]

/-- The claim leaves of an offered PTLC output are at indices 2 and 5 of
its proofs. -/
theorem offeredPtlc_leaf {hybrid : Bool}
    (h : (k.offeredPtlc.proofs rule)[if hybrid then 5 else 2]? = some (l, proof)) :
    l = if hybrid then k.claimHybrid else k.claimEcc := by
  cases hybrid <;>
    simp [CommitKeys.offeredPtlc_eq_htlcTree, htlcTree, Output.proofs, TapTree.paths] at h <;> simp [h.1]

/-- The delay leaves of `to_local` are at indices 0 and 2 of its proofs. -/
theorem toLocal_leaf {hybrid : Bool}
    (h : (k.toLocalOutput.proofs rule)[if hybrid then 2 else 0]? = some (l, proof)) :
    l = if hybrid then k.toLocal.delayHybrid else k.toLocal.delayEcc := by
  cases hybrid <;>
    simp [CommitKeys.toLocalOutput_eq_core, Output.proofs, TapTree.paths] at h <;> simp [h.1]

end PqChain.Props
