import PqChain.Script.Outputs
import LeanScript.Assemble

/-!
  # Building a transaction that spends base-layer outputs

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  Every transaction of the channel is built the same way, with btclean's
  transaction assembler `LeanScript.assemble`: one `InputPlan` for each
  input, which names the outpoint, the sequence and the output spent and
  says how to produce the witness, and the outputs in order. The assembler
  builds the unsigned transaction, asks each plan for its witness on that
  transaction, and returns the transaction that carries the witnesses, a
  value of btclean's `Tx` that its codec serializes.

  This module adds the plan for an input that spends a base-layer output
  through one of its leaves, and the theorem that such an input is accepted.

  * `Output.txOut`: the transaction output that pays an amount to a tree,
    with the 34-byte script of rule BL1 (`scriptPubKey_length`).
  * `Keyring`: one signing oracle for each scheme, and the hash type each
    key signs with. `Keyring.material` asks the oracle of each key's scheme
    for a signature on the base-layer signature hash of the leaf under that
    key's hash type, and makes the witness item the model expects: a P-521
    signature as it is for `SIGHASH_DEFAULT` and followed by the hash-type
    byte otherwise, and a SHRINCS signature always followed by its
    hash-type byte.
  * `leafWitness`: the witness of a spend through leaf `i` of a tree, from
    material: the satisfier's items, the leaf's script and its proof. It is
    `none` when the leaf is a disabled ECC leaf, when the satisfier cannot
    produce items the leaf's checks accept, or when the stack has no room.
  * `leafWitness_accepted`: every witness it returns is accepted by
    `verifyOutput`.
  * `assemble_accepted`: **the satisfiability theorem.** In an assembled
    transaction, an input whose plan is `leafWitness` carries a witness
    that `verifyOutput` accepts for the tree's root, in the spend of that
    input by the assembled transaction.

  What the satisfiability theorem shows: if the assembler returns a
  transaction, the witness it built for the input is accepted by the
  base-layer rule. The satisfier only returns items that the leaf's
  signature checks accept, so the theorem needs no hypothesis about the
  oracles. What it does not show: that the assembler returns a transaction.
  That needs oracles whose signatures the rule's verification parameters
  accept, which is a property of a signature scheme and is not modelled.
  `PqChain.Tx.Tests` runs the assembler with toy schemes. The theorem also
  says nothing about the consensus rule for the input, about fees, or about
  any input that is not a base-layer output.

  `weight` and `vsize` are the weight and the virtual size of BIP 141,
  computed from btclean's serialization: three times the length of the
  serialized body plus the length of the serialized transaction.
-/

namespace PqChain.Tx

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script

/-- The output script of a tree is 34 bytes (rule BL1). -/
theorem scriptPubKey_length (rule : Rule) (d : Output) : (d.scriptPubKey rule).length = 34 := by
  simp [Output.scriptPubKey, Script.Pq.scriptPubKey, Output.root_length]

/-- A byte string of at most 34 bytes as a script. -/
def scriptOf (code : List UInt8) (h : code.length ≤ 34) : BtcLean.Script :=
  ⟨⟨code, by omega⟩⟩

/-- The transaction output that pays an amount to a tree: `<pq_version>
<merkle_root>` (rule BL1). -/
def txOut (rule : Rule) (d : Output) (value : UInt64) : TxOut :=
  ⟨value, scriptOf (d.scriptPubKey rule) (by rw [scriptPubKey_length])⟩

/-- The script of the output that pays a tree is the tree's output script. -/
@[simp] theorem txOut_scriptPubKey (rule : Rule) (d : Output) (value : UInt64) :
    (txOut rule d value).scriptPubKey.code.val = d.scriptPubKey rule := rfl

/-- Signing oracles and the hash type each key signs with. -/
structure Keyring where
  /-- One oracle for each scheme. -/
  signers : Signers
  /-- The hash type of the signature made for a key. `0x00` is
  `SIGHASH_DEFAULT`. -/
  hashType : List UInt8 → UInt8

/-- The signature item for a key in a leaf, from the keyring: the oracle's
signature on the leaf's signature hash under the key's hash type, in the
form the model's signature check expects. -/
def Keyring.item (ring : Keyring) (rule : Rule) (ctx : SpendContext) (l : Leaf)
    (key : List UInt8) : Option (List UInt8) :=
  let hashType := ring.hashType key
  (sigMessage ctx (tapleafHash (rule.leafVersion l.kind) l.script) hashType 0xFFFFFFFF).bind
    fun h =>
      match keyScheme? l.kind key with
      | some .p521 =>
        (ring.signers.p521 key h.bytes).map fun sig =>
          if hashType = 0 then sig else sig ++ [hashType]
      | some .shrincs => (ring.signers.shrincs key h.bytes).map (· ++ [hashType])
      | none => none

/-- Material for spending a leaf: the keyring's signature items and the
given secrets. -/
def Keyring.material (ring : Keyring) (rule : Rule) (preimages : List (List UInt8))
    (ctx : SpendContext) (l : Leaf) : Material where
  signature := ring.item rule ctx l
  preimages := preimages

/-- The witness of a spend through leaf `i` of a tree, from material: the
satisfier's items, the leaf's script and the leaf's proof (rule BL8). -/
def leafWitness (rule : Rule) (d : Output) (i : Nat) (material : SpendContext → Leaf → Material)
    (ctx : SpendContext) : Option (List (List UInt8)) :=
  match (d.proofs rule)[i]? with
  | none => none
  | some (l, proof) =>
    if l.kind = .ecc ∧ rule.eccDisabled = true then none
    else
      match l.satisfy (Output.leafEnv rule ctx l) (material ctx l) with
      | none => none
      | some stack =>
        if stack.length + l.peak ≤ 1000 then some (Output.witness stack l proof) else none

/-- Every witness `leafWitness` returns is accepted by the base-layer rule
for the tree's root. -/
theorem leafWitness_accepted {rule : Rule} {d : Output} (hdepth : d.tree.depth ≤ 128)
    {flags : Flags} (hact : Active rule flags) {i : Nat}
    {material : SpendContext → Leaf → Material} {ctx : SpendContext} {wit : List (List UInt8)}
    (h : leafWitness rule d i material ctx = some wit) :
    verifyOutput rule flags ctx wit (d.root rule) = .ok () := by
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
  · rename_i hroom
    cases h
    exact Output.verifyOutput_of_eval d rule hdepth hact.cltv hact.csv hact.shrincsSize ctx
      (List.mem_of_getElem? hget) hen hroom (Leaf.satisfy_sound hsat)
  · cases h

/-- The base-layer rule reads the spending transaction only through its
witness-free body. -/
theorem verifyOutput_eq_of_body_eq {spent : List TxOut} {index : Nat} {tx₁ tx₂ : Tx}
    (h : tx₁.body = tx₂.body) (rule : Rule) (flags : Flags) (wit : List (List UInt8))
    (root : List UInt8) :
    verifyOutput rule flags ⟨spent, index, tx₁⟩ wit root =
      verifyOutput rule flags ⟨spent, index, tx₂⟩ wit root := by
  have hc : ∀ kind leaf, signatureChecker rule kind ⟨spent, index, tx₁⟩ leaf =
      signatureChecker rule kind ⟨spent, index, tx₂⟩ leaf := by
    intro kind leaf
    have hs : verifySignature rule kind ⟨spent, index, tx₁⟩ leaf =
        verifySignature rule kind ⟨spent, index, tx₂⟩ leaf := by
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
    simp only [signatureChecker, hs, hl, hq]
  simp only [verifyOutput, hc]

/-- The plan of an input that spends a tree through its leaf `i`. -/
def spendPlan (rule : Rule) (d : Output) (i : Nat) (prevout : OutPoint) (sequence : UInt32)
    (value : UInt64) (material : SpendContext → Leaf → Material) : InputPlan :=
  ⟨prevout, sequence, txOut rule d value, leafWitness rule d i material⟩

/-- **The satisfiability theorem.** In a transaction the assembler returns,
an input whose plan produces its witness with `leafWitness` for a tree
carries a witness that the base-layer rule accepts for the tree's root, in
the spend of that input by the assembled transaction with the plans' spent
outputs. -/
theorem assemble_accepted {version lockTime : UInt32} {plans : List InputPlan}
    {outputs : List TxOut} {tx : Tx} (h : assemble version lockTime plans outputs = some tx)
    {rule : Rule} {d : Output} (hdepth : d.tree.depth ≤ 128) {flags : Flags}
    (hact : Active rule flags) {i j : Nat} (hi : i < plans.length)
    {material : SpendContext → Leaf → Material}
    (hplan : plans[i].witness = leafWitness rule d j material) :
    verifyOutput rule flags ⟨plans.map InputPlan.spent, i, tx⟩ (tx.inputWitness i)
      (d.root rule) = .ok () := by
  obtain ⟨body, unsigned, hb, hu, hw⟩ := inputWitness_assemble h hi
  obtain ⟨body', unsigned', hb', hu', hub, htb⟩ := body_assemble h
  rw [hb] at hb'
  cases hb'
  rw [hu] at hu'
  cases hu'
  rw [hplan] at hw
  rw [verifyOutput_eq_of_body_eq (htb.trans hub.symm) rule flags _ _]
  exact leafWitness_accepted hdepth hact hw

/-- The weight of a transaction (BIP 141): three times the size of its
witness-free body plus its full size. -/
def weight (tx : Tx) : Nat := 3 * (Codec.encode tx.body).length + (Codec.encode tx).length

/-- The virtual size of a transaction: its weight divided by four, rounded
up. -/
def vsize (tx : Tx) : Nat := (weight tx + 3) / 4

end PqChain.Tx
