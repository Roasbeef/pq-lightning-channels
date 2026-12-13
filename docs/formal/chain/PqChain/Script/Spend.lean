import PqChain.Script.Trees

/-!
  # The shape of a spend theorem

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  Every output tree of the channel gets a theorem of the same form: the
  base-layer rule accepts a witness for the tree's root exactly when the
  witness is one of the listed spends. This module holds what those
  theorems share.

  * `Active rule flags`: the standing hypotheses of every spend theorem
    other than the binding hypothesis. `OP_CHECKLOCKTIMEVERIFY` and
    `OP_CHECKSEQUENCEVERIFY` are active, and every SHRINCS signature the
    verification parameter accepts is at least 49 bytes, so that its
    witness item pays for its own validation weight.
  * `Via rule d wit l items`: the witness `wit` is a spend of output `d`
    through leaf `l` with the witness items `items`, in witness order
    (bottom of the stack first), followed by the leaf's script and the
    leaf's proof. This is the witness of rule BL8.
  * `via_of_verifyOutput` and `verifyOutput_of_via`: the two directions of
    btclean's `Output.verifyOutput_iff`, restated with `Via`.

  The binding hypothesis `Output.Binding` says that no tagged-hash input of
  the tree has a second preimage. It is a hypothesis about SHA-256 at the
  tree's own inputs and is not proved. Unforgeability of either signature
  scheme is not assumed anywhere: a theorem says which signature items the
  rule's verification parameters must accept, and nothing about who can
  produce them.

  The module also has the two facts about script numbers that the script
  lengths need: a number from 128 to 32,767 is pushed as two bytes and a
  number from 32,768 to 8,388,607 as three.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq

/-- The standing hypotheses of a spend theorem: the two lock-time opcodes
are active, and an accepted SHRINCS signature is at least 49 bytes. -/
structure Active (rule : Rule) (flags : Flags) : Prop where
  /-- `OP_CHECKLOCKTIMEVERIFY` is active. -/
  cltv : flags.checkLockTimeVerify = true
  /-- `OP_CHECKSEQUENCEVERIFY` is active. -/
  csv : flags.checkSequenceVerify = true
  /-- Every SHRINCS signature the rule accepts is at least 49 bytes. -/
  shrincsSize : ShrincsItemSize rule

/-- The witness is a spend of the output through a leaf: the items, in
witness order, then the leaf's script and its proof (rule BL8). -/
def Via (rule : Rule) (d : Output) (wit : List (List UInt8)) (l : Leaf)
    (items : List (List UInt8)) : Prop :=
  ∃ proof, (l, proof) ∈ d.proofs rule ∧ wit = items ++ [l.script, proof]

/-- Every accepted spend is a spend through one of the output's leaves that
is not a disabled ECC leaf and whose meaning holds on the items. -/
theorem via_of_verifyOutput (d : Output) {rule : Rule} (hdepth : d.tree.depth ≤ 128)
    (hbind : d.Binding rule) {flags : Flags} (hact : Active rule flags) (ctx : SpendContext)
    {wit : List (List UInt8)} (h : verifyOutput rule flags ctx wit (d.root rule) = .ok ()) :
    ∃ l ∈ d.leaves, ¬ (l.kind = .ecc ∧ rule.eccDisabled = true) ∧
      ∃ stack, l.Eval (Output.leafEnv rule ctx l) stack ∧ Via rule d wit l stack.reverse := by
  obtain ⟨l, proof, stack, hmem, rfl, hen, hev⟩ :=
    Output.eval_of_verifyOutput d rule hdepth hbind hact.cltv hact.csv ctx h
  exact ⟨l, Output.mem_leaves_of_mem_proofs hmem, hen, stack, hev, proof, hmem, rfl⟩

/-- A spend through a leaf that is not a disabled ECC leaf, whose meaning
holds on the items and which has room on the stack, is accepted. -/
theorem verifyOutput_of_via (d : Output) {rule : Rule} (hdepth : d.tree.depth ≤ 128)
    {flags : Flags} (hact : Active rule flags) (ctx : SpendContext) {wit : List (List UInt8)}
    {l : Leaf} {items : List (List UInt8)} (hvia : Via rule d wit l items)
    (hen : ¬ (l.kind = .ecc ∧ rule.eccDisabled = true))
    (hroom : items.length + l.peak ≤ 1000)
    (hev : l.Eval (Output.leafEnv rule ctx l) items.reverse) :
    verifyOutput rule flags ctx wit (d.root rule) = .ok () := by
  obtain ⟨proof, hmem, rfl⟩ := hvia
  have := Output.verifyOutput_of_eval d rule hdepth hact.cltv hact.csv hact.shrincsSize ctx
    hmem hen (stack := items.reverse) (by simpa using hroom) hev
  simpa [Output.witness] using this

/-- The length of the data of a minimal push of a number between
`2 ^ (8 * k - 1)` and `2 ^ (8 * (k + 1) - 1)`, for `k` at least one, is
`k + 1` bytes. -/
theorem pushNum_data_length_eq {n k : Nat} (hk : 1 ≤ k) (hlo : 2 ^ (8 * k - 1) ≤ n)
    (hhi : n < 2 ^ (8 * (k + 1) - 1)) : (pushNum n).data.length = k + 1 := by
  have h : (ScriptNum.encode (n : Int)).length = k + 1 := by
    have hle := ScriptNum.encode_length_le (n := (n : Int)) (k := k + 1)
      (by simp only [Nat.abs_cast]; exact_mod_cast hhi)
    have hgt : ¬ (ScriptNum.encode (n : Int)).length ≤ k := by
      intro hlen
      have hbound := ScriptNum.abs_decode_lt (k := k) hlen
      rw [ScriptNum.decode_encode] at hbound
      simp only [Nat.abs_cast] at hbound
      have : n < 2 ^ (8 * k - 1) := by exact_mod_cast hbound
      omega
    omega
  have h128 : 128 ≤ n := by
    have : 2 ^ 7 ≤ 2 ^ (8 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  simp [pushNum, pushToken, show n ≠ 0 by omega, show ¬ n ≤ 16 by omega, h]

/-- A number from 128 to 32,767 is pushed as two bytes. -/
theorem pushNum_data_length_two {n : Nat} (hlo : 128 ≤ n) (hhi : n < 32768) :
    (pushNum n).data.length = 2 :=
  pushNum_data_length_eq (k := 1) (by omega) (by simpa using hlo) (by simpa using hhi)

/-- A number from 32,768 to 8,388,607 is pushed as three bytes. -/
theorem pushNum_data_length_three {n : Nat} (hlo : 32768 ≤ n) (hhi : n < 8388608) :
    (pushNum n).data.length = 3 :=
  pushNum_data_length_eq (k := 2) (by omega) (by simpa using hlo) (by simpa using hhi)

end PqChain.Script
