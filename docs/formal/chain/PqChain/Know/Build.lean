import PqChain.Know.Leaf

/-!
  # When a builder returns a transaction

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain.Tx.Build.assemble_accepted` says that if the assembler returns a
  transaction, its witnesses are accepted. This module says when it
  returns one: for a transaction with one input, exactly when the input's
  plan produces a witness on the unsigned transaction whose counts fit.
  Every transaction of a published commitment's outputs (the sweeps, the
  second-level and PTLC-claim transactions, and the spends of HTLC and
  PTLC outputs) has one input, so this is the step from "the leaf is
  ready" to "the builder returns a transaction".

  | Name | What it says |
  |---|---|
  | `OneSpend` | the spend the assembler asks a one-input plan's witness on: input 0 of a transaction with the builder's version, lock time, input and outputs |
  | `proof_short` | every proof of a tree of depth at most 128 fits a witness count |
  | `assemble_one` | the assembler returns a transaction for one plan and fewer than `2 ^ 64` outputs when the plan's witness is non-empty, at most 1002 items, each of which fits, on every such spend |
  | `assemble_spendPlan` | the same for the plan of a spend through leaf `i` of a tree: it suffices that the leaf is ready on every such spend |
-/

namespace PqChain.Know

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
  PqChain.Script PqChain.Tx

/-! ## Proofs -/

/-- Every merkle path of a tree has at most the tree's depth hashes, each of
32 bytes. -/
theorem paths_bound {α : Type} (key : α → UInt8 × List UInt8) :
    ∀ (t : TapTree α), ∀ p ∈ t.paths key, p.2.length ≤ t.depth ∧ ∀ h ∈ p.2, h.length = 32
  | .leaf a => by simp [TapTree.paths]
  | .branch l r => by
    intro p hp
    simp only [TapTree.paths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨hl, hh⟩ := paths_bound key l q hq
      refine ⟨by simp [TapTree.depth]; omega, ?_⟩
      intro h hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hh h hm
      · exact TapTree.root_length _ _
    · obtain ⟨hl, hh⟩ := paths_bound key r q hq
      refine ⟨by simp [TapTree.depth]; omega, ?_⟩
      intro h hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hh h hm
      · exact TapTree.root_length _ _

/-- The bytes of a list of 32-byte hashes are 32 bytes for each. -/
theorem flatten_length_32 : ∀ {hs : List (List UInt8)}, (∀ h ∈ hs, h.length = 32) →
    hs.flatten.length = 32 * hs.length
  | [], _ => rfl
  | h :: hs, hh => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [hh h (List.mem_cons_self ..), flatten_length_32 fun x hx => hh x (List.mem_cons_of_mem _ hx)]
    ring

/-- **Every proof of a tree of depth at most 128 fits a witness count**: it
is a leaf-version byte and at most 128 hashes of 32 bytes. -/
theorem proof_short {d : Output} {rule : Rule} {l : Leaf} {proof : List UInt8}
    (h : (l, proof) ∈ d.proofs rule) (hd : d.tree.depth ≤ 128) : Short proof := by
  simp only [Output.proofs, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨p, hp, -, rfl⟩ := h
  obtain ⟨hl, hh⟩ := paths_bound (Output.leafKey rule) d.tree p hp
  show _ < _
  simp only [MerkleProof.encode, List.length_cons, flatten_length_32 hh]
  omega

/-! ## The assembler with one input -/

/-- **The spend a one-input builder signs**: input 0 of a transaction whose
version, lock time, input and outputs are the builder's, spending the
plan's output. The assembler asks the plan's witness on such a spend, and
every property a signature hash or a lock-time check reads is fixed by
it. -/
def OneSpend (version lockTime : UInt32) (p : InputPlan) (outputs : List TxOut)
    (ctx : SpendContext) : Prop :=
  ctx.spentOutputs = [p.spent] ∧ ctx.index = 0 ∧ ctx.tx.body.version = version ∧
    ctx.tx.body.lockTime = lockTime ∧ ctx.tx.body.inputs.val = [p.txIn] ∧
    ctx.tx.body.outputs.val = outputs

/-- A witness an input can carry: not empty, at most 1002 items, and every
item fits a count. -/
def Carriable (w : List (List UInt8)) : Prop :=
  w ≠ [] ∧ w.length ≤ 1002 ∧ ∀ x ∈ w, Short x

/-- **The assembler returns a transaction** for one plan and fewer than
`2 ^ 64` outputs when the plan's witness, on every spend the builder signs,
is one the input can carry. -/
theorem assemble_one {version lockTime : UInt32} {p : InputPlan} {outputs : List TxOut}
    (hout : outputs.length < 2 ^ 64)
    (hw : ∀ ctx, OneSpend version lockTime p outputs ctx →
      ∃ w, p.witness ctx = some w ∧ Carriable w) :
    ∃ t, assemble version lockTime [p] outputs = some t := by
  let body : TxBody := ⟨version, ⟨[p.txIn], by simp⟩, ⟨outputs, hout⟩, lockTime⟩
  have hb : unsignedBody version lockTime [p] outputs = some body := by
    simp only [unsignedBody, List.map_cons, List.map_nil, CountedList.ofList?_eq_some hout,
      CountedList.ofList?_eq_some (show [p.txIn].length < 2 ^ 64 by simp)]
    rfl
  have hne : body.inputs.val ≠ [] := by simp [body]
  obtain ⟨w, hwit, hwne, hlen, hshort⟩ :=
    hw ⟨[p.spent], 0, Tx.legacy body hne⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfit : w.length < 2 ^ 64 ∧ ∀ e ∈ w, e.length < 2 ^ 64 := ⟨by omega, hshort⟩
  have hws : toWitnessStack w =
      some ⟨w.attach.map fun e => ⟨e.1, hfit.2 _ e.2⟩, by simpa using hfit.1⟩ := by
    unfold toWitnessStack
    rw [dite_eq_left_of_eq_true (eq_true hfit)]
  unfold assemble
  simp only [hb, Option.bind_eq_bind, Option.bind_some, Tx.legacy?_eq_some hne,
    collectWitnesses, List.map_cons, List.map_nil, hwit, hws, Option.pure_def]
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

/-- **A spend through leaf `i` of a tree is assembled** when the leaf there
is not a disabled ECC leaf, its script fits a count, the tree is within the
proof depth, and the leaf is ready on every spend the builder signs. -/
theorem assemble_spendPlan {rule : Rule} {d : Output} {i : Nat} {prevout : OutPoint}
    {sequence : UInt32} {value : UInt64} {material : Mat} {version lockTime : UInt32}
    {outputs : List TxOut} {l : Leaf} {proof : List UInt8} (hout : outputs.length < 2 ^ 64)
    (hdepth : d.tree.depth ≤ 128) (hget : (d.proofs rule)[i]? = some (l, proof))
    (hen : ¬ (l.kind = .ecc ∧ rule.eccDisabled = true)) (hscript : Short l.script)
    (hr : ∀ ctx, OneSpend version lockTime (spendPlan rule d i prevout sequence value material)
      outputs ctx → Ready l (Output.leafEnv rule ctx l) (material ctx l)) :
    ∃ t, assemble version lockTime [spendPlan rule d i prevout sequence value material]
      outputs = some t := by
  refine assemble_one hout fun ctx hctx => ?_
  obtain ⟨w, hw, hroom, hfit⟩ := hr ctx hctx
  have hwit : leafWitness rule d i material ctx = some (Output.witness w l proof) := by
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

end PqChain.Know
