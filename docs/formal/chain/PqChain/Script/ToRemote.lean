import PqChain.Script.Spend

/-!
  # `to_remote`, and every output with the same tree

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  Document 3, section 4.2, rule CT7. The tree has two leaves at depth 1:

  * `to_remote_ecc`, ECC: `<remotepubkey> OP_CHECKSIG`.
  * `to_remote_hybrid`, PQC:
    `<remotepubkey> OP_CHECKSIGVERIFY <remote_pq_payment_key> OP_CHECKSIG`.

  The output of the PTLC-claim transaction is the remote node's `to_remote`
  tree (document 4, rule PT12), and the size tables take a wallet output to
  be the same tree (appendix A, section 3), so the tree is stated for any
  `PaymentKeys`.

  Checked claims:
  * `ecc_script_length`, `hybrid_script_length`: 68 and 118 bytes for every
    choice of keys, the figures of appendix A.
  * `spend_iff`: who can spend, under `Output.Binding`.
  * `disabled_spend_iff`: with ECC leaves disabled only the hybrid spend
    remains.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq

namespace PaymentKeys

variable (p : PaymentKeys)

/-- `to_remote_ecc`. -/
def ecc : Pq.Leaf := ⟨.ecc, [], p.key.check⟩

/-- `to_remote_hybrid`. -/
def hybrid : Pq.Leaf := ⟨.pqc, [p.key.verify], p.pqKey.check⟩

/-- The `to_remote` tree: the two leaves under one branch (CT7). -/
def output : Pq.Output := ⟨.branch (.leaf p.ecc) (.leaf p.hybrid)⟩

/-- `to_remote_ecc` is 68 bytes. -/
theorem ecc_script_length : p.ecc.script.length = 68 := by
  simp [ecc, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.p521, Tail.sig,
    encodeTokens_length, pushToken, sigToken, p.key.2]

/-- `to_remote_hybrid` is 118 bytes. -/
theorem hybrid_script_length : p.hybrid.script.length = 118 := by
  simp [hybrid, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.shrincs, Tail.sig, Frag.p521,
    Frag.sigVerify, encodeTokens_length, pushToken, sigToken, p.key.2, p.pqKey.2]

/-- `to_remote_ecc` accepts exactly one item signed for the payment key. -/
theorem ecc_eval {env : Env} {w : List (List UInt8)} :
    p.ecc.Eval env w ↔ ∃ sig, w = [sig] ∧ Signed env sig p.key.1 :=
  Leaf.eval_signed_nil

/-- `to_remote_hybrid` accepts exactly two items, from the top: one signed
for the payment key and one for the post-quantum payment key. -/
theorem hybrid_eval {env : Env} {w : List (List UInt8)} :
    p.hybrid.Eval env w ↔
      ∃ s0 s1, w = [s0, s1] ∧ Signed env s0 p.key.1 ∧ Signed env s1 p.pqKey.1 := by
  constructor
  · intro h
    obtain ⟨s0, wr, rfl, h0, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨s1, rfl, h1⟩ := Leaf.eval_signed_nil.mp h
    exact ⟨s0, s1, rfl, h0, h1⟩
  · rintro ⟨s0, s1, rfl, h0, h1⟩
    exact Leaf.eval_signed_cons.mpr ⟨s0, _, rfl, h0, Leaf.eval_signed_nil.mpr ⟨s1, rfl, h1⟩⟩

/-- The tree is within the proof depth of the base layer. -/
theorem output_depth : p.output.tree.depth ≤ 128 := by
  simp [output, TapTree.depth]

/-- **Who can spend `to_remote`.** Under the output's binding hypothesis the
base-layer rule accepts a witness for the root exactly in two cases, each
the items below followed by that leaf's script and proof:

1. ECC leaves enabled, `to_remote_ecc`: `<remote_sig>`.
2. `to_remote_hybrid`: `<remote_pq_payment_sig> <remote_sig>`. -/
theorem spend_iff (rule : Rule) (hbind : p.output.Binding rule) {flags : Flags}
    (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (p.output.root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ ∃ sig,
        Via rule p.output wit p.ecc [sig] ∧
        Signed (Output.leafEnv rule ctx p.ecc) sig p.key.1) ∨
      ∃ pqSig sig,
        Via rule p.output wit p.hybrid [pqSig, sig] ∧
        Signed (Output.leafEnv rule ctx p.hybrid) sig p.key.1 ∧
        Signed (Output.leafEnv rule ctx p.hybrid) pqSig p.pqKey.1 := by
  constructor
  · intro h
    obtain ⟨l, hl, hen, stack, hev, hvia⟩ :=
      via_of_verifyOutput _ p.output_depth hbind hact ctx h
    simp only [Output.leaves, output, TapTree.leaves, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · obtain ⟨sig, rfl, h0⟩ := p.ecc_eval.mp hev
      exact .inl ⟨by simpa [ecc] using hen, sig, hvia, h0⟩
    · obtain ⟨s0, s1, rfl, h0, h1⟩ := p.hybrid_eval.mp hev
      exact .inr ⟨s1, s0, hvia, h0, h1⟩
  · rintro (⟨hen, sig, hvia, h0⟩ | ⟨s1, s0, hvia, h0, h1⟩)
    · exact verifyOutput_of_via _ p.output_depth hact ctx hvia (by simp [hen])
        (by simp [Pq.Leaf.peak, bodyPeak, ecc, Tail.p521, Tail.sig])
        (p.ecc_eval.mpr ⟨sig, rfl, h0⟩)
    · exact verifyOutput_of_via _ p.output_depth hact ctx hvia (by simp [hybrid])
        (by simp [Pq.Leaf.peak, bodyPeak, hybrid, Tail.shrincs, Tail.sig, Frag.p521,
          Frag.sigVerify])
        (p.hybrid_eval.mpr ⟨s0, s1, rfl, h0, h1⟩)

/-- **`to_remote` with ECC leaves disabled.** Only the hybrid spend remains:
the rule accepts exactly `<remote_pq_payment_sig> <remote_sig>` with
`to_remote_hybrid`'s script and proof. -/
theorem disabled_spend_iff (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : p.output.Binding rule) {flags : Flags} (hact : Active rule flags)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (p.output.root rule) = .ok () ↔
      ∃ pqSig sig,
        Via rule p.output wit p.hybrid [pqSig, sig] ∧
        Signed (Output.leafEnv rule ctx p.hybrid) sig p.key.1 ∧
        Signed (Output.leafEnv rule ctx p.hybrid) pqSig p.pqKey.1 := by
  rw [p.spend_iff rule hbind hact ctx wit]
  simp [hdis]

end PaymentKeys

end PqChain.Script
