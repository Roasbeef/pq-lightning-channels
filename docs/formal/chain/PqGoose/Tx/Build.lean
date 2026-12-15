import PqGoose.Tx.TreeAssume
/-!
  # pqtx's output and plan builders
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions]

/-- `TxOutFor(r, tree, value)` returns a Go output that holds `txOut rule d
value`, the output of rule BL1 that pays `value` to the tree's root. -/
theorem wpTxOutFor (P : IProp GF) (rv : pqscript.Rule) (tv : pqscript.Tree)
    (rule : BtcLean.Script.Pq.Rule) (d : LeanScript.Pq.Output)
    (H : TreeAssume GF P tv rv rule d) (value : w64) :
    {{ P }}
      (App (App (App (Val #(functions pqtx.TxOutFor [])) (Val #rv)) (Val #tv)) (Val #value))
    {{ (g : pqtx.TxOut), RET #g; TxOutRep g (_root_.PqChain.Tx.txOut rule d ⟨value⟩) }} := by
  wp_start as HP
  wp_auto
  rw [method_unfold]
  wp_auto
  have hs := H.scriptPubKey
  unfold ScriptPubKeySpec at hs
  wp_apply hs $$ [HP] as %s #Hs
  · iexact HP
  try wp_auto
  iapply HΦ
  iunfold TxOutRep
  isplitr
  · ipureintro; rfl
  · iExactEq Hs
    rfl

/-- `SpendPlan(r, tree, i, prevOut, sequence, value, m)` returns the plan
whose outpoint and sequence are the arguments, whose spent output holds
`txOut rule d value`, and whose witnesser is the `LeafSpend` of the rule,
the tree, the leaf index and the material. -/
theorem wpSpendPlan (P : IProp GF) (rv : pqscript.Rule) (tv : pqscript.Tree)
    (rule : BtcLean.Script.Pq.Rule) (d : LeanScript.Pq.Output)
    (H : TreeAssume GF P tv rv rule d) (i : w64) (prevOut : pqtx.OutPoint) (sequence : w32)
    (value : w64) (m : pqtx.Material) :
    {{ P }}
      (App (App (App (App (App (App (App (Val #(functions pqtx.SpendPlan [])) (Val #rv)) (Val #tv))
        (Val #i)) (Val #prevOut)) (Val #sequence)) (Val #value)) (Val #m))
    {{ (g : pqtx.InputPlan), RET #g;
        ⌜g.PrevOut' = prevOut ∧ g.Sequence' = sequence ∧
          g.Witnesser' = interface.mkOk pqtx.LeafSpend.ty #(pqtx.LeafSpend.mk rv tv i m)⌝ ∗
        TxOutRep g.Spent' (_root_.PqChain.Tx.txOut rule d ⟨value⟩) }} := by
  wp_start as HP
  wp_auto
  wp_apply (wpTxOutFor P rv tv rule d H value) $$ [HP] as %o #Ho
  · iexact HP
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl⟩
  · iexact Ho

end

end PqGoose
end Perennial
