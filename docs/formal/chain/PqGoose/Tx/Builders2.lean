import PqGoose.Tx.Join
import PqGoose.Tx.Commit
/-!
  # pqtx's anchor builders

  `AnchorOut`, `AnchorPlan` and the witnesser `AnchorSpend` against
  `PqChain.Tx.anchorOut`, `anchorPlan` and the empty witness of the anchor's
  plan (CT9). Go keeps the anchor's script in the package variable
  `AnchorScript`, which the package's initialisation sets; the theorems take
  the variable and the bytes it holds as a resource, `AnchorRes`.
-/

namespace Perennial
namespace PqGoose
namespace Builders2

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions]

/-- The package variable `AnchorScript` holds a slice whose bytes are the
pay-to-anchor script `OP_1 <0x4e73>`, read-only. -/
noncomputable def AnchorRes : IProp GF :=
  iprop(∃ s : GoSlice, globalAddr pqtx.AnchorScript ↦□ s ∗
    s ↦*□ ofU8 _root_.PqChain.Tx.anchorScript.code.1)

instance AnchorRes_persistent : Persistent (AnchorRes (GF := GF)) := by
  unfold AnchorRes; infer_instance

/-- `AnchorOut(value)` returns the Lean anchor output of the value (CT9). -/
theorem wpAnchorOut (value : w64) :
    {{ (AnchorRes : IProp GF) }}
      (App (Val #(functions pqtx.AnchorOut [])) (Val #value))
    {{ (g : pqtx.TxOut), RET #g; TxOutRep g (_root_.PqChain.Tx.anchorOut ⟨value⟩) }} := by
  wp_start as #HA
  iunfold AnchorRes at HA
  icases HA with ⟨%s, #Hg, #Hs⟩
  wp_auto
  iapply HΦ
  iunfold TxOutRep
  isplitr
  · ipureintro; rfl
  · iExactEq Hs
    rfl

/-- The Go witnesser of an anchor's plan. -/
noncomputable def anchorWitnesser : GoInterface :=
  interface.mkOk pqtx.AnchorSpend.ty #(pqtx.AnchorSpend.mk)

/-- `AnchorPlan(prevOut, sequence, value)` returns the plan whose outpoint
and sequence are the arguments, whose spent output is the Lean anchor
output, and whose witnesser is `AnchorSpend` (CT9). -/
theorem wpAnchorPlan (prevOut : pqtx.OutPoint) (sequence : w32) (value : w64) :
    {{ (AnchorRes : IProp GF) }}
      (App (App (App (Val #(functions pqtx.AnchorPlan [])) (Val #prevOut)) (Val #sequence))
        (Val #value))
    {{ (g : pqtx.InputPlan), RET #g;
        ⌜g.PrevOut' = prevOut ∧ g.Sequence' = sequence ∧ g.Witnesser' = anchorWitnesser⌝ ∗
        TxOutRep g.Spent' (_root_.PqChain.Tx.anchorOut ⟨value⟩) }} := by
  wp_start as #HA
  wp_auto
  wp_apply (wpAnchorOut value) $$ [] as %o #Ho
  · iexact HA
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl⟩
  · iexact Ho

/-- The plan `AnchorPlan` returns holds `PqChain.Tx.anchorPlan`. -/
theorem wpAnchorPlanRep (prevOut : pqtx.OutPoint) (o : BtcLean.OutPoint)
    (ho : OutPointRep prevOut o) (sequence : w32) (value : w64) :
    {{ (AnchorRes : IProp GF) }}
      (App (App (App (Val #(functions pqtx.AnchorPlan [])) (Val #prevOut)) (Val #sequence))
        (Val #value))
    {{ (g : pqtx.InputPlan), RET #g; ⌜g.Witnesser' = anchorWitnesser⌝ ∗
        PlanRep g (_root_.PqChain.Tx.anchorPlan o ⟨sequence⟩ ⟨value⟩) }} := by
  wp_start_folded as #HA
  wp_apply (wpAnchorPlan prevOut sequence value) $$ [] as %g ⟨%hg, #Hg⟩
  · iexact HA
  obtain ⟨h1, h2, h3⟩ := hg
  iapply HΦ
  isplitr
  · ipureintro; exact h3
  iunfold PlanRep
  isplitr
  · ipureintro
    exact ⟨h1 ▸ ho, h2⟩
  · iExactEq Hg
    rfl

/-- `AnchorSpend` holds the witness producer of `PqChain.Tx.anchorPlan`: its
`Witness` returns an empty stack and the nil error on any spend. -/
theorem anchorWitnesser_spec (R : IProp GF) (prevout : BtcLean.OutPoint) (sequence : UInt32)
    (value : UInt64) :
    WitnesserSpec GF R anchorWitnesser
      (_root_.PqChain.Tx.anchorPlan prevout sequence value).witness := by
  refine ⟨⟨pqtx.AnchorSpend.ty, #(pqtx.AnchorSpend.mk)⟩, rfl, fun cv ctx => ?_⟩
  wp_start as -
  wp_auto
  iapply HΦ
  unfold WitnessOut
  simp only [_root_.PqChain.Tx.anchorPlan]
  isplitr
  · ipureintro; first | rfl | trivial
  iexists ⟨[], by decide⟩
  isplitr
  · ipureintro; rfl
  iunfold WitRep
  iexists []
  isplitr
  · iapply ownSlice_nil
  isplitr
  · ipureintro; rfl
  · rw [List.zip_nil_left]
    iapply BigSepL.bigSepL_nil.2; itrivial

/-! ## An entry's tree -/

/-- A Go entry's direction, amount and expiry are a Lean entry's. -/
def EntryFields (g : pqtx.Entry) (e : _root_.PqChain.Tx.Entry) : Prop :=
  g.Offered' = e.offered ∧ g.Amount' = e.amount.toBitVec ∧ g.Expiry'.n'.toNat = e.expiry.1

/-- A Go entry holds a Lean entry: its fields, and its lock as the payment
hash pointer, nil for a PTLC and read access to the hash for an HTLC. -/
noncomputable def EntryRep (g : pqtx.Entry) (e : _root_.PqChain.Tx.Entry) : IProp GF :=
  iprop(⌜EntryFields g e⌝ ∗
    match e.lock with
    | .point => iprop(⌜g.PaymentHash' = Loc.null⌝)
    | .hash h => iprop(∃ ph : GoArray w8 32, g.PaymentHash' ↦□ ph ∗ ⌜ph.arr = ofU8 h.1⌝))

instance EntryRep_persistent (g : pqtx.Entry) (e : _root_.PqChain.Tx.Entry) :
    Persistent (EntryRep (GF := GF) g e) := by
  unfold EntryRep
  cases e.lock <;> infer_instance

omit [pqtx.Assumptions] in
/-- An entry that holds a Lean entry has its fields. -/
theorem entryRep_fields (g : pqtx.Entry) (e : _root_.PqChain.Tx.Entry) :
    EntryRep (GF := GF) g e ⊢ ⌜EntryFields g e⌝ := by
  unfold EntryRep
  iintro ⟨%h, -⟩
  ipureintro; exact h

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions]
variable [pqtx.Assumptions]

/-- `e.Tree(k)` returns a tree that is the Lean entry's output tree,
`Entry.tree`: the offered or received HTLC or PTLC tree of the commitment
keys. -/
theorem wpEntryTree (kv : pqscript.CommitKeys) (k : _root_.PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) (g : pqtx.Entry) (e : _root_.PqChain.Tx.Entry) :
    {{ (EntryRep g e : IProp GF) }}
      (App (Val (g @!! pqtx.Entry.ty @!! go!"Tree")) (Val #kv))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv (e.tree k) }} := by
  wp_start as #He
  iunfold EntryRep at He
  icases He with ⟨%hf, Hl⟩
  obtain ⟨ho, -, hx⟩ := hf
  rcases e with ⟨off, lock, amt, exp⟩
  simp only at ho hx
  wp_auto
  rw [ho]
  cases lock with
  | point =>
    simp only
    icases Hl with %hp
    cases off with
    | true =>
      wp_auto
      rw [decide_eq_true hp]
      wp_auto
      rw [decide_eq_true hp]
      wp_auto
      rw [ho]
      wp_auto
      rw [method_unfold]
      wp_auto
      wp_apply (wpOfferedPtlcTreeRep kv k hk) as %tv #Htv
      try wp_auto
      iapply HΦ
      iExactEq Htv
      rfl
    | false =>
      wp_auto
      rw [decide_eq_true hp]
      wp_auto
      rw [ho]
      wp_auto
      rw [method_unfold]
      wp_auto
      wp_apply (wpReceivedPtlcTreeRep kv k hk g.Expiry' exp hx) as %tv #Htv
      try wp_auto
      iapply HΦ
      iExactEq Htv
      rfl
  | hash h =>
    simp only
    icases Hl with ⟨%ph, #Hph, %hph⟩
    ihave %hnn := typedPointsto_not_null (GF := GF) g.PaymentHash' ph DFrac.discard $$ Hph
    cases off with
    | true =>
      wp_auto
      rw [decide_eq_false hnn]
      wp_auto
      rw [method_unfold]
      wp_auto
      wp_apply (wpOfferedHtlcTreeRep kv k hk ph h hph) as %tv #Htv
      try wp_auto
      iapply HΦ
      iExactEq Htv
      rfl
    | false =>
      wp_auto
      rw [decide_eq_false hnn]
      wp_auto
      rw [method_unfold]
      wp_auto
      wp_apply (wpReceivedHtlcTreeRep kv k hk ph h hph g.Expiry' exp hx) as %tv #Htv
      try wp_auto
      iapply HΦ
      iExactEq Htv
      rfl

end

end Builders2
end PqGoose
end Perennial
