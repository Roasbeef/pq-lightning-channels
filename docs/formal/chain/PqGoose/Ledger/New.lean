import PqGoose.Ledger.Rel

/-!
# Go `ledger.New`, the witness of `LedgerRel`

A new Go ledger is related to the Lean model's `Ledger.new`: both
commitments are at height 0 with a nil map, which is the empty table, and the
turn is `HoldIdle` or `WaitIdle` by the node id order. This shows that
`LedgerRel` is satisfiable, as `TableRel.empty` does for the table
relation. The limits and opening balances are any Go values: `limOf` and
`fundOf` read the Lean ones off them.
-/

namespace Perennial
namespace PqGoose

set_option linter.unusedSectionVars false

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels
open _root_.PqChannels.Ledger

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [ledger.Assumptions] [maps.Assumptions]

/-- The Lean limits that the Go limits `gl` hold. -/
def limOf (gl : ledger.Limits) : Limits where
  reserve p := (ofW gl.Reserve' p).toNat
  minimum p := (ofW gl.Minimum' p).toNat
  maxAccepted p := (ofW gl.MaxAccepted' p).toNat
  maxInFlight p := (ofW gl.MaxInFlight' p).toNat

/-- Any Go limits are related to the Lean limits read off them. -/
theorem LimRel.of (gl : ledger.Limits) : LimRel (limOf gl) gl :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The Lean amounts with the opening balances that the Go funding `gf`
holds and the HTLC amounts `amt`. -/
def fundOf (gf : ledger.Funding) (amt : HtlcKey → Nat) : Funding where
  amt := amt
  initLocal := (initW gf .local).toNat
  initRemote := (initW gf .remote).toNat

/-- Any Go opening balances are related to the Lean ones read off them. -/
theorem FundRel.of (gf : ledger.Funding) (amt : HtlcKey → Nat) : FundRel (fundOf gf amt) gf := by
  intro p; cases p <;> rfl


/-- **`LedgerRel` holds of a new ledger.** -/
theorem wpNew (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding) (lesser : Bool)
    (gf : ledger.Funding) (glim : ledger.Limits) (hlim : LimRel lim glim) (hf : FundRel f gf) :
    {{ (True : IProp GF) }}
      (App (App (App (Val #(functions ledger.New [])) (Val #lesser)) (Val #gf)) (Val #glim))
    {{ (gl : ledger.Ledger), RET #gl; LedgerRel GF enc lim f gl (Ledger.new lesser) }} := by
  wp_start
  wp_auto
  have hc : ∀ gc : ledger.Commitment, gc = zero_val ledger.Commitment →
      ⊢ CommitRel GF f gc ⟨0, Table.empty⟩ := by
    intro gc hgc
    subst hgc
    unfold CommitRel
    isplit
    · ipureintro; exact ⟨rfl, by simp⟩
    iexists ∅
    isplit
    · unfold ownTable; ileft; ipureintro; exact ⟨rfl, rfl⟩
    ipureintro; exact TableRel.empty f
  cases lesser
  · wp_auto
    iapply HΦ
    unfold LedgerRel
    simp only [Ledger.new, Bool.false_eq_true, ↓reduceIte, TurnRel]
    isplit
    · ipureintro; exact ⟨trivial, hlim, hf⟩
    isplit
    · iapply (hc _ rfl)
    isplit
    · iapply (hc _ rfl)
    ipureintro; trivial
  · wp_auto
    iapply HΦ
    unfold LedgerRel
    simp only [Ledger.new, ↓reduceIte, TurnRel]
    isplit
    · ipureintro; exact ⟨trivial, hlim, hf⟩
    isplit
    · iapply (hc _ rfl)
    isplit
    · iapply (hc _ rfl)
    ipureintro; trivial

end
end PqGoose
end Perennial
