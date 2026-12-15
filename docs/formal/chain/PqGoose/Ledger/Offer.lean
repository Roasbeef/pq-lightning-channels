import PqGoose.Ledger.Table

/-!
  # Go `Ledger.offerOK` refines the Lean `offerOk`

  `wpOfferOK` is the Go triple of the bound on an offer: for an update `u`
  that party `p` appends to the updates of a turn, Go `Ledger.offerOK`
  returns the Lean model's `offerOk lim f p t us u`, where `t` is the table
  of the node's commitment, `f` the amounts and opening balances, and `lim`
  the limits. The other triples of this file are the pieces it calls:
  `covers`, the three sums over a table, `PerParty.Of`, `Funding.Init` and
  `Funding.Balance`. The reserve test reads only the balance, which is exact
  modulo 2^64, so the sums of paid and sent amounts may wrap.
-/

namespace Perennial
namespace PqGoose

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels
open _root_.PqChannels.Ledger

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [ledger.Assumptions] [maps.Assumptions]

/-- Go `covers(have, used, amt, keep)` is the test, on naturals, that
`used`, `amt` and `keep` together fit in `have`. Each subtraction it makes
is guarded by the test before it, so none wraps. -/
theorem wpCovers (hv used amt keep : w64) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val #(functions ledger.covers [])) (Val #hv)) (Val #used))
        (Val #amt)) (Val #keep))
    {{ RET #(decide (used.toNat + amt.toNat + keep.toNat ≤ hv.toNat)); True }} := by
  wp_start
  wp_auto
  have hu : ∀ x : w64, uint.Z x = (x.toNat : Int) := fun x => rfl
  wp_if_destruct
  · have hif1 := Hif
    have h1 : (hv - used).toNat = hv.toNat - used.toNat := by
      rw [hu, hu] at Hif; rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using Hif)]
    wp_if_destruct
    · have h2 : (hv - used - amt).toNat = hv.toNat - used.toNat - amt.toNat := by
        rw [hu, hu, h1] at Hif
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; omega), h1]
      try wp_auto
      have : decide (uint.Z keep ≤ uint.Z (hv - used - amt)) =
          decide (used.toNat + amt.toNat + keep.toNat ≤ hv.toNat) := by
        rw [hu, hu, h2]; rw [hu, hu] at hif1; rw [hu, hu, h1] at Hif
        apply decide_eq_decide.mpr; omega
      rw [this]
      iapply HΦ
      itrivial
    · have : ¬ (used.toNat + amt.toNat + keep.toNat ≤ hv.toNat) := by
        rw [hu, hu, h1] at Hif; omega
      rw [decide_eq_false this]
      iapply HΦ
      itrivial
  · have : ¬ (used.toNat + amt.toNat + keep.toNat ≤ hv.toNat) := by
      rw [hu, hu] at Hif; omega
    rw [decide_eq_false this]
    iapply HΦ
    itrivial


theorem lsum_congr (H H' : Nat → Status → Nat) (h : ∀ i s, H i s = H' i s) (c : Col) :
    lsum H c = lsum H' c := by
  unfold lsum; exact Finset.sum_congr rfl fun i _ => h i _

/-- Go `Table.paid` is `Funding.paid`, modulo 2^64. -/
theorem wpPaid (f : Funding) (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry) (t : Table)
    (hr : TableRel f gm t) (p : Party) :
    {{ ownTable GF tv gm }}
      (App (Val (tv @!! ledger.Table.ty @!! go!"paid")) (Val #(partyW p)))
    {{ RET #(BitVec.ofNat 64 (f.paid t p)); True }} := by
  wp_start as #Ht
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"sum")]
  wp_auto
  wp_apply (wpSum f tv gm t hr p false true) $$ Ht
  rw [paid_lsum, lsum_congr _ (fun i s => if sumPred false true s then f.amt ⟨p, i⟩ else 0)
    (fun i s => by cases s <;> rfl)]
  iapply HΦ; itrivial

/-- Go `Table.out` is `Funding.out`, modulo 2^64. -/
theorem wpOut (f : Funding) (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry) (t : Table)
    (hr : TableRel f gm t) (p : Party) :
    {{ ownTable GF tv gm }}
      (App (Val (tv @!! ledger.Table.ty @!! go!"out")) (Val #(partyW p)))
    {{ RET #(BitVec.ofNat 64 (f.out t p)); True }} := by
  wp_start as #Ht
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"sum")]
  wp_auto
  wp_apply (wpSum f tv gm t hr p true true) $$ Ht
  rw [out_lsum, lsum_congr _ (fun i s => if sumPred true true s then f.amt ⟨p, i⟩ else 0)
    (fun i s => by cases s <;> rfl)]
  iapply HΦ; itrivial

/-- Go `Table.locked` is `Funding.locked`, modulo 2^64. -/
theorem wpLocked (f : Funding) (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry)
    (t : Table) (hr : TableRel f gm t) (p : Party) :
    {{ ownTable GF tv gm }}
      (App (Val (tv @!! ledger.Table.ty @!! go!"locked")) (Val #(partyW p)))
    {{ RET #(BitVec.ofNat 64 (f.locked t p)); True }} := by
  wp_start as #Ht
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"sum")]
  wp_auto
  wp_apply (wpSum f tv gm t hr p true false) $$ Ht
  rw [locked_lsum, lsum_congr _ (fun i s => if sumPred true false s then f.amt ⟨p, i⟩ else 0)
    (fun i s => by cases s <;> rfl)]
  iapply HΦ; itrivial

/-- The Go value of one party's half of a `PerParty`. -/
def ofW (v : ledger.PerParty) : Party → w64
  | .local => v.Local'
  | .remote => v.Remote'

/-- Go `PerParty.Of`. -/
theorem wpOf (v : ledger.PerParty) (p : Party) :
    {{ (True : IProp GF) }}
      (App (Val (v @!! ledger.PerParty.ty @!! go!"Of")) (Val #(partyW p)))
    {{ RET #(ofW v p); True }} := by
  cases p
  · wp_start
    wp_auto
    simp only [ofW]
    iapply HΦ; itrivial
  · wp_start
    wp_auto
    simp only [ofW]
    iapply HΦ; itrivial

/-- The Go value of one party's opening balance. -/
def initW (v : ledger.Funding) : Party → w64
  | .local => v.InitLocal'
  | .remote => v.InitRemote'

/-- Go `Funding.Init`. -/
theorem wpInit (v : ledger.Funding) (p : Party) :
    {{ (True : IProp GF) }}
      (App (Val (v @!! ledger.Funding.ty @!! go!"Init")) (Val #(partyW p)))
    {{ RET #(initW v p); True }} := by
  cases p
  · wp_start
    wp_auto
    simp only [initW]
    iapply HΦ; itrivial
  · wp_start
    wp_auto
    simp only [initW]
    iapply HΦ; itrivial


/-- The Go limits `gl` are the Lean limits `lim`. -/
structure LimRel (lim : Limits) (gl : ledger.Limits) : Prop where
  reserve : ∀ p, (ofW gl.Reserve' p).toNat = lim.reserve p
  minimum : ∀ p, (ofW gl.Minimum' p).toNat = lim.minimum p
  maxAccepted : ∀ p, (ofW gl.MaxAccepted' p).toNat = lim.maxAccepted p
  maxInFlight : ∀ p, (ofW gl.MaxInFlight' p).toNat = lim.maxInFlight p

/-- The Go opening balances `gf` are those of the Lean amounts `f`. -/
def FundRel (f : Funding) (gf : ledger.Funding) : Prop := ∀ p, (initW gf p).toNat = f.init p

/-- The uint64 sum Go's `Funding.Balance` forms is the Lean balance modulo
2^64, however far the sums of paid and sent amounts have wrapped. -/
theorem balance_w64 (f : Funding) (gf : ledger.Funding) (hf : FundRel f gf) (t : Table)
    (p : Party) :
    initW gf p + BitVec.ofNat 64 (f.paid t p.other) - BitVec.ofNat 64 (f.out t p) =
      BitVec.ofInt 64 (f.balance t p) := by
  have hi : initW gf p = BitVec.ofNat 64 (f.init p) := by
    apply BitVec.eq_of_toNat_eq
    rw [hf p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hf p]; exact BitVec.isLt _)]
  rw [hi, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast (n := f.paid t p.other),
    ← BitVec.ofInt_natCast (n := f.out t p), ← BitVec.ofInt_add, BitVec.sub_eq_add_neg,
    ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  unfold Funding.balance
  congr 1; omega

/-- **Go `Funding.Balance` is `Funding.balance`, modulo 2^64.** The result
is exact when the true balance is in `[0, 2^64)`, even when `paid` and
`out` have wrapped. -/
theorem wpBalance (f : Funding) (fv : ledger.Funding) (hf : FundRel f fv) (tv : ledger.Table)
    (gm : GMap ledger.HtlcKey ledger.entry) (t : Table) (hr : TableRel f gm t) (p : Party) :
    {{ ownTable GF tv gm }}
      (App (App (Val (fv @!! ledger.Funding.ty @!! go!"Balance")) (Val #tv)) (Val #(partyW p)))
    {{ RET #(BitVec.ofInt 64 (f.balance t p)); True }} := by
  wp_start as #Ht
  wp_auto
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Funding.ty) (m := go!"Init")]
  wp_auto
  wp_apply (wpInit fv p)
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Party.ty) (m := go!"Other")]
  wp_auto
  wp_apply (wpOther p)
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"paid")]
  wp_auto
  wp_apply (wpPaid f tv gm t hr p.other) $$ Ht
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"out")]
  wp_auto
  wp_apply (wpOut f tv gm t hr p) $$ Ht
  try wp_auto
  rw [balance_w64 f fv hf t p]
  iapply HΦ; itrivial

/-- **Where the bounds of `wpOfferOK` come from.** If both balances of a
table are not negative, which `ainv_reachableA` proves of the tables of
every reachable state, the tables in the middle of a turn included, and the opening balances add up to less than 2^64,
then each balance and what each party has locked in live HTLCs are below
2^64, by conservation. -/
theorem fit_of_nonneg (f : Funding) (t : Table) (hn : NonNeg f t)
    (hcap : f.initLocal + f.initRemote < 2 ^ 64) (p : Party) :
    f.balance t p < 2 ^ 64 ∧ f.locked t p < 2 ^ 64 := by
  have hc := conservation f t
  have h0 := hn .local
  have h1 := hn .remote
  unfold Funding.pending at hc
  cases p <;> constructor <;> push_cast at hc ⊢ <;> omega

/-- **Go `Ledger.offerOK` is the Lean `offerOk`.** For an add, `hfit` asks
that, in the table before it, the sender's balance be in `[0, 2^64)`, where
Go's uint64 `Funding.Balance` is exact, and that what the sender has locked
in live HTLCs and their number each fit in a uint64. The sums `paid` and
`out` that the balance is made of may wrap. -/
theorem wpOfferOK (lim : Limits) (f : Funding) (lv : ledger.Ledger)
    (gm : GMap ledger.HtlcKey ledger.entry) (t : Table) (p : Party) (sl : GoSlice) (dq : DFrac)
    (gus : List ledger.Update) (us : List Update) (gu : ledger.Update) (u : Update)
    (hr : TableRel f gm t) (hlim : LimRel lim lv.limits') (hf : FundRel f lv.funding')
    (hus : List.Forall₂ (UpdRel f p) gus us) (hrem : RemOk p t us) (hu : UpdRel f p gu u)
    (hfresh : u.kind = .add → (t.apply p us).status ⟨p, u.id⟩ = .absent)
    (hfit : u.kind = .add → 0 ≤ f.balance (t.apply p us) p ∧
      f.balance (t.apply p us) p < 2 ^ 64 ∧ f.locked (t.apply p us) p < 2 ^ 64 ∧
      (t.apply p us).liveCount p < 2 ^ 64) :
    {{ ownTable GF lv.local'.Table' gm ∗ sl ↦*{dq} gus }}
      (App (App (App (Val (lv @!! ledger.Ledger.ty @!! go!"offerOK")) (Val #(partyW p)))
        (Val #sl)) (Val #gu))
    {{ RET #(offerOk lim f p t us u); sl ↦*{dq} gus }} := by
  wp_start as ⟨#Ht, Hs⟩
  wp_auto
  obtain ⟨hk, hid, hidlt, hadd⟩ := hu
  by_cases hka : u.kind = .add
  swap
  · have hne : gu.Kind' ≠ W8 1 := by
      rw [hk]; cases hkk : u.kind
      · exact absurd hkk hka
      all_goals simp [kindW]
    rw [decide_eq_false hne]
    wp_auto
    have hok : offerOk lim f p t us u = true := by
      unfold offerOk; simp [hka]
    rw [hok]
    iapply HΦ
    iexact Hs
  rw [decide_eq_true (by rw [hk, hka]; rfl)]
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"apply")]
  wp_auto
  wp_apply (wpApply f _ gm t p sl dq gus us hr hus hrem) $$ [Ht Hs] as %tv' %gm' ⟨#Ht', Hs, %Hr'⟩
  · iframe; iexact Ht
  obtain ⟨hl, ha, halt⟩ := hadd hka
  obtain ⟨hfit1, hfit2, hfitL, hfit3⟩ := hfit hka
  have hok := offerOk_add lim f p t us u hka (hfresh hka)
  generalize t.apply p us = T at Hr' hfit1 hfit2 hfitL hfit3 hok
  generalize f.amt ⟨p, u.id⟩ = a at ha halt hok
  rw [ha]
  have hu64 : ∀ x : w64, uint.Z x = (x.toNat : Int) := fun x => rfl
  have hofa : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt halt
  wp_if_destruct
  · have h0 : a = 0 := by
      have := congrArg BitVec.toNat (of_decide_eq_true Hif.symm)
      rw [hofa] at this; simpa using this
    try wp_auto
    rw [hok, h0]
    simp only [Nat.lt_irrefl, decide_false, Bool.false_and]
    iapply HΦ; iexact Hs
  have ha0 : a ≠ 0 := by
    intro h0; apply Hif; rw [h0]; rfl
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.PerParty.ty) (m := go!"Of")]
  wp_auto
  wp_apply (wpOf lv.limits'.Minimum' p)
  rw [ha]
  have hmin := hlim.minimum p
  wp_if_destruct
  · have h1 : a < lim.minimum p := by
      have := of_decide_eq_true Hif.symm
      rw [hu64, hu64, hofa, hmin] at this; omega
    try wp_auto
    rw [hok]
    simp only [decide_eq_false (Nat.not_le.mpr h1), Bool.and_false, Bool.false_and]
    iapply HΦ; iexact Hs
  have h1 : lim.minimum p ≤ a := by
    have : ¬ (uint.Z (BitVec.ofNat 64 a) < uint.Z (ofW lv.limits'.Minimum' p)) := by
      intro h; apply Hif; rw [decide_eq_true h]
    rw [hu64, hu64, hofa, hmin] at this; omega
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Funding.ty) (m := go!"Balance")]
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"liveCount")]
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"locked")]
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.PerParty.ty) (m := go!"Of")]
  wp_auto
  wp_apply (wpBalance f lv.funding' hf tv' gm' T Hr' p) $$ Ht'
  rw [ha]
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.PerParty.ty) (m := go!"Of")]
  wp_auto
  wp_apply (wpOf lv.limits'.Reserve' p)
  wp_apply wpCovers
  have hbal : (BitVec.ofInt 64 (f.balance T p)).toNat = (f.balance T p).toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hfit1 (by simpa using hfit2)]
  have hres : 0 + a + lim.reserve p ≤ (f.balance T p).toNat ↔
      f.out T p + a + lim.reserve p ≤ f.init p + f.paid T p.other := by
    have := hfit1; unfold Funding.balance at this ⊢; omega
  rw [hbal, hofa, hlim.reserve p]
  wp_if_destruct
  · have h2 : ¬ (f.out T p + a + lim.reserve p ≤ f.init p + f.paid T p.other) := by
      intro h; rw [decide_eq_true (hres.mpr h)] at Hif; exact absurd Hif (by decide)
    try wp_auto
    rw [hok]
    simp only [decide_eq_false h2, Bool.and_false, Bool.false_and]
    iapply HΦ; iexact Hs
  have h2 : f.out T p + a + lim.reserve p ≤ f.init p + f.paid T p.other := by
    by_contra h; apply Hif; rw [decide_eq_false (fun h' => h (hres.mp h'))]; rfl
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"liveCount")]
  wp_auto
  wp_apply (wpLiveCount f tv' gm' T Hr' p) $$ Ht'
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.PerParty.ty) (m := go!"Of")]
  wp_auto
  wp_apply (wpOf lv.limits'.MaxAccepted' p)
  rw [← liveCount_lsum]
  have hlive : (BitVec.ofNat 64 (T.liveCount p)).toNat = T.liveCount p := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfit3
  rw [hu64, hu64, hlive, hlim.maxAccepted p]
  wp_if_destruct
  · have h3 : ¬ (T.liveCount p + 1 ≤ lim.maxAccepted p) := by
      have := of_decide_eq_true Hif.symm; omega
    try wp_auto
    rw [hok]
    simp only [decide_eq_false h3, Bool.and_false, Bool.false_and]
    iapply HΦ; iexact Hs
  have h3 : T.liveCount p + 1 ≤ lim.maxAccepted p := by
    have : ¬ ((lim.maxAccepted p : Int) ≤ (T.liveCount p : Int)) := by
      intro h; apply Hif; rw [decide_eq_true h]
    omega
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.PerParty.ty) (m := go!"Of")]
  wp_auto
  wp_apply (wpOf lv.limits'.MaxInFlight' p)
  try rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"locked")]
  wp_auto
  wp_apply (wpLocked f tv' gm' T Hr' p) $$ Ht'
  rw [ha]
  wp_apply wpCovers
  have hlk : (BitVec.ofNat 64 (f.locked T p)).toNat = f.locked T p := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfitL
  rw [hlk, hofa, hlim.maxInFlight p]
  wp_if_destruct
  · have h4 : ¬ (f.locked T p + a ≤ lim.maxInFlight p) := by
      intro h; rw [decide_eq_true (by omega : f.locked T p + a + 0 ≤ lim.maxInFlight p)] at Hif
      exact absurd Hif (by decide)
    try wp_auto
    rw [hok]
    simp only [decide_eq_false h4, Bool.and_false]
    iapply HΦ; iexact Hs
  have h4 : f.locked T p + a ≤ lim.maxInFlight p := by
    by_contra h
    apply Hif; rw [decide_eq_false (by omega : ¬ (f.locked T p + a + 0 ≤ lim.maxInFlight p))]; rfl
  try wp_auto
  rw [hok]
  simp only [decide_eq_true (Nat.pos_of_ne_zero ha0), decide_eq_true h1, decide_eq_true h2,
    decide_eq_true h3, decide_eq_true h4, Bool.and_self]
  iapply HΦ; iexact Hs


/-- **`wpOfferOK` for a valid turn.** Where the ledger calls `offerOK`, the
turn's updates passed their checks (`Valid`), the new update passed its own
(`OkUpd`), and the base table is clean; `RemOk` and the freshness of the
add follow. What remains a precondition, for an add, is `hfit` of
`wpOfferOK`: in the table before the add, the sender's balance is in
`[0, 2^64)`, and what it has locked in live HTLCs and their number fit in a
uint64. Non-negativity of this table, in the middle of a turn, is the turn
clause of `AInv`, which `ainv_reachableA` proves of the model's
reachable states. The upper bounds on the balance and on what is locked
follow from both balances being not negative and the opening balances
fitting in a uint64 (`fit_of_nonneg`). None of these follows from the
hypotheses here, which speak of one turn and not of reachability, so they
stay named. The sums of paid and sent amounts may wrap: Go reads them only
through `Funding.Balance`. -/
theorem wpOfferOK_valid (lim : Limits) (f : Funding) (lv : ledger.Ledger)
    (gm : GMap ledger.HtlcKey ledger.entry) (t : Table) (p : Party) (sl : GoSlice) (dq : DFrac)
    (gus : List ledger.Update) (us : List Update) (gu : ledger.Update) (u : Update)
    (hr : TableRel f gm t) (hlim : LimRel lim lv.limits') (hf : FundRel f lv.funding')
    (hus : List.Forall₂ (UpdRel f p) gus us) (hu : UpdRel f p gu u)
    (hc : t.Clean) (hv : Valid p t us) (hok : OkUpd p t us u)
    (hfit : u.kind = .add → 0 ≤ f.balance (t.apply p us) p ∧
      f.balance (t.apply p us) p < 2 ^ 64 ∧ f.locked (t.apply p us) p < 2 ^ 64 ∧
      (t.apply p us).liveCount p < 2 ^ 64) :
    {{ ownTable GF lv.local'.Table' gm ∗ sl ↦*{dq} gus }}
      (App (App (App (Val (lv @!! ledger.Ledger.ty @!! go!"offerOK")) (Val #(partyW p)))
        (Val #sl)) (Val #gu))
    {{ RET #(offerOk lim f p t us u); sl ↦*{dq} gus }} :=
  wpOfferOK lim f lv gm t p sl dq gus us gu u hr hlim hf hus (remOk_of_valid hc hv) hu
    (fun hk => fresh_of_okUpd hc hv hok hk) hfit

end
end PqGoose
end Perennial
