import PqGoose.Ledger.Add
import Perennial.Proof.slices.Results

/-!
# Go `Ledger.removable`, `Fulfill` and `Fail`

The proofs here read a table's status at a key and search the turn's
updates for an earlier removal of the same id. `removable` is shared by the
holder's removals and the follower's received ones.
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

/-- Under the abstraction, the status Go reads at a key in range is the
Lean status. -/
theorem status_get {f : Funding} {gm : GMap ledger.HtlcKey ledger.entry} {t : Table}
    (hr : TableRel f gm t) (p : Party) (i : Nat) (hi : i < 2 ^ 64) :
    ((gm !! gkey p i).getD (zero_val ledger.entry)).status' = statusW (t.status ⟨p, i⟩) := by
  rw [hr.lookup p i hi]
  unfold entryOf
  split
  · rename_i h; rw [h]; rfl
  · rfl

theorem wpStatus (f : Funding) (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry)
    (t : Table) (hr : TableRel f gm t) (p : Party) (i : Nat) (hi : i < 2 ^ 64) :
    {{ ownTable GF tv gm }}
      (App (Val (tv @!! ledger.Table.ty @!! go!"Status")) (Val #(gkey p i)))
    {{ RET #(statusW (t.status ⟨p, i⟩)); True }} := by
  haveI : go.IntoValInj ledger.HtlcKey := htlcKey_intoValInj
  wp_start as Ht
  wp_auto
  unfold ownTable
  icases Ht with (⟨%hnil, %hgm⟩ | #Hm)
  · rw [hnil]
    wp_auto
    have h := status_get hr p i hi
    rw [hgm, GMap.lookup_empty, Option.getD_none] at h
    rw [← h]
    iapply HΦ
    ipureintro; trivial
  · wp_apply (wp_map_lookup1 (K := ledger.HtlcKey) (V := ledger.entry) _ _ _ gm (gkey p i)) $$ Hm as -
    try wp_auto
    rw [status_get hr p i hi]
    iapply HΦ
    ipureintro; trivial

/-- What the closure `removable` passes to `slices.ContainsFunc` answers
of a Go update: a removal of the id `i`. -/
def remPred (i : Nat) (gu : ledger.Update) : Bool :=
  gu.Kind' != W8 1 && gu.ID' == BitVec.ofNat 64 i

theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro he
      apply h
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp [h, this]

/-- Under the update relation, the Go search for an earlier removal of id
`i` answers as the Lean `removedIn`. -/
theorem any_remPred {f : Funding} {p : Party} {gus : List ledger.Update} {us : List Update}
    (h : List.Forall₂ (UpdRel f p) gus us) (i : Nat) (hi : i < 2 ^ 64) :
    gus.any (remPred i) = removedIn us i := by
  induction h with
  | nil => rfl
  | @cons gu u gus us hu _ ih =>
    obtain ⟨hk, hid, hlt, -⟩ := hu
    unfold removedIn at ih ⊢
    rw [List.any_cons, List.any_cons, ih]
    congr 1
    rw [remPred, hk, hid, ofNat_beq hlt hi]
    cases u.kind <;> rfl

theorem wpRemovable [slices.Assumptions] (f : Funding) (ev : Reason → GoInterface) (ea : GoInterface)
    (gl : ledger.Ledger) (l : Ledger) (q p : Party) (i : Nat) (sl : GoSlice)
    (gus : List ledger.Update) (us : List Update) (hi : i < 2 ^ 64)
    (hus : List.Forall₂ (UpdRel f p) gus us) :
    {{ CommitRel GF f gl.local' l.loc ∗ CommitRel GF f gl.remote' l.rem ∗ ErrVars GF ev ea ∗
        sl ↦*□ gus }}
      (App (App (Val (gl @!! ledger.Ledger.ty @!! go!"removable")) (Val #(gkey q i))) (Val #sl))
    {{ (ge : GoInterface), RET #ge;
        ⌜ge = match l.removable ⟨q, i⟩ us with
          | .ok () => interface.nil
          | .error r => ev r⌝ }} := by
  wp_start as ⟨#Hloc, #Hrem, #He, #Hs⟩
  unfold CommitRel
  icases Hloc with ⟨-, %gm, #Hown, %hr⟩
  icases Hrem with ⟨-, %gm', #Hown', %hr'⟩
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"Status")]
  wp_auto
  wp_apply (wpStatus f _ gm l.loc.table hr q i hi) $$ Hown
  unfold ErrVars
  icases He with ⟨-, #Hev, -⟩
  ihave #Hnr := Hev $$ %Reason.notRemovable
  rw [show ledger.ErrNotRemovable = reasonVar .notRemovable from rfl]
  wp_if_destruct
  · have hl : l.loc.table.status ⟨q, i⟩ = .live := statusW_inj Hif
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"Status")]
    wp_auto
    wp_apply (wpStatus f _ gm' l.rem.table hr' q i hi) $$ Hown'
    wp_if_destruct
    · have hl' : l.rem.table.status ⟨q, i⟩ = .live := statusW_inj Hif
      unfold gkey
      iStructNamed k
      ipersist ID
      wp_apply (slices.wp_ContainsFunc_pure (V := ledger.Update) (Et := ledger.Update.ty)
        (S := go.GoType.SliceType ledger.Update.ty) sl DFrac.discard gus _ (remPred i)) $$ [Hs ID]
      · iframe Hs
        unfold slices.funcAnswers
        imodintro
        iintro %x %hx
        wp_start
        wp_auto
        by_cases hk : x.Kind' = W8 1
        · rw [decide_eq_true hk]
          wp_auto
          iapply HΦ
          ipureintro
          simp [remPred, hk]
        · rw [decide_eq_false hk]
          wp_auto
          iapply HΦ
          ipureintro
          unfold remPred
          beta_reduce
          rw [bne_iff_ne.2 hk, Bool.true_and, beq_eq_decide]
      iintro -
      rw [any_remPred hus i hi]
      ihave #Har := Hev $$ %Reason.alreadyRemoved
      rw [show ledger.ErrAlreadyRemoved = reasonVar .alreadyRemoved from rfl]
      wp_auto
      cases hrm : removedIn us i
      · wp_auto
        iapply HΦ
        ipureintro
        simp [Ledger.removable, hl, hl', hrm]
      · wp_auto
        iapply HΦ
        ipureintro
        simp [Ledger.removable, hl, hl', hrm]
    · have hl' : l.rem.table.status ⟨q, i⟩ ≠ .live := fun h => Hif (by rw [h]; rfl)
      iapply HΦ
      ipureintro
      simp [Ledger.removable, hl']
  · have hl : l.loc.table.status ⟨q, i⟩ ≠ .live := fun h => Hif (by rw [h]; rfl)
    iapply HΦ
    ipureintro
    simp [Ledger.removable, hl]

theorem wpRemove [slices.Assumptions] (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (ev : Reason → GoInterface) (ea : GoInterface) (gl : ledger.Ledger) (l : Ledger)
    (cmd : GoString) (kind : UpdateKind) (id : Nat) (hk : kind ≠ .add) (hid : id < 2 ^ 64) :
    {{ LedgerRel GF enc lim f gl l ∗ ErrVars GF ev ea }}
      (App (App (App (Val (gl @!! ledger.Ledger.ty @!! go!"remove")) (Val #cmd)) (Val #(kindW kind)))
        (Val #(BitVec.ofNat 64 id)))
    {{ (gl' : ledger.Ledger) (gs : ledger.Step) (ge : GoInterface),
        RET (PairV (PairV #gl' #gs) #ge);
        match l.remove kind id with
        | .ok (l', s) => ⌜ge = interface.nil⌝ ∗ LedgerRel GF enc lim f gl' l' ∗
            StepRel GF enc lim f gs s
        | .error e => ⌜gl' = gl⌝ ∗ Refused GF ge cmd (errOf ev ea (.ledger e)) }} := by
  wp_start as ⟨#Hl, #He⟩
  unfold LedgerRel
  icases Hl with ⟨%hgl, #Hloc, #Hrem, #Ht⟩
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"holderUpdates")]
  wp_auto
  wp_apply (wpHolderUpdates enc f ev ea gl l cmd) $$ [Ht He] as %sl %ge Hh
  · iframe Ht He
  cases hh : l.holderUpdates with
  | error e =>
    simp only [Ledger.remove, hh]
    unfold Refused
    icases Hh with ⟨%gloc, %hge, Hgloc⟩
    subst hge
    wp_auto
    iapply HΦ
    isplit
    · ipureintro; rfl
    iexists gloc
    iframe
    ipureintro; rfl
  | ok us =>
    simp only [Ledger.remove, hh]
    icases Hh with ⟨%hge, #Hu⟩
    subst hge
    unfold UpdsRel
    icases Hu with ⟨%gus, #Hs, %hus⟩
    wp_auto
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"removable")]
    wp_auto
    rw [show (⟨W8 1, BitVec.ofNat 64 id⟩ : ledger.HtlcKey) = gkey .remote id from rfl]
    wp_apply (wpRemovable f ev ea gl l .remote .local id sl gus us hid hus) $$ [Hloc Hrem He Hs]
      as %ge %hge
    · iframe Hloc Hrem He Hs
    have hu : UpdRel f .local ⟨kindW kind, BitVec.ofNat 64 id, 0, 0⟩ ⟨kind, id, .hash⟩ :=
      ⟨rfl, rfl, hid, fun h => absurd h hk⟩
    cases hrm : l.removable ⟨.remote, id⟩ us with
    | error r =>
      simp only [hrm] at hge
      subst hge
      unfold ErrVars
      icases He with ⟨%hne, -, -⟩
      obtain ⟨gi, hgi⟩ : ∃ gi, ev r = GoInterface.ok gi := by
        cases h : ev r with
        | nil => exact absurd h (hne.1 r)
        | ok gi => exact ⟨gi, rfl⟩
      rw [hgi]
      wp_auto
      wp_apply wpRefuse as %ge Hge
      iapply HΦ
      isplit
      · ipureintro; trivial
      simp only [errOf]
      rw [hgi]
      iexact Hge
    | ok _ =>
      simp only [hrm] at hge
      subst hge
      wp_auto
      wp_apply wpAppendUpdate $$ Hs as %sl' Hsl'
      imod ownSlice_persist $$ Hsl' with #Hsl'
      wp_apply wp_slice_literal (V := ledger.Message)
        [interface.mkOk ledger.UpdateMsg.ty #(ledger.UpdateMsg.mk
          ⟨kindW kind, BitVec.ofNat 64 id, 0, 0⟩)]
      isplitr
      · ipureintro; rfl
      iintro %msl ⟨Hmsl, -⟩
      imod ownSlice_persist $$ Hmsl with #Hmsl
      wp_auto
      iapply HΦ
      isplit
      · ipureintro; trivial
      isplit
      · isplit
        · ipureintro; exact hgl
        isplit
        · iexact Hloc
        isplit
        · iexact Hrem
        unfold TurnRel
        iexists sl'
        isplit
        · ipureintro; rfl
        unfold UpdsRel
        iexists _
        isplit
        · iexact Hsl'
        ipureintro
        exact List.rel_append hus (.cons hu .nil)
      unfold StepRel
      isplit
      · ipureintro; rfl
      iexists _
      isplit
      · iexact Hmsl
      ipureintro
      exact List.Forall₂.cons ⟨_, rfl, hu⟩ List.Forall₂.nil

/-- For a removal, the bound admits every step the ledger takes: `execA`
is `remove` with the ledger's errors. -/
theorem execA_remove (lim : Limits) (f : Funding) (l : Ledger) (op : Op) (kind : UpdateKind)
    (id : Nat) (hk : kind ≠ .add) (hop : l.exec op = l.remove kind id)
    (hnr : ∀ m, op ≠ .receive m) :
    l.execA lim f op =
      match l.remove kind id with
      | .ok r => .ok r
      | .error e => .error (.ledger e) := by
  unfold Ledger.execA
  rw [hop]
  cases hr : l.remove kind id with
  | error e => rfl
  | ok r =>
    obtain ⟨l', s⟩ := r
    have hs : s.send = [.update ⟨kind, id, .hash⟩] := by
      unfold Ledger.remove at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · cases hr; rfl
    have ha : l.admitted lim f op s = true := by
      unfold Ledger.admitted
      rw [hs]
      have : offerOk lim f .local l.loc.table l.turnUpdates ⟨kind, id, .hash⟩ = true := by
        unfold offerOk; simp [hk]
      simp only [this, Bool.true_and]
      cases op with
      | receive m => exact absurd rfl (hnr m)
      | _ => rfl
    simp [ha]

theorem wpFulfill [slices.Assumptions] (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (ev : Reason → GoInterface) (ea : GoInterface) (gl : ledger.Ledger) (l : Ledger) (gid : w64) :
    {{ LedgerRel GF enc lim f gl l ∗ ErrVars GF ev ea }}
      (App (Val (gl @!! ledger.Ledger.ty @!! go!"Fulfill")) (Val #gid))
    {{ (gl' : ledger.Ledger) (gs : ledger.Step) (ge : GoInterface),
        RET (PairV (PairV #gl' #gs) #ge);
        match l.execA lim f (.fulfill gid.toNat) with
        | .ok (l', s) => ⌜ge = interface.nil⌝ ∗ LedgerRel GF enc lim f gl' l' ∗
            StepRel GF enc lim f gs s
        | .error e => ⌜gl' = gl⌝ ∗ Refused GF ge go!"fulfill" (errOf ev ea e) }} := by
  wp_start as ⟨#Hl, #He⟩
  obtain ⟨id, hid, rfl⟩ : ∃ id, id < 2 ^ 64 ∧ gid = BitVec.ofNat 64 id :=
    ⟨gid.toNat, gid.isLt, by simp⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hid]
  rw [execA_remove lim f l (.fulfill id) .fulfill id (by decide) rfl (fun _ h => by cases h)]
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"remove")]
  wp_auto
  rw [show ledger.Fulfill = #(kindW .fulfill) from rfl]
  wp_apply (wpRemove enc lim f ev ea gl l go!"fulfill" .fulfill id (by decide) hid)
    $$ [Hl He] as %gl' %gs %ge Hr
  · iframe Hl He
  cases hr : l.remove .fulfill id with
  | error e => iapply HΦ; iexact Hr
  | ok r => obtain ⟨l', s⟩ := r; iapply HΦ; iexact Hr

theorem wpFail [slices.Assumptions] (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (ev : Reason → GoInterface) (ea : GoInterface) (gl : ledger.Ledger) (l : Ledger) (gid : w64) :
    {{ LedgerRel GF enc lim f gl l ∗ ErrVars GF ev ea }}
      (App (Val (gl @!! ledger.Ledger.ty @!! go!"Fail")) (Val #gid))
    {{ (gl' : ledger.Ledger) (gs : ledger.Step) (ge : GoInterface),
        RET (PairV (PairV #gl' #gs) #ge);
        match l.execA lim f (.fail gid.toNat) with
        | .ok (l', s) => ⌜ge = interface.nil⌝ ∗ LedgerRel GF enc lim f gl' l' ∗
            StepRel GF enc lim f gs s
        | .error e => ⌜gl' = gl⌝ ∗ Refused GF ge go!"fail" (errOf ev ea e) }} := by
  wp_start as ⟨#Hl, #He⟩
  obtain ⟨id, hid, rfl⟩ : ∃ id, id < 2 ^ 64 ∧ gid = BitVec.ofNat 64 id :=
    ⟨gid.toNat, gid.isLt, by simp⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hid]
  rw [execA_remove lim f l (.fail id) .fail id (by decide) rfl (fun _ h => by cases h)]
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"remove")]
  wp_auto
  rw [show ledger.Fail = #(kindW .fail) from rfl]
  wp_apply (wpRemove enc lim f ev ea gl l go!"fail" .fail id (by decide) hid)
    $$ [Hl He] as %gl' %gs %ge Hr
  · iframe Hl He
  cases hr : l.remove .fail id with
  | error e => iapply HΦ; iexact Hr
  | ok r => obtain ⟨l', s⟩ := r; iapply HΦ; iexact Hr

end
end PqGoose
end Perennial
