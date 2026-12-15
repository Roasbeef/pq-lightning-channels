import PqGoose.Ledger.Remove

/-!
# Go `Ledger.receiveUpdate`

The follower takes one update of the peer's turn: it checks the update's id
or that the HTLC it removes may be removed, then the bound, and appends it
to the turn.
-/

namespace Perennial
namespace PqGoose

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels
open _root_.PqChannels.Ledger

/-- The updates of the peer's turn when the node may take one more: none
yet after it granted the turn, or those it took so far. -/
def recvUpds (l : Ledger) : Option (List Update) :=
  match l.turn with
  | .waitIdle _ => some []
  | .following us => some us
  | _ => none

/-- The protocol's own check of a received update, before the bound. -/
def recvCheck (l : Ledger) (us : List Update) (u : Update) : Except Reason Unit :=
  match u.kind with
  | .add =>
    if u.id ≠ (l.loc.table.apply .remote us).nextId .remote then .error .badHtlcId
    else .ok ()
  | _ => l.removable ⟨.local, u.id⟩ us

/-- `execA` of a received update in a phase that takes it, unfolded. -/
theorem execA_take (lim : Limits) (f : Funding) (l : Ledger) (us : List Update) (u : Update)
    (ht : l.receiveUpdate u = l.takeUpdate us u) (hus : l.turnUpdates = us) :
    l.execA lim f (.receive (.update u)) =
      (match recvCheck l us u with
        | .error r => .error (.ledger (.violate r))
        | .ok () =>
          if offerOk lim f .remote l.loc.table us u then
            .ok ({ l with turn := .following (us ++ [u]) }, (⟨none, []⟩ : Step))
          else .error .cannotAfford : Except AmtErr (Ledger × Step)) := by
  simp only [Ledger.execA, Ledger.exec, Ledger.receive, ht, Ledger.admitted, hus]
  unfold Ledger.takeUpdate recvCheck
  cases hk : u.kind with
  | add =>
    by_cases h : u.id = (l.loc.table.apply .remote us).nextId .remote
    · simp [h]
    · simp [h]
  | _ =>
    cases hr : l.removable ⟨.local, u.id⟩ us with
    | error r => simp
    | ok v => cases v; simp

/-- `execA` of a received update, unfolded. -/
theorem execA_receiveUpdate (lim : Limits) (f : Funding) (l : Ledger) (u : Update) :
    l.execA lim f (.receive (.update u)) =
      (match recvUpds l with
      | none => .error (.ledger (.violate .outOfTurn))
      | some us =>
        match recvCheck l us u with
        | .error r => .error (.ledger (.violate r))
        | .ok () =>
          if offerOk lim f .remote l.loc.table us u then
            .ok ({ l with turn := .following (us ++ [u]) }, (⟨none, []⟩ : Step))
          else .error .cannotAfford : Except AmtErr (Ledger × Step)) := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  obtain ⟨kind, id, lock⟩ := u
  cases turn with
  | waitIdle b => exact execA_take lim f ⟨lesser, loc, rem, .waitIdle b⟩ [] ⟨kind, id, lock⟩ rfl rfl
  | following us => exact execA_take lim f ⟨lesser, loc, rem, .following us⟩ us ⟨kind, id, lock⟩ rfl rfl
  | _ => rfl

/-- A removal that passes `removable` passes its check in the turn. -/
theorem okUpd_of_removable {l : Ledger} {us : List Update} {u : Update} (hk : u.kind ≠ .add)
    (h : l.removable ⟨.local, u.id⟩ us = .ok ()) : OkUpd .remote l.loc.table us u := by
  unfold Ledger.removable at h
  split_ifs at h with h1 h2
  have hl : l.loc.table.status ⟨.local, u.id⟩ = .live := by
    by_contra hc; exact h1 (Or.inl hc)
  unfold OkUpd
  cases hkk : u.kind
  · exact absurd hkk hk
  all_goals exact ⟨hl, by simpa using h2⟩

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [ledger.Assumptions] [maps.Assumptions]

set_option hygiene false in
/-- The end of `receiveUpdate`, the same for every kind of update once its
own check passed: the bound, then the update appended to the turn. -/
local macro "recv_tail" : tactic => `(tactic| (
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"offerOK")]
  wp_auto
  try rw [show (ledger.Remote : val) = #(partyW Party.remote) from rfl]
  wp_apply (wpOfferOK_valid lim f gl gm l.loc.table .remote sl DFrac.discard gus us gu u
    hr hgl.2.1 hgl.2.2 hus ⟨hk, hid, hlt, hadd⟩ hclean hvalid hok hfitk)
    $$ [Hown Hs]
  · iframe Hown Hs
  iintro -
  simp only [hchk]
  cases hb : offerOk lim f .remote l.loc.table us u
  · wp_auto
    wp_apply wpViolate as %ge Hge
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte, errOf]
    isplit
    · ipureintro; trivial
    iexact Hge
  · wp_auto
    iapply wp_fupd
    wp_apply wpAppendUpdate $$ Hs as %sl' Hsl'
    imod ownSlice_persist $$ Hsl' with #Hsl'
    imodintro
    iapply HΦ
    simp only [↓reduceIte]
    isplit
    · ipureintro; trivial
    isplit
    · isplit
      · ipureintro; exact hgl
      isplit
      · isplit
        · ipureintro; exact hlh
        iexists gm
        isplit
        · iexact Hown
        ipureintro; exact hr
      isplit
      · iexact Hrem
      iexists sl'
      isplit
      · ipureintro; rfl
      iexists _
      isplit
      · iexact Hsl'
      ipureintro
      exact List.rel_append hus (.cons ⟨hk, hid, hlt, hadd⟩ .nil)
    unfold StepRel
    isplit
    · ipureintro; rfl
    iexists []
    isplit
    · iapply ownSlice_nil
    ipureintro; exact List.Forall₂.nil))

set_option hygiene false in
/-- `receiveUpdate` after the switch on the phase: the switch on the
update's kind, its own check, then `recv_tail`. -/
local macro "recv_body" : tactic => `(tactic| (
  cases hkk : u.kind with
  | add =>
    obtain ⟨hN, hfit'⟩ := hf hkk
    rw [decide_eq_true (by rw [hk, hkk]; rfl)]
    wp_auto
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"apply")]
    wp_auto
    rw [show (ledger.Remote : val) = #(partyW Party.remote) from rfl]
    wp_apply (wpApply f _ gm l.loc.table .remote sl DFrac.discard gus us hr hus
      (remOk_of_valid hclean hvalid)) $$ [Hown Hs] as %tv' %gm' ⟨#Ht', Hs', %Hr'⟩
    · iframe Hown Hs
    wp_apply (wpNextID f tv' gm' _ Hr' .remote) $$ Ht'
    rw [← nextId_lsum, hid]
    by_cases hn : u.id = (l.loc.table.apply .remote us).nextId .remote
    · rw [hn, decide_eq_true rfl]
      have hchk : recvCheck l us u = .ok () := by simp [recvCheck, hkk, hn]
      have hok : OkUpd .remote l.loc.table us u := by simp [OkUpd, hkk, hn]
      have hfitk : u.kind = .add → _ := fun _ => hfit'
      recv_tail
    · have hne' : BitVec.ofNat 64 u.id ≠
          BitVec.ofNat 64 ((l.loc.table.apply .remote us).nextId .remote) := by
        intro h; apply hn
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      rw [decide_eq_false hne']
      ihave #Hr := Hev $$ %Reason.badHtlcId
      rw [show ledger.ErrBadHtlcID = reasonVar .badHtlcId from rfl]
      wp_auto
      wp_apply wpViolate as %ge Hge
      iapply HΦ
      simp only [recvCheck, hkk]
      rw [if_pos hn]
      simp only [errOf]
      isplit
      · ipureintro; trivial
      iexact Hge
  | _ =>
    have hna : u.kind ≠ .add := by rw [hkk]; decide
    have hfitk : u.kind = .add → 0 ≤ f.balance (l.loc.table.apply .remote us) .remote ∧
        f.balance (l.loc.table.apply .remote us) .remote < 2 ^ 64 ∧
        f.locked (l.loc.table.apply .remote us) .remote < 2 ^ 64 ∧
        (l.loc.table.apply .remote us).liveCount .remote < 2 ^ 64 := fun h => absurd h hna
    rw [decide_eq_false (by rw [hk, hkk]; simp [kindW])]
    rw [hk, hkk]
    wp_auto
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"removable")]
    wp_auto
    rw [hid, show (⟨W8 0, BitVec.ofNat 64 u.id⟩ : ledger.HtlcKey) = gkey .local u.id from rfl]
    wp_apply (wpRemovable f ev ea gl l .local .remote u.id sl gus us hlt hus)
      $$ [Hloc0 Hrem Hev Hea Hs] as %ge %hge
    · unfold CommitRel ErrVars
      iframe Hloc0 Hrem Hs
      isplit
      · ipureintro; exact hne
      iframe Hev Hea
    cases hrm : l.removable ⟨.local, u.id⟩ us with
    | error r =>
      simp only [hrm] at hge
      subst hge
      obtain ⟨gi, hgi⟩ : ∃ gi, ev r = GoInterface.ok gi := by
        cases h : ev r with
        | nil => exact absurd h (hne.1 r)
        | ok gi => exact ⟨gi, rfl⟩
      rw [hgi]
      wp_auto
      wp_apply wpViolate as %ge Hge
      iapply HΦ
      simp only [recvCheck, hkk, hrm, errOf]
      rw [hgi]
      isplit
      · ipureintro; trivial
      iexact Hge
    | ok v =>
      cases v
      simp only [hrm] at hge
      subst hge
      have hchk : recvCheck l us u = .ok () := by simp [recvCheck, hkk, hrm]
      have hok := okUpd_of_removable hna hrm
      recv_tail))

theorem wpReceiveUpdate [slices.Assumptions] (enc : Digest → ledger.Digest) (lim : Limits)
    (f : Funding) (ev : Reason → GoInterface) (ea : GoInterface) (gl : ledger.Ledger) (l : Ledger)
    (gu : ledger.Update) (u : Update) (hw : WF l) (hu : UpdRel f .remote gu u)
    (hfit : ∀ us, recvUpds l = some us → u.kind = .add →
      (l.loc.table.apply .remote us).nextId .remote < 2 ^ 64 ∧
      0 ≤ f.balance (l.loc.table.apply .remote us) .remote ∧
      f.balance (l.loc.table.apply .remote us) .remote < 2 ^ 64 ∧
      f.locked (l.loc.table.apply .remote us) .remote < 2 ^ 64 ∧
      (l.loc.table.apply .remote us).liveCount .remote < 2 ^ 64) :
    {{ LedgerRel GF enc lim f gl l ∗ ErrVars GF ev ea }}
      (App (Val (gl @!! ledger.Ledger.ty @!! go!"receiveUpdate")) (Val #(ledger.UpdateMsg.mk gu)))
    {{ (gl' : ledger.Ledger) (gs : ledger.Step) (ge : GoInterface),
        RET (PairV (PairV #gl' #gs) #ge);
        match l.execA lim f (.receive (.update u)) with
        | .ok (l', s) => ⌜ge = interface.nil⌝ ∗ LedgerRel GF enc lim f gl' l' ∗
            StepRel GF enc lim f gs s
        | .error e => ⌜gl' = gl⌝ ∗
            Violated GF ge (interface.mkOk ledger.UpdateMsg.ty #(ledger.UpdateMsg.mk gu))
              (errOf ev ea e) }} := by
  wp_start as ⟨#Hl, #He⟩
  unfold LedgerRel
  icases Hl with ⟨%hgl, #Hloc, #Hrem, #Ht⟩
  rw [execA_receiveUpdate]
  unfold ErrVars
  icases He with ⟨%hne, #Hev, #Hea⟩
  obtain ⟨hk, hid, hlt, hadd⟩ := hu
  have hwf := hw
  unfold WF at hwf
  ihave #Hloc0 := Hloc
  cases ht : l.turn with
  | following us =>
    simp only [ht] at hwf
    obtain ⟨hclean, -, hvalid⟩ := hwf
    have hf := hfit us (by simp [recvUpds, ht])
    clear hfit
    simp only [recvUpds, ht, TurnRel]
    icases Ht with ⟨%sl, %hgt, #Hu⟩
    unfold UpdsRel
    icases Hu with ⟨%gus, #Hs, %hus⟩
    unfold CommitRel
    icases Hloc with ⟨%hlh, %gm, #Hown, %hr⟩
    wp_auto
    rw [hgt]
    wp_auto
    recv_body
  | waitIdle b =>
    simp only [ht] at hwf
    obtain ⟨hclean, -⟩ := hwf
    have hvalid : Valid .remote l.loc.table [] := .nil
    have hf := hfit [] (by simp [recvUpds, ht])
    clear hfit
    simp only [recvUpds, ht, TurnRel]
    icases Ht with %hgt
    unfold CommitRel
    icases Hloc with ⟨%hlh, %gm, #Hown, %hr⟩
    wp_auto
    rw [hgt]
    wp_auto
    have hus : List.Forall₂ (UpdRel f .remote) ([] : List ledger.Update) [] := .nil
    ihave #Hs := ownSlice_nil (GF := GF) (V := ledger.Update) DFrac.discard
    rw [show (zero_val GoSlice) = slice.nil from rfl]
    generalize slice.nil = sl at *
    generalize ([] : List ledger.Update) = gus at *
    rw [show ([u] : List Update) = List.singleton u from rfl]
    generalize ([] : List Update) = us at *
    unfold UpdsRel
    recv_body
  | holdIdle =>
    simp only [recvUpds, ht, TurnRel]
    icases Ht with %hgt
    ihave #Hr := Hev $$ %Reason.outOfTurn
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrOutOfTurn = reasonVar .outOfTurn from rfl]
    wp_auto
    wp_apply wpViolate as %ge Hge
    iapply HΦ
    simp only [errOf]
    isplit
    · ipureintro; trivial
    iexact Hge
  | building us =>
    simp only [recvUpds, ht, TurnRel]
    icases Ht with ⟨%sl, %hgt, -⟩
    ihave #Hr := Hev $$ %Reason.outOfTurn
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrOutOfTurn = reasonVar .outOfTurn from rfl]
    wp_auto
    wp_apply wpViolate as %ge Hge
    iapply HΦ
    simp only [errOf]
    isplit
    · ipureintro; trivial
    iexact Hge
  | signed us p =>
    simp only [recvUpds, ht, TurnRel]
    icases Ht with ⟨%sl, %gp, %hgt, -, -⟩
    ihave #Hr := Hev $$ %Reason.outOfTurn
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrOutOfTurn = reasonVar .outOfTurn from rfl]
    wp_auto
    wp_apply wpViolate as %ge Hge
    iapply HΦ
    simp only [errOf]
    isplit
    · ipureintro; trivial
    iexact Hge
  | revoked us =>
    simp only [recvUpds, ht, TurnRel]
    icases Ht with ⟨%sl, %hgt, -⟩
    ihave #Hr := Hev $$ %Reason.outOfTurn
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrOutOfTurn = reasonVar .outOfTurn from rfl]
    wp_auto
    wp_apply wpViolate as %ge Hge
    iapply HΦ
    simp only [errOf]
    isplit
    · ipureintro; trivial
    iexact Hge
  | answered p =>
    simp only [recvUpds, ht, TurnRel]
    icases Ht with ⟨%gp, %hgt, -⟩
    ihave #Hr := Hev $$ %Reason.outOfTurn
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrOutOfTurn = reasonVar .outOfTurn from rfl]
    wp_auto
    wp_apply wpViolate as %ge Hge
    iapply HΦ
    simp only [errOf]
    isplit
    · ipureintro; trivial
    iexact Hge
end

end PqGoose
end Perennial
