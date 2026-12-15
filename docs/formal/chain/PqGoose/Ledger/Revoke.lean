import PqGoose.Ledger.Receive

/-!
# Go `Ledger.receiveRevocation`, with `InFlight`, `Restore` and `persisted`

The holder takes the peer's revoke_and_ack for the commitment it signed: the
signed commitment becomes the peer's current one, and the new state is
persisted. `Restore` and `persisted` build the state to write; they are
proved here for every phase, so they serve any later step that persists.
-/

namespace Perennial
namespace PqGoose

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels
open _root_.PqChannels.Ledger

/-- For a revoke_and_ack, the bound admits every step the ledger takes. -/
theorem execA_receiveRevocation (lim : Limits) (f : Funding) (l : Ledger) (h : Nat) :
    l.execA lim f (.receive (.revokeAndAck h)) =
      match l.receiveRevocation h with
      | .ok r => .ok r
      | .error e => .error (.ledger e) := by
  unfold Ledger.execA
  simp only [Ledger.exec, Ledger.receive]
  cases hr : l.receiveRevocation h with
  | error e => rfl
  | ok r =>
    obtain ⟨l', s⟩ := r
    have hs : s.send = [] := by
      unfold Ledger.receiveRevocation at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · cases hr; rfl
    simp [Ledger.admitted, hs]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [ledger.Assumptions] [maps.Assumptions]

theorem wpInFlight (enc : Digest → ledger.Digest) (f : Funding) (gl : ledger.Ledger) (l : Ledger) :
    {{ TurnRel GF enc f gl.turn' l.turn }}
      (App (Val (gl @!! ledger.Ledger.ty @!! go!"InFlight")) (Val #()))
    {{ (gp : ledger.InFlight) (ok : Bool), RET (PairV #gp #ok);
        match l.inFlight with
        | some p => ⌜ok = true⌝ ∗ InFlightRel GF enc f gp p
        | none => ⌜ok = false⌝ }} := by
  wp_start as #Ht
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases turn with
  | signed us p =>
    simp only [TurnRel]
    icases Ht with ⟨%sl, %gp, %hgt, -, #Hp⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.inFlight]
    isplit
    · ipureintro; trivial
    iexact Hp
  | answered p =>
    simp only [TurnRel]
    icases Ht with ⟨%gp, %hgt, #Hp⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.inFlight]
    isplit
    · ipureintro; trivial
    iexact Hp
  | holdIdle =>
    simp only [TurnRel]
    icases Ht with %hgt
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.inFlight]
    ipureintro; trivial
  | building us =>
    simp only [TurnRel]
    icases Ht with ⟨%sl, %hgt, -⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.inFlight]
    ipureintro; trivial
  | revoked us =>
    simp only [TurnRel]
    icases Ht with ⟨%sl, %hgt, -⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.inFlight]
    ipureintro; trivial
  | waitIdle b =>
    simp only [TurnRel]
    icases Ht with %hgt
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.inFlight]
    ipureintro; trivial
  | following us =>
    simp only [TurnRel]
    icases Ht with ⟨%sl, %hgt, -⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.inFlight]
    ipureintro; trivial

theorem wpRestore [slices.Assumptions] (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (gl : ledger.Ledger) (l : Ledger) :
    {{ LedgerRel GF enc lim f gl l }}
      (App (Val (gl @!! ledger.Ledger.ty @!! go!"Restore")) (Val #()))
    {{ (gr : ledger.Restored), RET #gr; RestoredRel GF enc lim f gr l.restore }} := by
  wp_start as #Hl
  unfold LedgerRel
  icases Hl with ⟨%hgl, #Hloc, #Hrem, #Ht⟩
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases turn with
  | holdIdle =>
    simp only [TurnRel]
    icases Ht with %hgt
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    unfold RestoredRel
    simp only [Ledger.restore, PersistedRel]
    isplit
    · ipureintro; exact hgl
    isplit
    · iexact Hloc
    isplit
    · iexact Hrem
    ipureintro; first | rfl | trivial
  | waitIdle b =>
    simp only [TurnRel]
    icases Ht with %hgt
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    unfold RestoredRel
    simp only [Ledger.restore, PersistedRel]
    isplit
    · ipureintro; exact hgl
    isplit
    · iexact Hloc
    isplit
    · iexact Hrem
    ipureintro; first | rfl | trivial
  | building us =>
    simp only [TurnRel]
    icases Ht with ⟨%sl, %hgt, -⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    unfold RestoredRel
    simp only [Ledger.restore, PersistedRel]
    isplit
    · ipureintro; exact hgl
    isplit
    · iexact Hloc
    isplit
    · iexact Hrem
    ipureintro; first | rfl | trivial
  | following us =>
    simp only [TurnRel]
    icases Ht with ⟨%sl, %hgt, -⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    unfold RestoredRel
    simp only [Ledger.restore, PersistedRel]
    isplit
    · ipureintro; exact hgl
    isplit
    · iexact Hloc
    isplit
    · iexact Hrem
    ipureintro; first | rfl | trivial
  | answered p =>
    simp only [TurnRel]
    icases Ht with ⟨%gp, %hgt, #Hp⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    unfold RestoredRel
    simp only [Ledger.restore, PersistedRel]
    isplit
    · ipureintro; exact hgl
    isplit
    · iexact Hloc
    isplit
    · iexact Hrem
    iexists gp
    isplit
    · ipureintro; first | rfl | trivial
    iexact Hp
  | signed us p =>
    simp only [TurnRel]
    icases Ht with ⟨%sl, %gp, %hgt, #Hu, #Hp⟩
    unfold UpdsRel
    icases Hu with ⟨%gus, #Hs, %hus⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply wp_fupd
    wp_apply (_root_.Perennial.slices.Clone.wp_proof (GF := GF) (V := ledger.Update)
      (Et := ledger.Update.ty) (S := go.GoType.SliceType ledger.Update.ty) sl DFrac.discard gus)
      $$ Hs as %s' ⟨-, Hs', -, -⟩
    imod ownSlice_persist $$ Hs' with #Hs'
    imodintro
    iapply HΦ
    unfold RestoredRel
    simp only [Ledger.restore, PersistedRel]
    isplit
    · ipureintro; exact hgl
    isplit
    · iexact Hloc
    isplit
    · iexact Hrem
    iexists s', gp
    isplit
    · ipureintro; first | rfl | trivial
    isplit
    · unfold UpdsRel; iexists gus; isplit
      · iexact Hs'
      ipureintro; exact hus
    iexact Hp
  | revoked us =>
    simp only [TurnRel]
    icases Ht with ⟨%sl, %hgt, #Hu⟩
    unfold UpdsRel
    icases Hu with ⟨%gus, #Hs, %hus⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply wp_fupd
    wp_apply (_root_.Perennial.slices.Clone.wp_proof (GF := GF) (V := ledger.Update)
      (Et := ledger.Update.ty) (S := go.GoType.SliceType ledger.Update.ty) sl DFrac.discard gus)
      $$ Hs as %s' ⟨-, Hs', -, -⟩
    imod ownSlice_persist $$ Hs' with #Hs'
    imodintro
    iapply HΦ
    unfold RestoredRel
    simp only [Ledger.restore, PersistedRel]
    isplit
    · ipureintro; exact hgl
    isplit
    · iexact Hloc
    isplit
    · iexact Hrem
    iexists s'
    isplit
    · ipureintro; first | rfl | trivial
    unfold UpdsRel; iexists gus; isplit
    · iexact Hs'
    ipureintro; exact hus

theorem wpPersisted [slices.Assumptions] (enc : Digest → ledger.Digest) (lim : Limits)
    (f : Funding) (gl : ledger.Ledger) (l : Ledger) (sl : GoSlice) (gms : List ledger.Message)
    (msgs : List Msg) (hms : List.Forall₂ (MsgRel enc f) gms msgs) :
    {{ LedgerRel GF enc lim f gl l ∗ sl ↦*□ gms }}
      (App (Val (gl @!! ledger.Ledger.ty @!! go!"persisted")) (Val #sl))
    {{ (gs : ledger.Step), RET #gs; StepRel GF enc lim f gs (l.persisted msgs) }} := by
  wp_start as ⟨#Hl, #Hs⟩
  iapply wp_fupd
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"Restore")]
  wp_auto
  wp_apply (wpRestore enc lim f gl l) $$ Hl as %gr #Hr
  ipersist r
  imodintro
  iapply HΦ
  unfold StepRel
  simp only [Ledger.persisted]
  isplit
  · iexists gr
    isplit
    · iexact r
    iexact Hr
  iexists gms
  isplit
  · iexact Hs
  ipureintro; exact hms

theorem wpReceiveRevocation [slices.Assumptions] (enc : Digest → ledger.Digest) (lim : Limits)
    (f : Funding) (ev : Reason → GoInterface) (ea : GoInterface) (gl : ledger.Ledger) (l : Ledger)
    (gh : w64) :
    {{ LedgerRel GF enc lim f gl l ∗ ErrVars GF ev ea }}
      (App (Val (gl @!! ledger.Ledger.ty @!! go!"receiveRevocation"))
        (Val #(ledger.RevokeAndAck.mk gh)))
    {{ (gl' : ledger.Ledger) (gs : ledger.Step) (ge : GoInterface),
        RET (PairV (PairV #gl' #gs) #ge);
        match l.execA lim f (.receive (.revokeAndAck gh.toNat)) with
        | .ok (l', s) => ⌜ge = interface.nil⌝ ∗ LedgerRel GF enc lim f gl' l' ∗
            StepRel GF enc lim f gs s
        | .error e => ⌜gl' = gl⌝ ∗
            Violated GF ge (interface.mkOk ledger.RevokeAndAck.ty #(ledger.RevokeAndAck.mk gh))
              (errOf ev ea e) }} := by
  wp_start as ⟨#Hl, #He⟩
  ihave #Hl0 := Hl
  unfold LedgerRel
  icases Hl with ⟨%hgl, #Hloc, #Hrem, #Ht⟩
  rw [execA_receiveRevocation]
  unfold ErrVars
  icases He with ⟨%hne, #Hev, #Hea⟩
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"InFlight")]
  wp_auto
  wp_apply (wpInFlight enc f gl l) $$ Ht as %gp %ok Hif
  cases hif : l.inFlight with
  | none =>
    simp only
    icases Hif with %hok
    subst hok
    ihave #Hr := Hev $$ %Reason.unexpectedRevocation
    rw [show ledger.ErrUnexpectedRevocation = reasonVar .unexpectedRevocation from rfl]
    wp_auto
    wp_apply wpViolate as %ge Hge
    iapply HΦ
    simp only [Ledger.receiveRevocation, hif, errOf]
    isplit
    · ipureintro; trivial
    iexact Hge
  | some p =>
    simp only
    icases Hif with ⟨%hok, #Hp⟩
    subst hok
    unfold CommitRel
    icases Hrem with ⟨%hrh, -⟩
    wp_auto
    rw [hrh.1]
    by_cases hh : gh = BitVec.ofNat 64 l.rem.height
    · rw [decide_eq_true hh]
      have hh' : gh.toNat = l.rem.height := by
        rw [hh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrh.2]
      simp only [Ledger.receiveRevocation, hif]
      rw [if_neg (not_not.2 hh')]
      obtain ⟨lesser, loc, rem, turn⟩ := l
      unfold InFlightRel
      icases Hp with ⟨#Hpc, %hpd⟩
      cases turn with
      | signed us p' =>
        simp only [Ledger.inFlight, Option.some.injEq] at hif
        subst hif
        simp only [TurnRel]
        icases Ht with ⟨%sl, %gp', %hgt, #Hu, -⟩
        unfold UpdsRel
        icases Hu with ⟨%gus, #Hs, %hus⟩
        wp_auto
        rw [hgt]
        wp_auto
        wp_apply (_root_.Perennial.slices.Clone.wp_proof (GF := GF) (V := ledger.Update)
          (Et := ledger.Update.ty) (S := go.GoType.SliceType ledger.Update.ty) sl DFrac.discard gus)
          $$ Hs as %s' ⟨-, Hs', -, -⟩
        imod ownSlice_persist $$ Hs' with #Hs'
        rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"persisted")]
        wp_auto
        wp_apply (wpPersisted enc lim f _ ⟨lesser, loc, p'.commitment, .revoked us⟩ slice.nil [] []
          List.Forall₂.nil) $$ [] as %gs #Hgs
        · isplit
          · unfold LedgerRel
            dsimp only
            unfold CommitRel
            isplit
            · ipureintro; exact hgl
            isplit
            · iexact Hloc
            isplit
            · iexact Hpc
            simp only [TurnRel]
            iexists s'
            isplit
            · ipureintro; first | rfl | trivial
            try unfold UpdsRel
            iexists gus
            isplit
            · iexact Hs'
            ipureintro; exact hus
          iapply ownSlice_nil
        iapply HΦ
        dsimp only
        isplit
        · ipureintro; trivial
        isplit
        · unfold CommitRel
          isplit
          · ipureintro; exact hgl
          isplit
          · iexact Hloc
          isplit
          · iexact Hpc
          try simp only [TurnRel]
          iexists s'
          isplit
          · ipureintro; first | rfl | trivial
          try unfold UpdsRel
          iexists gus
          isplit
          · iexact Hs'
          ipureintro; exact hus
        iexact Hgs
      | answered p' =>
        simp only [Ledger.inFlight, Option.some.injEq] at hif
        subst hif
        simp only [TurnRel]
        icases Ht with ⟨%gp', %hgt, -⟩
        wp_auto
        rw [hgt]
        wp_auto
        rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"persisted")]
        wp_auto
        wp_apply (wpPersisted enc lim f _ ⟨lesser, loc, p'.commitment, .holdIdle⟩ slice.nil [] []
          List.Forall₂.nil) $$ [] as %gs #Hgs
        · isplit
          · unfold LedgerRel
            dsimp only
            unfold CommitRel
            isplit
            · ipureintro; exact hgl
            isplit
            · iexact Hloc
            isplit
            · iexact Hpc
            simp only [TurnRel]
            ipureintro; first | rfl | trivial
          iapply ownSlice_nil
        iapply HΦ
        dsimp only
        isplit
        · ipureintro; trivial
        isplit
        · unfold CommitRel
          isplit
          · ipureintro; exact hgl
          isplit
          · iexact Hloc
          isplit
          · iexact Hpc
          try simp only [TurnRel]
          ipureintro; first | rfl | trivial
        iexact Hgs
      | _ => simp [Ledger.inFlight] at hif
    · rw [decide_eq_false hh]
      have hh' : gh.toNat ≠ l.rem.height := by
        intro h; apply hh; rw [← h]; simp
      ihave #Hr := Hev $$ %Reason.wrongRevocation
      rw [show ledger.ErrWrongRevocation = reasonVar .wrongRevocation from rfl]
      wp_auto
      wp_apply wpViolate as %ge Hge
      iapply HΦ
      simp only [Ledger.receiveRevocation, hif]
      rw [if_pos hh']
      simp only [errOf]
      isplit
      · ipureintro; trivial
      iexact Hge

end
end PqGoose
end Perennial
