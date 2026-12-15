import PqGoose.Ledger.Rel
import Perennial.Proof.slices.Clone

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

/-- Go `refuse` returns a fresh `*Refusal` holding the command and the
reason. -/
theorem wpRefuse (cmd : GoString) (e : GoInterface) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions ledger.refuse [])) (Val #cmd)) (Val #e))
    {{ (ge : GoInterface), RET #ge; Refused GF ge cmd e }} := by
  wp_start
  wp_auto
  wp_alloc l as Hl
  wp_auto
  iapply HΦ
  unfold Refused
  iexists l
  iframe
  ipureintro; rfl

/-- Go `violate` returns a fresh `*Violation` holding the message and the
reason. -/
theorem wpViolate (m : GoInterface) (e : GoInterface) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions ledger.violate [])) (Val #m)) (Val #e))
    {{ (ge : GoInterface), RET #ge; Violated GF ge m e }} := by
  wp_start
  wp_auto
  wp_alloc l as Hl
  wp_auto
  iapply HΦ
  unfold Violated
  iexists l
  iframe
  ipureintro; rfl

theorem wpHolderUpdates (enc : Digest → ledger.Digest) (f : Funding) (ev : Reason → GoInterface)
    (ea : GoInterface) (gl : ledger.Ledger) (l : Ledger) (cmd : GoString) :
    {{ TurnRel GF enc f gl.turn' l.turn ∗ ErrVars GF ev ea }}
      (App (Val (gl @!! ledger.Ledger.ty @!! go!"holderUpdates")) (Val #cmd))
    {{ (sl : GoSlice) (ge : GoInterface), RET (PairV #sl #ge);
        match l.holderUpdates with
        | .ok us => ⌜ge = interface.nil⌝ ∗ UpdsRel GF f .local sl us
        | .error e => Refused GF ge cmd (errOf ev ea (.ledger e)) }} := by
  wp_start as ⟨#Ht, #He⟩
  unfold ErrVars
  icases He with ⟨-, #Hev, #Hea⟩
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases turn with
  | holdIdle =>
    unfold TurnRel
    icases Ht with %hgt
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.holderUpdates]
    isplit
    · ipureintro; trivial
    unfold UpdsRel
    iexists []
    isplit
    · iapply ownSlice_nil
    ipureintro; exact List.Forall₂.nil
  | building us =>
    unfold TurnRel
    icases Ht with ⟨%sl, %hgt, #Hu⟩
    wp_auto
    rw [hgt]
    wp_auto
    iapply HΦ
    simp only [Ledger.holderUpdates]
    isplit
    · ipureintro; trivial
    iexact Hu
  | signed us p =>
    unfold TurnRel
    icases Ht with ⟨%sl, %gp, %hgt, -, -⟩
    ihave #Hr := Hev $$ %Reason.alreadySigned
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrAlreadySigned = reasonVar .alreadySigned from rfl]
    wp_auto
    wp_apply wpRefuse as %ge Hge
    iapply HΦ
    simp only [Ledger.holderUpdates, errOf]
    iexact Hge
  | revoked us =>
    unfold TurnRel
    icases Ht with ⟨%sl, %hgt, -⟩
    ihave #Hr := Hev $$ %Reason.alreadySigned
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrAlreadySigned = reasonVar .alreadySigned from rfl]
    wp_auto
    wp_apply wpRefuse as %ge Hge
    iapply HΦ
    simp only [Ledger.holderUpdates, errOf]
    iexact Hge
  | waitIdle b =>
    unfold TurnRel
    icases Ht with %hgt
    ihave #Hr := Hev $$ %Reason.notHolder
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrNotHolder = reasonVar .notHolder from rfl]
    wp_auto
    wp_apply wpRefuse as %ge Hge
    iapply HΦ
    simp only [Ledger.holderUpdates, errOf]
    iexact Hge
  | following us =>
    unfold TurnRel
    icases Ht with ⟨%sl, %hgt, -⟩
    ihave #Hr := Hev $$ %Reason.notHolder
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrNotHolder = reasonVar .notHolder from rfl]
    wp_auto
    wp_apply wpRefuse as %ge Hge
    iapply HΦ
    simp only [Ledger.holderUpdates, errOf]
    iexact Hge
  | answered p =>
    unfold TurnRel
    icases Ht with ⟨%gp, %hgt, -⟩
    ihave #Hr := Hev $$ %Reason.notHolder
    wp_auto
    rw [hgt]
    wp_auto
    rw [show ledger.ErrNotHolder = reasonVar .notHolder from rfl]
    wp_auto
    wp_apply wpRefuse as %ge Hge
    iapply HΦ
    simp only [Ledger.holderUpdates, errOf]
    iexact Hge

/-- Go `appendUpdate` returns a new slice holding the updates and then
`u`. The old slice is only read: the new one is a clone with `u` appended,
so it shares no memory with it, and the caller owns it. -/
theorem wpAppendUpdate [slices.Assumptions] (sl : GoSlice) (gus : List ledger.Update)
    (gu : ledger.Update) :
    {{ (sl ↦*□ gus : IProp GF) }}
      (App (App (Val #(functions ledger.appendUpdate [])) (Val #sl)) (Val #gu))
    {{ (sl' : GoSlice), RET #sl'; sl' ↦* (gus ++ [gu]) }} := by
  wp_start as #Hs
  wp_auto
  wp_apply (_root_.Perennial.slices.Clone.wp_proof (GF := GF) (V := ledger.Update) (Et := ledger.Update.ty)
    (S := go.GoType.SliceType ledger.Update.ty) sl DFrac.discard gus) $$ Hs as %s' ⟨-, Hs', Hcap, -⟩
  wp_apply wp_slice_literal (V := ledger.Update) [gu]
  isplitr
  · ipureintro; rfl
  iintro %sl2 ⟨Hsl2, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [Hs' Hcap Hsl2] with %s'' ⟨Hs'', -, -⟩
  · iframe
  iapply HΦ
  iexact Hs''

/-- The add Lean's `Ledger.add` makes over the updates `us`: the next id of
the node's column after them, with the given lock kind. -/
def addUpd (l : Ledger) (us : List Update) (lock : LockKind) : Update :=
  ⟨.add, (l.loc.table.apply .local us).nextId .local, lock⟩

/-- `execA` of an add, unfolded: the ledger's error, or the add of the next
id, refused when `offerOk` refuses it. -/
theorem execA_add (lim : Limits) (f : Funding) (l : Ledger) (lock : LockKind) :
    l.execA lim f (.add lock) =
      match l.holderUpdates with
      | .error e => .error (.ledger e)
      | .ok us =>
        if offerOk lim f .local l.loc.table us (addUpd l us lock) then
          .ok ({ l with turn := .building (us ++ [addUpd l us lock]) },
            ⟨none, [.update (addUpd l us lock)]⟩)
        else .error .cannotAfford := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases turn <;> simp [Ledger.execA, Ledger.exec, Ledger.add, Ledger.holderUpdates,
    Ledger.admitted, Ledger.turnUpdates, addUpd] <;> split <;> simp_all

/-- In a well-formed ledger that may add to its turn, the base table is
clean and the turn's updates so far are valid. -/
theorem valid_of_holder {l : Ledger} {us : List Update} (hw : WF l)
    (hh : l.holderUpdates = .ok us) : l.loc.table.Clean ∧ Valid .local l.loc.table us := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases turn <;> simp [Ledger.holderUpdates] at hh
  · subst hh; exact ⟨hw.1, .nil⟩
  · subst hh; exact ⟨hw.1, hw.2.2⟩

theorem nextId_lsum (t : Table) (p : Party) :
    t.nextId p = lsum (fun _ s => if (s != Status.absent) = true then 1 else 0) (t.col p) :=
  countP_lsum _ _

theorem wpAdd [slices.Assumptions] (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (ev : Reason → GoInterface) (ea : GoInterface) (gl : ledger.Ledger) (l : Ledger)
    (lock : LockKind) (amount : w64) (hw : WF l)
    (hfit : ∀ us, l.holderUpdates = .ok us →
      (l.loc.table.apply .local us).nextId .local < 2 ^ 64 ∧
      amount.toNat = f.amt ⟨.local, (l.loc.table.apply .local us).nextId .local⟩ ∧
      0 ≤ f.balance (l.loc.table.apply .local us) .local ∧
      f.balance (l.loc.table.apply .local us) .local < 2 ^ 64 ∧
      f.locked (l.loc.table.apply .local us) .local < 2 ^ 64 ∧
      (l.loc.table.apply .local us).liveCount .local < 2 ^ 64) :
    {{ LedgerRel GF enc lim f gl l ∗ ErrVars GF ev ea }}
      (App (App (Val (gl @!! ledger.Ledger.ty @!! go!"Add")) (Val #(lockW lock))) (Val #amount))
    {{ (gl' : ledger.Ledger) (gs : ledger.Step) (ge : GoInterface),
        RET (PairV (PairV #gl' #gs) #ge);
        match l.execA lim f (.add lock) with
        | .ok (l', s) => ⌜ge = interface.nil⌝ ∗ LedgerRel GF enc lim f gl' l' ∗
            StepRel GF enc lim f gs s
        | .error e => ⌜gl' = gl⌝ ∗ Refused GF ge go!"add" (errOf ev ea e) }} := by
  wp_start as ⟨#Hl, #He⟩
  unfold LedgerRel
  icases Hl with ⟨%hgl, #Hloc, #Hrem, #Ht⟩
  rw [execA_add]
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"holderUpdates")]
  wp_auto
  wp_apply (wpHolderUpdates enc f ev ea gl l go!"add") $$ [Ht He] as %sl %ge Hh
  · iframe Ht He
  cases hh : l.holderUpdates with
  | error e =>
    simp only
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
    simp only
    icases Hh with ⟨%hge, #Hu⟩
    subst hge
    obtain ⟨hclean, hvalid⟩ := valid_of_holder hw hh
    obtain ⟨hidlt, hamt, hb0, hb1, hlk, hlc⟩ := hfit us hh
    unfold CommitRel
    icases Hloc with ⟨%hlh, %gm, #Hown, %hr⟩
    unfold UpdsRel
    icases Hu with ⟨%gus, #Hs, %hus⟩
    wp_auto
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"apply")]
    wp_auto
    rw [show (ledger.Local : val) = #(partyW Party.local) from rfl]
    wp_apply (wpApply f _ gm l.loc.table .local sl DFrac.discard gus us hr hus
      (remOk_of_valid hclean hvalid)) $$ [Hown Hs] as %tv' %gm' ⟨#Ht', Hs', %Hr'⟩
    · iframe Hown Hs
    wp_apply (wpNextID f tv' gm' _ Hr' .local) $$ Ht'
    rw [← nextId_lsum]
    have hu : UpdRel f .local ⟨W8 1, BitVec.ofNat 64 ((l.loc.table.apply .local us).nextId .local),
        lockW lock, amount⟩ (addUpd l us lock) := by
      refine ⟨rfl, rfl, hidlt, fun _ => ⟨rfl, ?_, ?_⟩⟩
      · simp only [addUpd]; rw [← hamt]; simp
      · simp only [addUpd]; rw [← hamt]; exact amount.isLt
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Ledger.ty) (m := go!"offerOK")]
    wp_auto
    wp_apply (wpOfferOK_valid lim f gl gm l.loc.table .local sl DFrac.discard gus us _ (addUpd l us lock)
      hr hgl.2.1 hgl.2.2 hus hu hclean hvalid rfl (fun _ => ⟨hb0, hb1, hlk, hlc⟩)) $$ [Hown Hs]
    · iframe Hown Hs
    iintro -
    cases hb : offerOk lim f .local l.loc.table us (addUpd l us lock)
    · unfold ErrVars
      icases He with ⟨-, -, #Hea⟩
      wp_auto
      wp_apply wpRefuse as %ge Hge
      iapply HΦ
      simp only [Bool.false_eq_true, ↓reduceIte, errOf]
      isplit
      · ipureintro; trivial
      iexact Hge
    · wp_auto
      wp_apply wpAppendUpdate $$ Hs as %sl' Hsl'
      imod ownSlice_persist $$ Hsl' with #Hsl'
      wp_apply wp_slice_literal (V := ledger.Message)
        [interface.mkOk ledger.UpdateMsg.ty #(ledger.UpdateMsg.mk ⟨W8 1, BitVec.ofNat 64
          ((l.loc.table.apply Party.local us).nextId Party.local), lockW lock, amount⟩)]
      isplitr
      · ipureintro; rfl
      iintro %msl ⟨Hmsl, -⟩
      imod ownSlice_persist $$ Hmsl with #Hmsl
      wp_auto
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

end
end PqGoose
end Perennial
