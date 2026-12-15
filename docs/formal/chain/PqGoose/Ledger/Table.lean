import PqGoose.Ledger.Abs
import Perennial.Proof.maps.Clone
import Perennial.Golang.Theory
import Perennial.Proof.ProofPrelude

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

theorem wp_htlcKey_eq (k k' : ledger.HtlcKey) (s : Stuckness) (E : CoPset) (Φ : val → IProp GF) :
    Φ #(decide (k = k')) ⊢
      WP (App (Val (GoInstruction (GoOp GoEquals ledger.HtlcKey.ty))) (Val (PairV #k #k'))) @ s; E
        {{ Φ }} := by
  iintro HΦ
  wp_auto
  wp_if_destruct
  · try wp_auto
    have : decide (k = k') = decide (k.ID' = k'.ID') := by
      obtain ⟨o, i⟩ := k; obtain ⟨o', i'⟩ := k'
      simp only at Hif ⊢; subst Hif; simp
    rw [this]; iexact HΦ
  · have : decide (k = k') = false := by
      rw [decide_eq_false]; intro h; exact Hif (by rw [h])
    rw [this]; iexact HΦ

instance safeMapKey_htlcKey (k : ledger.HtlcKey) :
    SafeMapKey (GF := GF) (keys := mapKeys_all _) ledger.HtlcKey.ty k where
  key_ok := trivial
  wp_go_eq_map_key k' _ s E Φ := by
    exact wp_htlcKey_eq k k' s E Φ

/-- The translation's value of an `HtlcKey` determines the key: each field
is read off it by a deterministic step. -/
theorem htlcKey_intoValInj {_ : GoLocalContext} [GoSemanticsFunctions]
    [ledger.HtlcKey.TypeAssumptions] [go.IntoValInj w8] [go.IntoValInj w64] :
    go.IntoValInj ledger.HtlcKey where
  intoVal_inj := by
    intro x y hxy
    have h1 := (ledger.HtlcKey.TypeAssumptions.get_Offerer x).isGoStep_det_internal.isGoStep_pure_det
    have h2 := (ledger.HtlcKey.TypeAssumptions.get_Offerer y).isGoStep_det_internal.isGoStep_pure_det
    have h3 := (ledger.HtlcKey.TypeAssumptions.get_ID x).isGoStep_det_internal.isGoStep_pure_det
    have h4 := (ledger.HtlcKey.TypeAssumptions.get_ID y).isGoStep_det_internal.isGoStep_pure_det
    rw [hxy] at h1 h3
    have e1 : (Val #y.Offerer' : Expr) = Val #x.Offerer' :=
      cast (congrFun (h1.symm.trans h2) (Val #x.Offerer')) rfl
    have e3 : (Val #y.ID' : Expr) = Val #x.ID' := cast (congrFun (h3.symm.trans h4) (Val #x.ID')) rfl
    have o := go.intoVal_inj (Expr.Val.inj e1)
    have i := go.intoVal_inj (Expr.Val.inj e3)
    cases x; cases y; simp_all


/-- A `for range` over the nil map runs no iteration. -/
theorem wp_forRange_nil (kt vt : go.GoType) (body : GoFunc) (Φ : val → IProp GF) :
    Φ executeVal ⊢ WP (App (App (Val (map.forRange kt vt)) (Val #map.nil)) (Val #body)) {{ Φ }} := by
  iintro HΦ
  wp_auto
  iexact HΦ


variable (GF) in
/-- Read access to a Go table whose map is `gm`. A nil map, which a new
ledger's tables hold, stands for the empty map. -/
noncomputable def ownTable (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry) : IProp GF :=
  iprop(⌜tv.m' = map.nil ∧ gm = ∅⌝ ∨ tv.m' ↦$□ gm)

/-- Read access to a table is persistent: the map it reads is never written
again, since every write of the ledger clones the map first. -/
instance ownTable_persistent (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry) :
    Persistent (ownTable GF tv gm) := by
  unfold ownTable; infer_instance

theorem wpSet (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry) (k : ledger.HtlcKey)
    (e : ledger.entry) :
    {{ ownTable GF tv gm }}
      (App (App (Val (tv @!! ledger.Table.ty @!! go!"set")) (Val #k)) (Val #e))
    {{ (tv' : ledger.Table), RET #tv'; ownTable GF tv' (<[k := e]> gm) }} := by
  haveI : go.IntoValInj ledger.HtlcKey := htlcKey_intoValInj
  wp_start as Ht
  wp_auto
  unfold ownTable
  icases Ht with (⟨%hnil, %hgm⟩ | #Hm)
  · rw [hnil]
    wp_apply (maps.Clone.wp_proof (GF := GF) (K := ledger.HtlcKey) (V := ledger.entry)).2
    wp_apply (wp_map_make2 (K := ledger.HtlcKey) (V := ledger.entry) (W64 1) ledger.HtlcKey.ty
      ledger.entry.ty) as %mr Hmr
    try wp_auto
    iapply wp_fupd
    wp_apply wp_mapInsert $$ Hmr as Hmr
    ipersist Hmr
    imodintro
    iapply HΦ
    iright
    rw [hgm]
    iexact Hmr
  · wp_apply (maps.Clone.wp_proof (GF := GF) (K := ledger.HtlcKey) (V := ledger.entry)).1 _ _ _
      $$ Hm as %m' ⟨-, Hm'⟩
    ihave %Hnn := ownMap_not_nil _ _ _ $$ Hm'
    rw [decide_eq_false Hnn]
    wp_auto
    iapply wp_fupd
    wp_apply wp_mapInsert $$ Hm' as Hm'
    ipersist Hm'
    imodintro
    iapply HΦ
    iright
    iexact Hm'

theorem wpWith (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry) (k : ledger.HtlcKey)
    (st : w8) :
    {{ ownTable GF tv gm }}
      (App (App (Val (tv @!! ledger.Table.ty @!! go!"with")) (Val #k)) (Val #st))
    {{ (tv' : ledger.Table), RET #tv';
        ownTable GF tv' (<[k := { (gm !! k).getD (zero_val ledger.entry) with status' := st }]> gm) }} := by
  haveI : go.IntoValInj ledger.HtlcKey := htlcKey_intoValInj
  wp_start as Ht
  wp_auto
  unfold ownTable
  icases Ht with (⟨%hnil, %hgm⟩ | #Hm)
  · rw [hnil]
    wp_auto
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"set")]
    wp_auto
    wp_apply (wpSet tv gm k _) $$ [] as %tv' Ht'
    · unfold ownTable; ileft; ipureintro; exact ⟨hnil, hgm⟩
    iapply HΦ
    rw [hgm, GMap.lookup_empty, Option.getD_none,
      show (zero_val ledger.entry) = ⟨0, 0, 0⟩ from rfl]
    unfold ownTable
    iexact Ht'
  · wp_apply (wp_map_lookup1 (K := ledger.HtlcKey) (V := ledger.entry) _ _ _ gm k) $$ Hm as -
    try wp_auto
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"set")]
    wp_auto
    wp_apply (wpSet tv gm k _) $$ [] as %tv' Ht'
    · unfold ownTable; iright; iexact Hm
    iapply HΦ
    unfold ownTable
    iexact Ht'

/-- `uint8`, the underlying type of `Party`, is not an interface, so a
method call on a `Party` value resolves statically. -/
instance notInterface_uint8 : go.NotInterface go.uint8 := ⟨by unfold go.uint8; trivial⟩

theorem wpOther (p : Party) :
    {{ (True : IProp GF) }}
      (App (Val (partyW p @!! ledger.Party.ty @!! go!"Other")) (Val #()))
    {{ RET #(partyW p.other); True }} := by
  cases p
  · wp_start
    wp_auto
    simp only [ledger.Remote, ledger.Local]
    wp_auto
    rw [show (W8 1) = partyW Party.local.other from rfl]
    iapply HΦ; itrivial
  · wp_start
    wp_auto
    simp only [ledger.Local]
    wp_auto
    rw [show (W8 0) = partyW Party.remote.other from rfl]
    iapply HΦ; itrivial

theorem wpApply (f : Funding) (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry)
    (t : Table) (p : Party) (sl : GoSlice) (dq : DFrac) (gus : List ledger.Update)
    (us : List Update) (hr : TableRel f gm t) (hus : List.Forall₂ (UpdRel f p) gus us)
    (hrem : RemOk p t us) :
    {{ ownTable GF tv gm ∗ sl ↦*{dq} gus }}
      (App (App (Val (tv @!! ledger.Table.ty @!! go!"apply")) (Val #(partyW p))) (Val #sl))
    {{ (tv' : ledger.Table) (gm' : GMap ledger.HtlcKey ledger.entry), RET #tv';
        ownTable GF tv' gm' ∗ sl ↦*{dq} gus ∗ ⌜TableRel f gm' (t.apply p us)⌝ }} := by
  haveI : go.IntoValInj ledger.HtlcKey := htlcKey_intoValInj
  wp_start as ⟨Ht, Hs⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have hlen := hus.length_eq
  ihave IH : iprop(∃ (iv : w64) (tc : ledger.Table) (gc : GMap ledger.HtlcKey ledger.entry)
      (uv : ledger.Update),
      "i" ∷ i_ptr ↦ iv ∗ "t" ∷ t_ptr ↦ tc ∗ "Ht" ∷ ownTable GF tc gc ∗ "u" ∷ u_ptr ↦ uv ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z sl.len⌝ ∗
      "%Hr" ∷ ⌜TableRel f gc (t.apply p (us.take (sint.Z iv).toNat))⌝) $$ [i t Ht u]
  · iexists _, _, _, _
    iframe
    ipureintro
    refine ⟨⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩, ?_⟩
    simpa [Table.apply] using hr
  wp_for IH
  by_cases live : sint.Z iv < sint.Z sl.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < us.length := by rw [← hlen, Hlen.1]; word
    have hj' : (sint.Z iv).toNat < gus.length := by rw [hlen]; exact hj
    have hrel := hus.get hj' hj
    simp only [List.get_eq_getElem] at hrel
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index sl (sint.Z iv) gus dq gus[(sint.Z iv).toNat] Hi.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact List.getElem?_eq_getElem hj'
    have hremj := hrem _ hj
    have htake : us.take ((sint.Z iv).toNat + 1) = us.take (sint.Z iv).toNat ++ [us[(sint.Z iv).toNat]] :=
      List.take_succ_eq_append_getElem hj
    have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    generalize hT : t.apply p (us.take (sint.Z iv).toNat) = T at Hr hremj
    have happ : t.apply p (us.take ((sint.Z iv).toNat + 1)) = Table.apply1 p T us[(sint.Z iv).toNat] := by
      rw [htake, Table.apply_snoc, hT]
    clear htake hT
    generalize us[(sint.Z iv).toNat] = lu at hrel hremj happ
    generalize gus[(sint.Z iv).toNat] = gu at hrel ⊢
    obtain ⟨hk, hid, hidlt, hadd⟩ := hrel
    obtain ⟨kind, id, lock⟩ := lu
    cases kind
    · obtain ⟨hl, ha, halt⟩ := hadd rfl
      simp only at hk hid hidlt hl ha halt happ
      rw [decide_eq_true (by rw [hk]; rfl)]
      wp_auto
      rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"set")]
      wp_auto
      wp_apply (wpSet tc gc _ _) $$ Ht as %tc' Ht'
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      rw [hnext, happ, hid, hl, ha]
      exact Hr.add p id lock hidlt halt
    · simp only at hk hid hidlt happ hremj
      have hheld := hremj (by decide)
      have hlook := Hr.lookup p.other id hidlt
      unfold entryOf at hlook
      rw [if_neg hheld] at hlook
      rw [decide_eq_false (by rw [hk]; simp [kindW] <;> decide)]
      wp_auto
      rw [decide_eq_true (by rw [hk]; rfl)]
      wp_auto
      rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Party.ty) (m := go!"Other")]
      wp_auto
      wp_apply (wpOther p)
      rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"with")]
      wp_auto
      wp_apply (wpWith tc gc _ _) $$ Ht as %tc' Ht'
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      rw [hnext, happ, hid]
      have hk' : (⟨partyW p.other, BitVec.ofNat 64 id⟩ : ledger.HtlcKey) = gkey p.other id := rfl
      rw [hk', hlook]
      exact Hr.with p.other id .fulfilled hidlt (by decide) hheld _ hlook
    · simp only at hk hid hidlt happ hremj
      have hheld := hremj (by decide)
      have hlook := Hr.lookup p.other id hidlt
      unfold entryOf at hlook
      rw [if_neg hheld] at hlook
      rw [decide_eq_false (by rw [hk]; simp [kindW] <;> decide)]
      wp_auto
      rw [decide_eq_false (by rw [hk]; simp [kindW] <;> decide)]
      wp_auto
      rw [decide_eq_true (by rw [hk]; rfl)]
      wp_auto
      rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Party.ty) (m := go!"Other")]
      wp_auto
      wp_apply (wpOther p)
      rw [MethodUnfold.method_unfold (t := go.GoType.PointerType ledger.Table.ty) (m := go!"with")]
      wp_auto
      wp_apply (wpWith tc gc _ _) $$ Ht as %tc' Ht'
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      rw [hnext, happ, hid]
      have hk' : (⟨partyW p.other, BitVec.ofNat 64 id⟩ : ledger.HtlcKey) = gkey p.other id := rfl
      rw [hk', hlook]
      exact Hr.with p.other id .failed hidlt (by decide) hheld _ hlook
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hend : (sint.Z iv).toNat = us.length := by rw [← hlen, Hlen.1]; word
    rw [hend, List.take_length] at Hr
    iapply HΦ
    iframe
    ipureintro
    exact Hr


/-- Whether `Table.sum` counts an entry with status `s`. -/
def sumPred (live fulfilled : Bool) (s : Status) : Bool :=
  (live && s == .live) || (fulfilled && s == .fulfilled)

theorem wpSum (f : Funding) (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry) (t : Table)
    (hr : TableRel f gm t) (p : Party) (live fulfilled : Bool) :
    {{ ownTable GF tv gm }}
      (App (App (App (Val (tv @!! ledger.Table.ty @!! go!"sum")) (Val #(partyW p))) (Val #live))
        (Val #fulfilled))
    {{ RET #(BitVec.ofNat 64 (lsum (fun i s => if sumPred live fulfilled s then f.amt ⟨p, i⟩ else 0)
        (t.col p))); True }} := by
  haveI : go.IntoValInj ledger.HtlcKey := htlcKey_intoValInj
  wp_start as Ht
  wp_auto
  let G : ledger.HtlcKey → Nat := fun k => match gm !! k with
    | some e => if k.Offerer' = partyW p ∧ ((live && e.status' == statusW .live) ||
        (fulfilled && e.status' == statusW .fulfilled)) then e.amount'.toNat else 0
    | none => 0
  unfold ownTable
  icases Ht with (⟨%hnil, %hgm⟩ | #Hm)
  · rw [hnil]
    wp_apply wp_forRange_nil
    have h0 := keys_sum hr p [] List.nodup_nil (by simp [hgm]) (fun _ => 0)
      (fun i s => if sumPred live fulfilled s then f.amt ⟨p, i⟩ else 0) (fun i => by simp [sumPred])
      (by intro k hk; simp [hgm] at hk)
    simp only [List.map_nil, List.sum_nil] at h0
    rw [← h0]
    iapply HΦ
    itrivial
  · wp_apply (wp_map_for_range (fun keys i => iprop(
        "n" ∷ n_ptr ↦ BitVec.ofNat 64 ((keys.take i.toNat).map G).sum ∗
        "e" ∷ (∃ ev : ledger.entry, e_ptr ↦ ev) ∗ "k" ∷ (∃ kv : ledger.HtlcKey, k_ptr ↦ kv) ∗
        "fulfilled" ∷ fulfilled_ptr ↦ fulfilled ∗ "live" ∷ live_ptr ↦ live ∗
        "p" ∷ p_ptr ↦ partyW p ∗ "%Hi" ∷ ⌜0 ≤ i⌝))) $$ Hm
    iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
    isplitl [n e k fulfilled live p]
    · simp only [Int.toNat_zero, List.take_zero, List.map_nil, List.sum_nil]
      iframe
      isplitl [e]
      · iexists _; iframe
      isplitl [k]
      · iexists _; iframe
      ipureintro; rfl
    isplitl []
    · imodintro
      iintro %i %key %v ⟨%Hk, %Hlook⟩ ⟨n, ⟨%ev, e⟩, ⟨%kv, k⟩, fulfilled, live, p, %Hi⟩
      have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
        rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hk]; rfl
      wp_auto
      wp_if_destruct
      · have hoff := Hif
        have hv := hr.lookup_key key p hoff
        rw [Hlook] at hv
        unfold entryOf at hv
        split_ifs at hv with habs
        obtain rfl := Option.some.inj hv
        have hlt := hr.amt p _ habs
        generalize hs : t.status ⟨p, key.ID'.toNat⟩ = st at habs hlt Hlook
        generalize f.amt ⟨p, key.ID'.toNat⟩ = a at hlt Hlook
        have hGk : G key = if sumPred live fulfilled st then a else 0 := by
          simp only [G, Hlook, hoff, true_and]
          cases st <;> cases live <;> cases fulfilled <;>
            simp [sumPred, statusW, Nat.mod_eq_of_lt hlt] <;> first | contradiction | omega
        rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hGk]
        clear hGk Hlook hs
        cases st
        · exact absurd rfl habs
        all_goals cases live <;> cases fulfilled <;> simp only [sumPred, statusW] at *
        all_goals (repeat' wp_if_destruct)
        all_goals (try wp_auto)
        all_goals
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          simp +decide only [ite_true, ite_false, Nat.add_zero, BitVec.ofNat_add]
          iframe
          isplitl [e]
          · iexists _; iframe
          isplitl [k]
          · iexists _; iframe
          ipureintro; omega
      · have hG0 : G key = 0 := by
          simp only [G, Hlook]
          rw [if_neg (fun h => Hif h.1)]
        unfold forMapPostcondition
        ileft
        isplitr
        · ipureintro; rfl
        rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hG0,
          Nat.add_zero]
        iframe
        isplitl [e]
        · iexists _; iframe
        isplitl [k]
        · iexists _; iframe
        ipureintro; omega
    · iintro ⟨n, -, -, -, -, -, -⟩ -
      wp_auto
      have hall : (keys.map G).sum = lsum (fun i s => if sumPred live fulfilled s then f.amt ⟨p, i⟩ else 0)
          (t.col p) := by
        apply keys_sum hr p keys Hnd Hmem G _ (fun i => by simp [sumPred])
        intro k hk
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hk
        by_cases ho : k.Offerer' = partyW p
        · have hv := hr.lookup_key k p ho
          rw [he] at hv
          unfold entryOf at hv
          split_ifs at hv with habs
          obtain rfl := Option.some.inj hv
          simp only [G, he, ho, _root_.true_and, if_true]
          have hlt := hr.amt p _ habs
          generalize t.status ⟨p, k.ID'.toNat⟩ = st at habs ⊢
          cases st <;> cases live <;> cases fulfilled <;>
            simp [sumPred, statusW, Nat.mod_eq_of_lt hlt] <;> first | contradiction | omega
        · simp only [G, he, ho, _root_.false_and, if_false]
      rw [show (gm.size : Int).toNat = keys.length by omega, List.take_length, hall]
      iapply HΦ
      itrivial


theorem wpLiveCount (f : Funding) (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry)
    (t : Table) (hr : TableRel f gm t) (p : Party) :
    {{ ownTable GF tv gm }}
      (App (Val (tv @!! ledger.Table.ty @!! go!"liveCount")) (Val #(partyW p)))
    {{ RET #(BitVec.ofNat 64 (lsum (fun _ s => if s == .live then 1 else 0) (t.col p))); True }} := by
  haveI : go.IntoValInj ledger.HtlcKey := htlcKey_intoValInj
  wp_start as Ht
  wp_auto
  let G : ledger.HtlcKey → Nat := fun k => match gm !! k with
    | some e => if k.Offerer' = partyW p ∧ e.status' = statusW .live then 1 else 0
    | none => 0
  unfold ownTable
  icases Ht with (⟨%hnil, %hgm⟩ | #Hm)
  · rw [hnil]
    wp_apply wp_forRange_nil
    have h0 := keys_sum hr p [] List.nodup_nil (by simp [hgm]) (fun _ => 0)
      (fun _ s => if s == .live then 1 else 0) (fun i => by simp)
      (by intro k hk; simp [hgm] at hk)
    simp only [List.map_nil, List.sum_nil] at h0
    rw [← h0]
    iapply HΦ
    itrivial
  · wp_apply (wp_map_for_range (fun keys i => iprop(
        "n" ∷ n_ptr ↦ BitVec.ofNat 64 ((keys.take i.toNat).map G).sum ∗
        "e" ∷ (∃ ev : ledger.entry, e_ptr ↦ ev) ∗ "k" ∷ (∃ kv : ledger.HtlcKey, k_ptr ↦ kv) ∗
        "p" ∷ p_ptr ↦ partyW p ∗ "%Hi" ∷ ⌜0 ≤ i⌝))) $$ Hm
    iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
    isplitl [n e k p]
    · simp only [Int.toNat_zero, List.take_zero, List.map_nil, List.sum_nil]
      iframe
      isplitl [e]
      · iexists _; iframe
      isplitl [k]
      · iexists _; iframe
      ipureintro; rfl
    isplitl []
    · imodintro
      iintro %i %key %v ⟨%Hk, %Hlook⟩ ⟨n, ⟨%ev, e⟩, ⟨%kv, k⟩, p, %Hi⟩
      have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
        rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hk]; rfl
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      wp_auto
      by_cases hoff : key.Offerer' = partyW p
      · have hv := hr.lookup_key key p hoff
        rw [Hlook] at hv
        unfold entryOf at hv
        split_ifs at hv with habs
        obtain rfl := Option.some.inj hv
        have hGk : G key = if t.status ⟨p, key.ID'.toNat⟩ = .live then 1 else 0 := by
          simp only [G, Hlook, hoff, _root_.true_and]
          by_cases hl : t.status ⟨p, key.ID'.toNat⟩ = .live
          · simp [hl]
          · rw [if_neg (fun h => hl (statusW_inj h)), if_neg hl]
        rw [hGk]
        clear hGk Hlook
        generalize t.status ⟨p, key.ID'.toNat⟩ = st at habs ⊢
        rw [decide_eq_true hoff]
        cases st
        · exact absurd rfl habs
        all_goals simp only [statusW] at *
        all_goals (repeat' wp_if_destruct)
        all_goals (try wp_auto)
        all_goals
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          simp +decide only [ite_true, ite_false, Nat.add_zero, BitVec.ofNat_add]
          iframe
          isplitl [e]
          · iexists _; iframe
          isplitl [k]
          · iexists _; iframe
          ipureintro; omega
      · have hG0 : G key = 0 := by
          simp only [G, Hlook]
          rw [if_neg (fun h => hoff h.1)]
        rw [hG0, Nat.add_zero, decide_eq_false hoff]
        wp_auto
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe
        isplitl [e]
        · iexists _; iframe
        isplitl [k]
        · iexists _; iframe
        ipureintro; omega
    · iintro ⟨n, -, -, -, -⟩ -
      wp_auto
      have hall : (keys.map G).sum = lsum (fun _ s => if s == .live then 1 else 0) (t.col p) := by
        apply keys_sum hr p keys Hnd Hmem G _ (fun i => by simp)
        intro k hk
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hk
        by_cases ho : k.Offerer' = partyW p
        · have hv := hr.lookup_key k p ho
          rw [he] at hv
          unfold entryOf at hv
          split_ifs at hv with habs
          obtain rfl := Option.some.inj hv
          simp only [G, he, ho, _root_.true_and, if_true]
          by_cases hl : t.status ⟨p, k.ID'.toNat⟩ = .live
          · simp [hl]
          · rw [if_neg (fun h => hl (statusW_inj h))]; simp [hl]
        · simp only [G, he, ho, _root_.false_and, if_false]
      rw [show (gm.size : Int).toNat = keys.length by omega, List.take_length, hall]
      iapply HΦ
      itrivial


theorem wpNextID (f : Funding) (tv : ledger.Table) (gm : GMap ledger.HtlcKey ledger.entry)
    (t : Table) (hr : TableRel f gm t) (p : Party) :
    {{ ownTable GF tv gm }}
      (App (Val (tv @!! ledger.Table.ty @!! go!"NextID")) (Val #(partyW p)))
    {{ RET #(BitVec.ofNat 64 (lsum (fun _ s => if s != .absent then 1 else 0) (t.col p))); True }} := by
  haveI : go.IntoValInj ledger.HtlcKey := htlcKey_intoValInj
  wp_start as Ht
  wp_auto
  let G : ledger.HtlcKey → Nat := fun k => match gm !! k with
    | some _ => if k.Offerer' = partyW p then 1 else 0
    | none => 0
  unfold ownTable
  icases Ht with (⟨%hnil, %hgm⟩ | #Hm)
  · rw [hnil]
    wp_apply wp_forRange_nil
    have h0 := keys_sum hr p [] List.nodup_nil (by simp [hgm]) (fun _ => 0)
      (fun _ s => if s != .absent then 1 else 0) (fun i => by simp)
      (by intro k hk; simp [hgm] at hk)
    simp only [List.map_nil, List.sum_nil] at h0
    rw [← h0]
    iapply HΦ
    itrivial
  · wp_apply (wp_map_for_range (fun keys i => iprop(
        "n" ∷ n_ptr ↦ BitVec.ofNat 64 ((keys.take i.toNat).map G).sum ∗
        "k" ∷ (∃ kv : ledger.HtlcKey, k_ptr ↦ kv) ∗
        "p" ∷ p_ptr ↦ partyW p ∗ "%Hi" ∷ ⌜0 ≤ i⌝))) $$ Hm
    iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
    isplitl [n k p]
    · simp only [Int.toNat_zero, List.take_zero, List.map_nil, List.sum_nil]
      iframe
      isplitl [k]
      · iexists _; iframe
      ipureintro; rfl
    isplitl []
    · imodintro
      iintro %i %key %v ⟨%Hk, %Hlook⟩ ⟨n, ⟨%kv, k⟩, p, %Hi⟩
      have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
        rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hk]; rfl
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      wp_auto
      by_cases hoff : key.Offerer' = partyW p
      · have hGk : G key = 1 := by simp only [G, Hlook, hoff, if_true]
        rw [hGk, decide_eq_true hoff]
        wp_auto
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        rw [BitVec.ofNat_add]
        iframe
        isplitl [k]
        · iexists _; iframe
        ipureintro; omega
      · have hG0 : G key = 0 := by simp only [G, Hlook, hoff, if_false]
        rw [hG0, Nat.add_zero, decide_eq_false hoff]
        wp_auto
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe
        isplitl [k]
        · iexists _; iframe
        ipureintro; omega
    · iintro ⟨n, -, -, -⟩ -
      wp_auto
      have hall : (keys.map G).sum = lsum (fun _ s => if s != .absent then 1 else 0) (t.col p) := by
        apply keys_sum hr p keys Hnd Hmem G _ (fun i => by simp)
        intro k hk
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hk
        by_cases ho : k.Offerer' = partyW p
        · have hv := hr.lookup_key k p ho
          rw [he] at hv
          unfold entryOf at hv
          split_ifs at hv with habs
          simp [G, he, ho, habs]
        · simp only [G, he, ho, if_false]
      rw [show (gm.size : Int).toNat = keys.length by omega, List.take_length, hall]
      iapply HΦ
      itrivial


end
end PqGoose
end Perennial
