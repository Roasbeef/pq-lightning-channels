import PqGoose.Script.LeafHash
import PqGoose.Script.PathPure
/-!
  # `pqscript.Tree.subtree` with a target, and `Tree.Proof`

  Checked claims:

  * `wpSubtreePath`: for any target, the translated `subtree` called with a
    nil path returns `rootRange` of the range and a fresh slice holding
    `pathRange`, the sibling hashes from the target up to the range's
    root, given `LeafHashSpec`.
  * `wpProof`: the translated `Tree.Proof(r, i)` returns btclean's
    `MerkleProof.encode` of leaf `i`'s version and its `pathRange` over all
    the leaves, for fewer than 2^56 leaves.
  * `rootLeaves_balanced`, `proofLeaves_balanced`: that root and that path
    are the ones btclean's `TapTree.root` and `TapTree.paths` give the
    balanced tree over the leaves, each leaf under `leafKeyOf`.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions]

/-- The Go form of a list of 32-byte hashes. -/
noncomputable def hashArrays (hs : List (List UInt8)) : List (GoArray w8 32) :=
  hs.map (fun h => array.mk 32 (ofU8 h))

set_option hygiene false in
/-- Append the child path `$p` (held by `$H`) to the nil path, then the
sibling hash, in one arm of the `subtree` switch. -/
macro "path_append" p:term:max H:ident : tactic => `(tactic| (
  try wp_auto
  wp_apply (wp_slice_append (V := GoArray w8 32) (t := go.ArrayType 32 go.byte) slice.nil []
    $p _ (DFrac.own 1)) $$ [$H:ident] as %p1 ⟨Hp1, Hp1c, -⟩
  · iframe
    isplitr
    · iexact Hnil
    iexact Hcap
  try wp_auto
  wp_apply wp_slice_literal (V := GoArray w8 32) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  try wp_auto
  wp_apply (wp_slice_append (V := GoArray w8 32) (t := go.ArrayType 32 go.byte) p1 _ _ _
    (DFrac.own 1)) $$ [Hp1 Hp1c Hlit] as %p2 ⟨Hp2, Hp2c, -⟩
  · iframe))

set_option hygiene false in
/-- The end of `subtree` past the switch: the branch hash of the two
children, and the path, against `hsplit`. -/
macro "subtree_tail" : tactic => `(tactic| (
  try wp_auto
  wp_apply (wpTapBranchHash Sum _ _ (by simp [hL]) (by simp [hL]))
  try wp_auto
  rw [toU8_ofU8, toU8_ofU8, ← _root_.PqGoose.Script.rootRange_split _ _ _ hk2, hsplit]
  iapply HΦ
  simp only [hashArrays, List.map_append, List.map_cons, List.map_nil, List.nil_append]
  iframe))

set_option hygiene false in
/-- The end of `subtree` when the target is outside the range: the path
stays nil. -/
macro "path_none" : tactic => `(tactic| (
  try wp_auto
  wp_apply (wpTapBranchHash Sum _ _ (by simp [hL]) (by simp [hL]))
  try wp_auto
  rw [toU8_ofU8, toU8_ofU8, ← _root_.PqGoose.Script.rootRange_split _ _ _ hk2, hsplit]
  iapply HΦ
  simp only [hashArrays, List.map_nil]
  isplitr
  · iexact Hnil
  iexact Hcap))

omit [encoding.binary.Assumptions] in
theorem wpSubtreePath (Sum : Sum256Contract GF) (tv : pqscript.Tree) (rv : pqscript.Rule) (n : Nat)
    (lh : Nat → List UInt8) (hlh : ∀ i, (lh i).length = 32)
    (P : IProp GF) (HL : LeafHashSpec GF P tv rv n lh) (hn63 : n < 2 ^ 62) (target : w64)
    (lo hi : w64) (hlo : 0 ≤ sint.Z lo) (hhi : sint.Z lo < sint.Z hi) (hn : sint.Z hi ≤ n) :
    {{ (isPkgInit pkg_id.bytes ∗ □ P : IProp GF) }}
      (App (App (App (App (App (Val (tv @!! pqscript.Tree.ty @!! go!"subtree")) (Val #rv))
        (Val #lo)) (Val #hi)) (Val #target)) (Val #slice.nil))
    {{ (p : GoSlice), RET (PairV #(array.mk 32 (ofU8 (_root_.PqGoose.Script.rootRange lh
          (sint.Z lo).toNat (sint.Z hi - sint.Z lo).toNat)) : GoArray w8 32) #p);
        p ↦* hashArrays (_root_.PqGoose.Script.pathRange lh (sint.Z lo).toNat
          (sint.Z hi - sint.Z lo).toNat (sint.Z target)) ∗
        ownSliceCap (GoArray w8 32) p (DFrac.own 1) }} := by
  generalize hk : (sint.Z hi - sint.Z lo).toNat = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
  wp_start as #HP
  wp_auto
  wp_if_destruct
  · rw [method_unfold]
    wp_auto
    wp_apply (HL lo hlo (by omega))
    · iexact HP
    try wp_auto
    have hk1 : k = 1 := by
      rw [← hk]; have : sint.Z (hi - lo) = sint.Z hi - sint.Z lo := by word
      rw [← this, Hif]; rfl
    rw [hk1, _root_.PqGoose.Script.rootRange_one, _root_.PqGoose.Script.pathRange_one]
    ihave Hnil := ownSlice_nil (V := GoArray w8 32) (GF := GF) (DFrac.own 1)
    ihave Hcap := ownSliceCap_nil (V := GoArray w8 32) (GF := GF)
    iapply HΦ
    simp only [hashArrays, List.map_nil]
    isplitl
    · iexact Hnil
    iexact Hcap
  have hk2 : 2 ≤ k := by
    rw [← hk]
    have : sint.Z hi - sint.Z lo ≠ 1 := by
      intro h; apply Hif; word
    omega
  have hmid : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) = sint.Z lo + (k / 2 : Nat) := by
    have h3 : sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) =
        sint.Z lo + (sint.Z hi - sint.Z lo) / 2 := by
      word
    rw [h3]; omega
  rw [method_unfold]
  wp_auto
  wp_apply (ih (k / 2) (by omega) lo (lo + BitVec.sdiv (hi - lo) (W64 2)) hlo
    (by omega) (by omega) (by omega)) as %lp ⟨Hlp, Hlpc⟩
  · iexact HP
  rw [method_unfold]
  try wp_auto
  wp_apply (ih (k - k / 2) (by omega) (lo + BitVec.sdiv (hi - lo) (W64 2)) hi
    (by omega) (by omega) hn (by omega)) as %rp ⟨Hrp, Hrpc⟩
  · iexact HP
  try wp_auto
  have hmid' : (sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2))).toNat = (sint.Z lo).toNat + k / 2 := by
    omega
  have hL := _root_.PqGoose.Script.rootRange_length lh hlh
  have hlo' : (((sint.Z lo).toNat : Nat) : Int) = sint.Z lo := by omega
  have hsplit := _root_.PqGoose.Script.pathRange_split lh (sint.Z lo).toNat k (sint.Z target) hk2
  rw [hlo'] at hsplit
  rw [hmid']
  ihave Hnil := ownSlice_nil (V := GoArray w8 32) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := GoArray w8 32) (GF := GF)
  wp_if_destruct
  · wp_if_destruct
    · -- The target is in the left half.
      have c2 : sint.Z target < sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) :=
        of_decide_eq_true Hif.symm
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hsplit
      path_append lp Hlp
      subtree_tail
    · have c2 : ¬ sint.Z target < sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) :=
        by intro h; apply Hif; rw [decide_eq_true h]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hsplit
      try wp_auto
      wp_if_destruct
      · try wp_auto
        wp_if_destruct
        · -- The target is in the right half.
          have c3 : sint.Z target < sint.Z hi := of_decide_eq_true Hif.symm
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hsplit
          path_append rp Hrp
          subtree_tail
        · have c3 : ¬ sint.Z target < sint.Z hi := by intro h; apply Hif; rw [decide_eq_true h]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hsplit
          path_none
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hsplit
        path_none
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hsplit
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_if_destruct
      · exfalso; have c3 : sint.Z target < sint.Z hi := of_decide_eq_true Hif.symm; omega
      · path_none
    · path_none

/-- `t.Proof(r, i)` returns the rule BL8 Merkle proof for leaf `i`: the
leaf's version, then the sibling hashes from the leaf up to the root. It is
not a BIP 341 control block, which also carries a parity bit and an
internal key. -/
theorem wpProof (Sum : Sum256Contract GF) (tv : pqscript.Tree) (rv : pqscript.Rule)
    (lvs : List pqscript.Leaf) (rss : List (List _root_.PqGoose.Script.Req))
    (hsmall : ∀ rs ∈ rss, (_root_.PqGoose.Script.leafScript rs).length < 2 ^ 62)
    (hn : lvs.length < 2 ^ 56) (i : w64) (hi0 : 0 ≤ sint.Z i) (hi : sint.Z i < lvs.length) :
    {{ (isPkgInit pkg_id.bytes ∗ □ LeavesP tv lvs rss : IProp GF) }}
      (App (App (Val (tv @!! pqscript.Tree.ty @!! go!"Proof")) (Val #rv)) (Val #i))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Script.Pq.MerkleProof.encode
          ⟨UInt8.ofBitVec (leafVersion rv ((lvs[(sint.Z i).toNat]?.map (·.Kind')).getD (W8 0))),
           _root_.PqGoose.Script.pathRange (leafHashOf rv lvs rss) 0 lvs.length (sint.Z i)⟩) ∗
        ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as #HP
  ihave #HP2 := HP
  iunfold LeavesP at HP2
  icases HP2 with ⟨#Hbin, #Hl, #Hrep⟩
  ihave %Hlen := ownSlice_len $$ Hl
  have hlen : sint.Z tv.Leaves'.len = lvs.length := by
    have := Hlen.1; rw [show sint.nat tv.Leaves'.len = (sint.Z tv.Leaves'.len).toNat from rfl] at this
    omega
  wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpSubtreePath Sum tv rv lvs.length (leafHashOf rv lvs rss) (leafHashOf_length rv lvs rss)
    (LeavesP tv lvs rss) (wpLeafHash Sum tv rv lvs rss hsmall) (by omega) i (W64 0) tv.Leaves'.len
    (by decide) (by rw [hlen]; simp; omega) (by omega)) as %p ⟨Hp, Hpc⟩
  · iexact HP
  try wp_auto
  have h0 : (sint.Z tv.Leaves'.len - sint.Z (W64 0)).toNat = lvs.length := by
    rw [hlen, show sint.Z (W64 0) = 0 from rfl]; simp
  have h00 : (sint.Z (W64 0)).toNat = 0 := rfl
  rw [h0]
  set path := _root_.PqGoose.Script.pathRange (leafHashOf rv lvs rss) 0 lvs.length (sint.Z i)
    with hpath
  have hpl : path.length ≤ lvs.length := by
    have := _root_.PqGoose.Script.pathRange_length_le (leafHashOf rv lvs rss) (sint.Z i)
      lvs.length 0
    simpa [hpath] using this
  ihave %Hpl := ownSlice_len $$ Hp
  have hplen : sint.Z p.len = path.length := by
    have := Hpl.1
    simp only [hashArrays, List.length_map] at this
    rw [show sint.nat p.len = (sint.Z p.len).toNat from rfl] at this
    have := Hpl.2
    omega
  have hcap : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 1 + W64 32 * p.len) := by
    refine ⟨by decide, ?_⟩
    rw [show sint.Z (W64 0) = 0 from rfl]
    have : sint.Z p.len < 2 ^ 56 := by omega
    word
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 1 + W64 32 * p.len) hcap) as %sl ⟨Hb, Hbc, -⟩
  try wp_auto
  have hj : (sint.Z i).toNat < lvs.length := by omega
  rw [ite_eq_left ⟨hi0, by omega⟩]
  icases ownSlice_elem_acc (sint.Z i) lvs[(sint.Z i).toNat] tv.Leaves' DFrac.discard lvs hi0
    (List.getElem?_eq_getElem hj) $$ Hl with ⟨Hel, -⟩
  icases (pqscript.Leaf.Leaf_access_load_Kind (GF := GF) _ lvs[(sint.Z i).toNat]
    DFrac.discard).access_strict $$ Hel with ⟨Hk, -⟩
  wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpLeafVersion rv _)
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  try wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) _ _ _ _ (DFrac.own 1))
    $$ [Hb Hbc Hlit] as %sb ⟨Hb, Hbc, -⟩
  · iframe
  try wp_auto
  have hph : ∀ x ∈ path, x.length = 32 :=
    _root_.PqGoose.Script.pathRange_hash_length _ (leafHashOf_length rv lvs rss) _ _ _
  set v := leafVersion rv lvs[(sint.Z i).toNat].Kind' with hv
  ihave IH : iprop(∃ (iv : w64) (bcur : GoSlice),
      "i" ∷ i_ptr ↦ iv ∗ "b" ∷ b_ptr ↦ bcur ∗
      "Hb" ∷ bcur ↦* ofU8 (UInt8.ofBitVec v :: (path.take (sint.Z iv).toNat).flatten) ∗
      "Hbc" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z p.len⌝) $$ [i b Hb Hbc]
  · iexists _, _
    iframe
    rw [show sint.Z (W64 0) = 0 from rfl]
    simp only [Int.toNat_zero, List.take_zero, List.flatten_nil, List.replicate_zero,
      List.nil_append, ofU8, List.map_cons, List.map_nil]
    iframe
    ipureintro
    exact ⟨le_refl 0, Hpl.2⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z p.len
  · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z p.len :=
      ⟨by word, by word⟩
    simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < path.length := by omega
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index p (sint.Z iv) (hashArrays path) (DFrac.own 1)
      (array.mk 32 (ofU8 path[(sint.Z iv).toNat])) Hi.1 $$ [Hp] as Hp
    · iframe; ipureintro
      simp [hashArrays, List.getElem?_map, List.getElem?_eq_getElem hj]
    try wp_auto
    rw [slice_arrayIndexRef_zero32]
    have hl32 := hph _ (List.getElem_mem hj)
    ihave Hsh := slice_array (GF := GF) _ 32 (array.mk 32 (ofU8 path[(sint.Z iv).toNat]))
      (by simp [hl32]) $$ h
    wp_apply (wp_slice_append (V := w8) (t := go.byte) _ _ _ _ (DFrac.own 1))
      $$ [Hb Hbc Hsh] as %b2 ⟨Hb2, Hbc2, -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists _, _
    iframe
    rw [hnext, List.take_succ_eq_append_getElem hj, List.flatten_append, List.flatten_singleton,
      ← List.cons_append, ofU8_append]
    isplitl [Hb2]
    · iexact Hb2
    ipureintro
    exact hbnd
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hend : (sint.Z iv).toNat = path.length := by omega
    rw [hend, List.take_length]
    iapply HΦ
    have hk : (lvs[(sint.Z i).toNat]?.map (·.Kind')).getD (W8 0) = lvs[(sint.Z i).toNat].Kind' := by
      simp [List.getElem?_eq_getElem hj]
    simp only [BtcLean.Script.Pq.MerkleProof.encode, hk]
    iframe

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
/-- The root `wpRootLeaves` gives is the root of btclean's balanced tree over
the leaves, each under its `leafKeyOf`. -/
theorem rootLeaves_balanced (rv : pqscript.Rule) (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) (hn : 1 ≤ lvs.length) :
    ∃ t, LeanScript.TapTree.balanced (List.range lvs.length) = some t ∧
      LeanScript.TapTree.root (leafKeyOf rv lvs rss) t =
        _root_.PqGoose.Script.rootRange (leafHashOf rv lvs rss) 0 lvs.length :=
  _root_.PqGoose.Script.rootRange_balanced (leafKeyOf rv lvs rss) lvs.length hn

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
/-- The path `wpProof` gives leaf `j` is the path btclean's `TapTree.paths`
gives it in the balanced tree over the leaves. -/
theorem proofLeaves_balanced (rv : pqscript.Rule) (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) (hn : 1 ≤ lvs.length) :
    ∃ t, LeanScript.TapTree.balanced (List.range lvs.length) = some t ∧
      LeanScript.TapTree.paths (leafKeyOf rv lvs rss) t =
        (List.range lvs.length).map (fun j : Nat =>
          (j, _root_.PqGoose.Script.pathRange (leafHashOf rv lvs rss) 0 lvs.length (j : Int))) :=
  _root_.PqGoose.Script.paths_balanced (leafKeyOf rv lvs rss) lvs.length hn

end

end PqGoose
end Perennial
