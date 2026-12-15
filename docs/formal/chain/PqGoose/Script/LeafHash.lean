import PqGoose.Script.Leaf
import PqGoose.Script.Tree
/-!
  # `pqscript.Tree.LeafHash`, and `Tree.Root` without a leaf-hash hypothesis

  Checked claims:

  * `wpLeafVersion`: `Rule.LeafVersion` returns the ECC leaf version for
    kind 0 and the PQC leaf version otherwise.
  * `wpLeafHash`: the translated `Tree.LeafHash` returns `leafHashOf`, the
    TapLeaf hash of each leaf's version and Lean script, when the tree's
    leaves and their requirements are held read-only (`LeavesP`). This is
    the `LeafHashSpec` that `wpSubtree` and `wpRoot` take as a hypothesis.
  * `wpRootLeaves`: `wpRoot` with that hypothesis discharged, so the
    translated `Root` returns `rootRange` of the leaves' TapLeaf hashes
    under the `sha256.Sum256` contract alone.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions]

/-- `r.LeafVersion(k)` is the ECC leaf version for kind 0 and the PQC leaf
version otherwise. -/
noncomputable def leafVersion (rv : pqscript.Rule) (k : w8) : w8 :=
  if k = W8 0 then rv.ECCLeafVersion' else rv.PQCLeafVersion'

omit [encoding.binary.Assumptions] [bytes.Assumptions] in
/-- `r.LeafVersion(k)` returns `leafVersion r k`. -/
theorem wpLeafVersion (rv : pqscript.Rule) (k : w8) :
    {{ (True : IProp GF) }}
      (App (Val (rv @!! pqscript.Rule.ty @!! go!"LeafVersion")) (Val #k))
    {{ RET #(leafVersion rv k); True }} := by
  wp_start as -
  wp_auto
  wp_if_destruct
  · try wp_auto
    simp only [leafVersion, ↓reduceIte]
    iapply HΦ; itrivial
  · try wp_auto
    simp only [leafVersion, Hif, ↓reduceIte]
    iapply HΦ; itrivial

/-- A Go slice of leaves holds a Lean list of leaves' requirement lists: each
leaf's `Reqs` slice is held read-only and holds its list. -/
noncomputable def LeavesRep (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) : IProp GF :=
  iprop(⌜lvs.length = rss.length⌝ ∗
    [∗list] p ∈ lvs.zip rss, ∃ gs, p.1.Reqs' ↦*□ gs ∗ ReqsRep gs p.2)

instance LeavesRep_persistent (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) : Persistent (LeavesRep (GF := GF) lvs rss) := by
  unfold LeavesRep; infer_instance

/-- Leaf `i`'s version, from the rule and its kind, and `leafScript` of its
requirements: the key under which `rootLeaves_balanced` and
`proofLeaves_balanced` relate the Go tree to btclean's `TapTree.root` and
`TapTree.paths`. It is not shown to be the key of `PqChain.Script`'s
leaves. -/
noncomputable def leafKeyOf (rv : pqscript.Rule) (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) (i : Nat) : UInt8 × List UInt8 :=
  (UInt8.ofBitVec (leafVersion rv ((lvs[i]?.map (·.Kind')).getD (W8 0))),
    _root_.PqGoose.Script.leafScript (rss.getD i []))

/-- The TapLeaf hash of leaf `i`. -/
noncomputable def leafHashOf (rv : pqscript.Rule) (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) (i : Nat) : List UInt8 :=
  BtcLean.Script.Taproot.tapLeafHash (leafKeyOf rv lvs rss i).1 (leafKeyOf rv lvs rss i).2

/-- What `LeafHash` reads: package `encoding/binary` initialised, the leaves
slice read-only, and each leaf's requirements. -/
noncomputable def LeavesP (tv : pqscript.Tree) (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) : IProp GF :=
  iprop(isPkgInit pkg_id.encoding.binary ∗ tv.Leaves' ↦*□ lvs ∗ LeavesRep lvs rss)

instance LeavesP_persistent (tv : pqscript.Tree) (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) : Persistent (LeavesP (GF := GF) tv lvs rss) := by
  unfold LeavesP; infer_instance

omit [bytes.Assumptions] in
/-- `t.LeafHash(r, i)` returns `leafHashOf` of leaf `i`: this discharges the
`LeafHashSpec` hypothesis of `wpSubtree` and `wpRoot`. -/
theorem wpLeafHash (Sum : Sum256Contract GF) (tv : pqscript.Tree) (rv : pqscript.Rule)
    (lvs : List pqscript.Leaf) (rss : List (List _root_.PqGoose.Script.Req))
    (hsmall : ∀ rs ∈ rss, (_root_.PqGoose.Script.leafScript rs).length < 2 ^ 62) :
    LeafHashSpec GF (LeavesP tv lvs rss) tv rv lvs.length (leafHashOf rv lvs rss) := by
  intro i h0 hi
  wp_start as #HP
  iunfold LeavesP at HP
  icases HP with ⟨#Hpkg, #Hl, #Hrep⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hl
  have hj : (sint.Z i).toNat < lvs.length := by omega
  have hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z tv.Leaves'.len := by
    constructor
    · exact h0
    · have := Hlen.1; rw [show sint.nat tv.Leaves'.len = (sint.Z tv.Leaves'.len).toNat from rfl] at this
      omega
  rw [ite_eq_left hb]
  wp_apply wp_load_slice_index tv.Leaves' (sint.Z i) lvs DFrac.discard lvs[(sint.Z i).toNat] h0
    $$ [] as -
  · isplitr
    · iexact Hl
    ipureintro; exact List.getElem?_eq_getElem hj
  try wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpLeafVersion rv _)
  try wp_auto
  rw [method_unfold]
  wp_auto
  iunfold LeavesRep at Hrep
  icases Hrep with ⟨%hlr, #Hls⟩
  have hj' : (sint.Z i).toNat < rss.length := by omega
  have hz : (lvs.zip rss)[(sint.Z i).toNat]? =
      some (lvs[(sint.Z i).toNat], rss[(sint.Z i).toNat]) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
  ihave #Hlf := BigSepL.bigSepL_lookup
    (Φ := fun _ p => iprop(∃ gs, p.1.Reqs' ↦*□ gs ∗ ReqsRep (GF := GF) gs p.2)) hz $$ Hls
  icases Hlf with ⟨%gs, #Hgs, #Hgr⟩
  wp_apply (wpLeafScript lvs[(sint.Z i).toNat] DFrac.discard gs rss[(sint.Z i).toNat])
    as %out ⟨Hout, -, -⟩
  · isplitr
    · iexact Hgs
    iexact Hgr
  try wp_auto
  have hs := hsmall _ (List.getElem_mem hj')
  wp_apply (wpTapLeafHash Sum out (ofU8 (_root_.PqGoose.Script.leafScript rss[(sint.Z i).toNat]))
    (DFrac.own 1) _ (by simpa using hs)) $$ [Hout] as Hout
  · iexact Hout
  try wp_auto
  have e : leafHashOf rv lvs rss (sint.Z i).toNat =
      BtcLean.Script.Taproot.tapLeafHash (UInt8.ofBitVec (leafVersion rv lvs[(sint.Z i).toNat].Kind'))
        (toU8 (ofU8 (_root_.PqGoose.Script.leafScript rss[(sint.Z i).toNat]))) := by
    simp [leafHashOf, leafKeyOf, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj']
  rw [e]
  iapply HΦ
  itrivial

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [encoding.binary.Assumptions]
  [pqscript.Assumptions] [bytes.Assumptions] in
/-- Each leaf hash is 32 bytes. -/
theorem leafHashOf_length (rv : pqscript.Rule) (lvs : List pqscript.Leaf)
    (rss : List (List _root_.PqGoose.Script.Req)) (i : Nat) :
    (leafHashOf rv lvs rss i).length = 32 := by
  simp [leafHashOf, BtcLean.Script.Taproot.tapLeafHash, BtcLean.Secp256k1.taggedHash,
    BtcLean.Sha256.sha256_length]

/-- The translated `Root` returns `rootRange` of the leaves' TapLeaf hashes,
with no hypothesis on `LeafHash`: `wpLeafHash` discharges it. -/
theorem wpRootLeaves (Sum : Sum256Contract GF) (tv : pqscript.Tree) (rv : pqscript.Rule)
    (lvs : List pqscript.Leaf) (rss : List (List _root_.PqGoose.Script.Req))
    (hsmall : ∀ rs ∈ rss, (_root_.PqGoose.Script.leafScript rs).length < 2 ^ 62)
    (hn63 : lvs.length < 2 ^ 62) (hn1 : 1 ≤ lvs.length)
    (hlen : sint.Z tv.Leaves'.len = lvs.length) :
    {{ (isPkgInit pkg_id.bytes ∗ □ LeavesP tv lvs rss : IProp GF) }}
      (App (Val (tv @!! pqscript.Tree.ty @!! go!"Root")) (Val #rv))
    {{ RET #(array.mk 32 (ofU8 (_root_.PqGoose.Script.rootRange (leafHashOf rv lvs rss) 0
          lvs.length)) : GoArray w8 32); True }} := by
  wp_start_folded as #HP
  wp_apply (wpRoot Sum tv rv lvs.length (leafHashOf rv lvs rss) (leafHashOf_length rv lvs rss)
    (LeavesP tv lvs rss) (wpLeafHash Sum tv rv lvs rss hsmall) hn63 hn1 hlen)
  · iexact HP
  iapply HΦ
  itrivial

end

end PqGoose
end Perennial
