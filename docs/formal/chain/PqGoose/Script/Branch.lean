import PqGoose.Script.Tagged
import PqGoose.Script.BranchPure
import Perennial.Proof.bytes.Compare
/-!
  # `pqscript.TapBranchHash` is BIP 341's branch hash

  Checked claims:

  * `wpTapBranchHash`: the translated `TapBranchHash` of two 32-byte arrays
    returns btclean's `tapBranchHash` of their bytes.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-- The tag `"TapBranch"` as the bytes the translation writes. -/
theorem tapBranchTag :
    ofU8 "TapBranch".toUTF8.toList = [84#8, 97#8, 112#8, 66#8, 114#8, 97#8, 110#8, 99#8, 104#8] := by
  decide +kernel

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqscript.Assumptions] [bytes.Assumptions]

set_option hygiene false in
/-- The rest of `TapBranchHash` once its children are in order: `x` at
`a_ptr` and `y` at `b_ptr`, with `htb` saying the Lean hash is the tagged
hash of `x` then `y`. -/
macro "branch_tail" x:term:max y:term:max : tactic => `(tactic| (
  try wp_auto
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 64) (by decide)) as %sl ⟨Hsl, Hcap, -⟩
  rw [slice_arrayIndexRef_zero32]
  ihave Hsx := slice_array (GF := GF) a_ptr 32 (array.mk 32 $x) (by simp [hx]) $$ Ha
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl _ (slice.mk a_ptr (W64 32) (W64 32)) $x
    (DFrac.own 1)) $$ [Hsl Hcap Hsx] as %sl1 ⟨Hsl1, Hcap1, -⟩
  · iframe
  try wp_auto
  rw [slice_arrayIndexRef_zero32]
  ihave Hsy := slice_array (GF := GF) b_ptr 32 (array.mk 32 $y) (by simp [hy]) $$ Hb
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl1 _ (slice.mk b_ptr (W64 32) (W64 32)) $y
    (DFrac.own 1)) $$ [Hsl1 Hcap1 Hsy] as %sl2 ⟨Hsl2, Hcap2, -⟩
  · iframe
  try wp_auto
  have hT := wpTaggedHash Sum "TapBranch" sl2 (List.replicate 0 (zero_val w8) ++ $x ++ $y)
    (DFrac.own 1) (by simp [hx, hy])
  rw [tapBranchTag] at hT
  wp_apply hT $$ [Hsl2] as -
  · iexact Hsl2
  try wp_auto
  rw [htb, List.replicate_zero, List.nil_append, toU8_append]
  iapply HΦ
  itrivial))

theorem wpTapBranchHash (Sum : Sum256Contract GF) (a b : List w8)
    (ha : a.length = 32) (hb : b.length = 32) :
    {{ (isPkgInit pkg_id.bytes : IProp GF) }}
      (App (App (Val #(functions pqscript.TapBranchHash []))
        (Val #(array.mk 32 a : GoArray w8 32))) (Val #(array.mk 32 b : GoArray w8 32)))
    {{ RET #(array.mk 32 (ofU8 (BtcLean.Script.Taproot.tapBranchHash (toU8 a) (toU8 b))) :
          GoArray w8 32); True }} := by
  wp_start as #Hpkg
  wp_auto
  rw [slice_arrayIndexRef_zero32, slice_arrayIndexRef_zero32]
  ihave Hsa := slice_array (GF := GF) a_ptr 32 (array.mk 32 a) (by simp [ha]) $$ a
  ihave Hsb := slice_array (GF := GF) b_ptr 32 (array.mk 32 b) (by simp [hb]) $$ b
  wp_apply (bytes.Compare.wp_proof (GF := GF) (slice.mk a_ptr (W64 32) (W64 32))
    (slice.mk b_ptr (W64 32) (W64 32)) (DFrac.own 1) (DFrac.own 1) a b) $$ [Hsa Hsb]
    as ⟨Hsa, Hsb⟩
  · iframe
  ihave Ha := array_of_slice (GF := GF) a_ptr a $$ Hsa
  ihave Hb := array_of_slice (GF := GF) b_ptr b $$ Hsb
  have hord := bytesLe_iff a b
  wp_if_destruct
  · try wp_auto
    have htb : BtcLean.Script.Taproot.tapBranchHash (toU8 a) (toU8 b) =
        BtcLean.Secp256k1.taggedHash "TapBranch" (toU8 b ++ toU8 a) := by
      have hgt := Hif
      have hf : BtcLean.Script.Taproot.bytesLe (toU8 a) (toU8 b) = false := by
        have key : ¬ go.GoStringLt a b ∧ a ≠ b := by
          unfold bytes.compareResult at hgt
          split_ifs at hgt with h1 h2
          · exact absurd hgt (by decide)
          · exact absurd hgt (by decide)
          · exact ⟨h1, h2⟩
        cases h : BtcLean.Script.Taproot.bytesLe (toU8 a) (toU8 b)
        · rfl
        · exfalso
          rcases hord.mp h with h1 | h1
          · exact key.1 h1
          · exact key.2 h1
      simp [BtcLean.Script.Taproot.tapBranchHash, hf]
    have hx := hb
    have hy := ha
    branch_tail b a
  · have htb : BtcLean.Script.Taproot.tapBranchHash (toU8 a) (toU8 b) =
        BtcLean.Secp256k1.taggedHash "TapBranch" (toU8 a ++ toU8 b) := by
      have hle := Hif
      have ht : BtcLean.Script.Taproot.bytesLe (toU8 a) (toU8 b) = true := by
        apply hord.mpr
        unfold bytes.compareResult at hle
        split_ifs at hle with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd (by decide) hle
      simp [BtcLean.Script.Taproot.tapBranchHash, ht]
    have hx := ha
    have hy := hb
    branch_tail a b

end

end PqGoose
end Perennial
