import PqGoose.Script.Branch
import PqGoose.Script.TreePure
/-!
  # `pqscript.Tree.Root` is the root of the balanced tree

  Checked claims:

  * `wpSubtree`: with a negative target, as `Root` passes, the translated
    `subtree` over leaves `lo` to `hi - 1` returns `rootRange` of the leaf
    hashes and the path it was given, given that `LeafHash` returns those
    leaf hashes under a resource `P` the caller holds under `□`.
  * `wpRoot`: the translated `Root` returns `rootRange` of the leaf hashes
    over all the leaves; with `rootRange_balanced`, that is the root of
    btclean's balanced tree when each leaf hash is its TapLeaf hash.

  `wpRoot` assumes at least one leaf. With none, the Go `subtree` is called
  with `hi - lo = 0`, splits at `mid = lo`, and calls itself on the same
  range without end; btclean's `balanced` of no leaves is `none`.

  That `LeafHash` returns the TapLeaf hash of the leaf's version and script
  is a hypothesis here; `PqGoose.Script.LeafHash` proves it (`wpLeafHash`)
  and states `wpRoot` without it (`wpRootLeaves`).
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqscript.Assumptions] [bytes.Assumptions]

variable (GF) in
/-- `t.LeafHash(r, i)` returns `lh i` for each leaf index `i` below `n`,
given the resource `P`. `LeafHash` reads `t.Leaves[i]` and the leaf's
slices from the heap, so `P` is what grants that access, for example read
access to the leaves; the trees' theorems take it under `□`, since they
call `LeafHash` once per leaf. -/
def LeafHashSpec (P : IProp GF) (tv : pqscript.Tree) (rv : pqscript.Rule) (n : Nat)
    (lh : Nat → List UInt8) : Prop :=
  ∀ i : w64, 0 ≤ sint.Z i → sint.Z i < n →
    {{ P }}
      (App (App (Val (tv @!! pqscript.Tree.ty @!! go!"LeafHash")) (Val #rv)) (Val #i))
    {{ RET #(array.mk 32 (ofU8 (lh (sint.Z i).toNat)) : GoArray w8 32); True }}

theorem wpSubtree (Sum : Sum256Contract GF) (tv : pqscript.Tree) (rv : pqscript.Rule) (n : Nat)
    (lh : Nat → List UInt8) (hlh : ∀ i, (lh i).length = 32)
    (P : IProp GF) (HL : LeafHashSpec GF P tv rv n lh) (hn63 : n < 2 ^ 62) (target : w64)
    (htarget : sint.Z target < 0) (lo hi : w64) (path : GoSlice)
    (hlo : 0 ≤ sint.Z lo) (hhi : sint.Z lo < sint.Z hi) (hn : sint.Z hi ≤ n) :
    {{ (isPkgInit pkg_id.bytes ∗ □ P : IProp GF) }}
      (App (App (App (App (App (Val (tv @!! pqscript.Tree.ty @!! go!"subtree")) (Val #rv))
        (Val #lo)) (Val #hi)) (Val #target)) (Val #path))
    {{ RET (PairV #(array.mk 32 (ofU8 (_root_.PqGoose.Script.rootRange lh (sint.Z lo).toNat
          (sint.Z hi - sint.Z lo).toNat)) : GoArray w8 32) #path); True }} := by
  generalize hk : (sint.Z hi - sint.Z lo).toNat = k
  induction k using Nat.strong_induction_on generalizing lo hi path with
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
    rw [hk1, _root_.PqGoose.Script.rootRange_one]
    iapply HΦ
    itrivial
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
  wp_apply (ih (k / 2) (by omega) lo (lo + BitVec.sdiv (hi - lo) (W64 2)) slice.nil hlo
    (by omega) (by omega) (by omega))
  · iexact HP
  rw [method_unfold]
  try wp_auto
  wp_apply (ih (k - k / 2) (by omega) (lo + BitVec.sdiv (hi - lo) (W64 2)) hi slice.nil
    (by omega) (by omega) hn (by omega))
  · iexact HP
  try wp_auto
  wp_if_destruct
  · exfalso; omega
  try wp_auto
  wp_if_destruct
  · exfalso; omega
  try wp_auto
  have hL := _root_.PqGoose.Script.rootRange_length lh hlh
  wp_apply (wpTapBranchHash Sum _ _ (by simp [hL]) (by simp [hL]))
  try wp_auto
  have hmid' : (sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2))).toNat = (sint.Z lo).toNat + k / 2 := by
    omega
  rw [hmid', toU8_ofU8, toU8_ofU8, ← _root_.PqGoose.Script.rootRange_split _ _ _ hk2]
  iapply HΦ
  itrivial

theorem wpRoot (Sum : Sum256Contract GF) (tv : pqscript.Tree) (rv : pqscript.Rule) (n : Nat)
    (lh : Nat → List UInt8) (hlh : ∀ i, (lh i).length = 32)
    (P : IProp GF) (HL : LeafHashSpec GF P tv rv n lh) (hn63 : n < 2 ^ 62) (hn1 : 1 ≤ n)
    (hlen : sint.Z tv.Leaves'.len = n) :
    {{ (isPkgInit pkg_id.bytes ∗ □ P : IProp GF) }}
      (App (Val (tv @!! pqscript.Tree.ty @!! go!"Root")) (Val #rv))
    {{ RET #(array.mk 32 (ofU8 (_root_.PqGoose.Script.rootRange lh 0 n)) : GoArray w8 32); True }} := by
  wp_start as #HP
  wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpSubtree Sum tv rv n lh hlh P HL hn63 (W64 (-1)) (by decide) (W64 0) tv.Leaves'.len
    slice.nil (by decide) (by simp; omega) (by omega))
  · iexact HP
  try wp_auto
  have h0 : ((sint.Z tv.Leaves'.len - sint.Z (W64 0)).toNat) = n := by simp; omega
  rw [h0]
  iapply HΦ
  itrivial

end

end PqGoose
end Perennial
