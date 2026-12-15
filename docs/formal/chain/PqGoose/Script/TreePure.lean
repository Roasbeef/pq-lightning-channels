import LeanScript.TapBranches
import BtcLean.Script.Taproot.Hash
/-!
  # A tree's root as `pqscript.Tree.subtree` computes it

  The Go code computes a tree's root over a range of leaf indices, split at
  the middle rounded down. `rootRange` is that computation over any leaf
  hash. `rootRange_balanced` says it is the root btclean's `TapTree.balanced`
  gives the leaves, when each leaf hash is the TapLeaf hash of the leaf's
  version and script.
-/

namespace PqGoose.Script

open BtcLean.Script.Taproot LeanScript

/-- The root of leaves `lo` to `lo + len - 1`, with leaf `i` hashing to
`h i`: a range of one leaf is its hash, and a longer range is the branch
hash of its first half, rounded down, and the rest. -/
def rootRange (h : Nat → List UInt8) (lo len : Nat) : List UInt8 :=
  if hl : len ≤ 1 then h lo
  else tapBranchHash (rootRange h lo (len / 2)) (rootRange h (lo + len / 2) (len - len / 2))
termination_by len
decreasing_by all_goals omega

theorem rootRange_one (h : Nat → List UInt8) (lo : Nat) : rootRange h lo 1 = h lo := by
  rw [rootRange]; simp

theorem rootRange_split (h : Nat → List UInt8) (lo len : Nat) (hl : 2 ≤ len) :
    rootRange h lo len =
      tapBranchHash (rootRange h lo (len / 2)) (rootRange h (lo + len / 2) (len - len / 2)) := by
  rw [rootRange]; simp only [show ¬ len ≤ 1 by omega, dite_false]

/-- Every range root is 32 bytes when every leaf hash is. -/
theorem rootRange_length (h : Nat → List UInt8) (hh : ∀ i, (h i).length = 32) :
    ∀ len lo, (rootRange h lo len).length = 32 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo
    by_cases hl : len ≤ 1
    · rw [rootRange]; simp [hl, hh]
    · rw [rootRange_split _ _ _ (by omega)]; exact tapBranchHash_length _ _

/-- The balanced tree over leaves `lo` to `lo + len - 1` has the root
`rootRange` computes, with each leaf hashing to its TapLeaf hash. -/
theorem build_range' (key : Nat → UInt8 × List UInt8) :
    ∀ (len n lo : Nat), 1 ≤ len → len ≤ n →
      ∃ t, TapTree.build n (List.range' lo len) = some t ∧
        TapTree.root key t = rootRange (fun i => tapLeafHash (key i).1 (key i).2) lo len := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro n lo h1 hn
    by_cases hl : len = 1
    · subst hl
      cases n with
      | zero => omega
      | succ n =>
        refine ⟨TapTree.leaf lo, ?_, ?_⟩
        · simp [List.range', TapTree.build]
        · rw [rootRange_one]; rfl
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨l, hlb, hlr⟩ := ih (len / 2) (by omega) n lo (by omega) (by omega)
      obtain ⟨r, hrb, hrr⟩ := ih (len - len / 2) (by omega) n (lo + len / 2) (by omega) (by omega)
      refine ⟨TapTree.branch l r, ?_, ?_⟩
      · obtain ⟨k, rfl⟩ : ∃ k, len = k + 2 := ⟨len - 2, by omega⟩
        have hxs : List.range' lo (k + 2) = lo :: (lo + 1) :: List.range' (lo + 2) k := by
          simp [List.range'_succ, Nat.add_assoc]
        have htake : (lo :: (lo + 1) :: List.range' (lo + 2) k).take ((k + 2) / 2) =
            List.range' lo ((k + 2) / 2) := by
          rw [← hxs, List.take_range'_of_length_ge (by omega)]
        have hdrop : (lo :: (lo + 1) :: List.range' (lo + 2) k).drop ((k + 2) / 2) =
            List.range' (lo + (k + 2) / 2) (k + 2 - (k + 2) / 2) := by
          rw [← hxs, List.drop_range']; simp
        have hlen : (lo :: (lo + 1) :: List.range' (lo + 2) k).length = k + 2 := by simp
        rw [hxs, TapTree.build, hlen, htake, hdrop, hlb, hrb]
        rfl
      · rw [rootRange_split _ _ _ (by omega)]
        simp only [TapTree.root, hlr, hrr]

/-- The balanced tree over leaves `0` to `n - 1` has the root `rootRange`
computes from `0`. -/
theorem rootRange_balanced (key : Nat → UInt8 × List UInt8) (n : Nat) (hn : 1 ≤ n) :
    ∃ t, TapTree.balanced (List.range n) = some t ∧
      TapTree.root key t = rootRange (fun i => tapLeafHash (key i).1 (key i).2) 0 n := by
  have := build_range' key n n 0 hn (le_refl _)
  simpa [TapTree.balanced, List.range_eq_range'] using this

end PqGoose.Script
