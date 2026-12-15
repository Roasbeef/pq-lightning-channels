import PqGoose.Script.TreePure
/-!
  # A leaf's merkle path as `pqscript.Tree.subtree` collects it

  With a target leaf in range, the Go `subtree` also returns the sibling
  hashes from the target up to the root of the range. `pathRange` is that
  list over any leaf hash. `paths_balanced` says it is the path btclean's
  `TapTree.paths` gives the target in the balanced tree, when each leaf hash
  is the TapLeaf hash of the leaf's version and script. It imports no Go
  semantics.
-/

namespace PqGoose.Script

open BtcLean.Script.Taproot LeanScript

/-- The sibling hashes from leaf `t` up to the root of leaves `lo` to
`lo + len - 1`, split as `rootRange` splits them; empty when `t` is outside
the range. -/
def pathRange (h : Nat → List UInt8) (lo len : Nat) (t : Int) : List (List UInt8) :=
  if len ≤ 1 then []
  else if lo ≤ t ∧ t < lo + len / 2 then
    pathRange h lo (len / 2) t ++ [rootRange h (lo + len / 2) (len - len / 2)]
  else if lo + len / 2 ≤ t ∧ t < lo + len then
    pathRange h (lo + len / 2) (len - len / 2) t ++ [rootRange h lo (len / 2)]
  else []
termination_by len
decreasing_by all_goals omega

theorem pathRange_one (h : Nat → List UInt8) (lo : Nat) (t : Int) : pathRange h lo 1 t = [] := by
  rw [pathRange]; simp

theorem pathRange_split (h : Nat → List UInt8) (lo len : Nat) (t : Int) (hl : 2 ≤ len) :
    pathRange h lo len t =
      if lo ≤ t ∧ t < lo + len / 2 then
        pathRange h lo (len / 2) t ++ [rootRange h (lo + len / 2) (len - len / 2)]
      else if lo + len / 2 ≤ t ∧ t < lo + len then
        pathRange h (lo + len / 2) (len - len / 2) t ++ [rootRange h lo (len / 2)]
      else [] := by
  rw [pathRange]; simp only [show ¬ len ≤ 1 by omega, ite_false]

/-- A path is no longer than its range. -/
theorem pathRange_length_le (h : Nat → List UInt8) (t : Int) :
    ∀ len lo, (pathRange h lo len t).length ≤ len := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo
    by_cases hl : len ≤ 1
    · rw [pathRange]; simp [hl]
    · rw [pathRange_split _ _ _ _ (by omega)]
      split
      · have := ih (len / 2) (by omega) lo; simp; omega
      · split
        · have := ih (len - len / 2) (by omega) (lo + len / 2); simp; omega
        · simp

/-- Every hash on a path is 32 bytes when every leaf hash is. -/
theorem pathRange_hash_length (h : Nat → List UInt8) (hh : ∀ i, (h i).length = 32) (t : Int) :
    ∀ len lo, ∀ x ∈ pathRange h lo len t, x.length = 32 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo x hx
    by_cases hl : len ≤ 1
    · rw [pathRange] at hx; simp [hl] at hx
    · rw [pathRange_split _ _ _ _ (by omega)] at hx
      split at hx
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ih (len / 2) (by omega) lo x hx
        · exact rootRange_length h hh _ _
      · split at hx
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact ih (len - len / 2) (by omega) (lo + len / 2) x hx
          · exact rootRange_length h hh _ _
        · simp at hx

/-- The balanced tree over leaves `lo` to `lo + len - 1` gives each leaf the
path `pathRange` computes. -/
theorem build_paths' (key : Nat → UInt8 × List UInt8) :
    ∀ (len n lo : Nat), 1 ≤ len → len ≤ n →
      ∃ t, TapTree.build n (List.range' lo len) = some t ∧
        TapTree.root key t = rootRange (fun i => tapLeafHash (key i).1 (key i).2) lo len ∧
        TapTree.paths key t = (List.range' lo len).map (fun j : Nat =>
          (j, pathRange (fun i => tapLeafHash (key i).1 (key i).2) lo len (j : Int))) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro n lo h1 hn
    by_cases hl : len = 1
    · subst hl
      cases n with
      | zero => omega
      | succ n =>
        refine ⟨TapTree.leaf lo, ?_, ?_, ?_⟩
        · simp [List.range', TapTree.build]
        · rw [rootRange_one]; rfl
        · simp [TapTree.paths, List.range', pathRange_one]
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨l, hlb, hlr, hlp⟩ := ih (len / 2) (by omega) n lo (by omega) (by omega)
      obtain ⟨r, hrb, hrr, hrp⟩ :=
        ih (len - len / 2) (by omega) n (lo + len / 2) (by omega) (by omega)
      refine ⟨TapTree.branch l r, ?_, ?_, ?_⟩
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
      · have hsplit : List.range' lo len =
            List.range' lo (len / 2) ++ List.range' (lo + len / 2) (len - len / 2) := by
          rw [List.range'_append_1]; congr 1; omega
        rw [TapTree.paths, hlp, hrp, hsplit, List.map_append, List.map_map, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro j hj
          rw [List.mem_range'_1] at hj
          simp only [Function.comp, hrr]
          rw [pathRange_split _ _ len _ (by omega)]
          have : (lo : Int) ≤ j ∧ (j : Int) < lo + len / 2 := by omega
          simp only [this, and_self, ↓reduceIte]
        · apply List.map_congr_left
          intro j hj
          rw [List.mem_range'_1] at hj
          simp only [Function.comp, hlr]
          rw [pathRange_split _ _ len _ (by omega)]
          have h1 : ¬ ((lo : Int) ≤ j ∧ (j : Int) < lo + len / 2) := by omega
          have h2 : (lo : Int) + len / 2 ≤ j ∧ (j : Int) < lo + len := by omega
          simp only [h1, h2, and_self, ↓reduceIte]

/-- In the balanced tree over leaves `0` to `n - 1`, leaf `i`'s path is
`pathRange` from `0`. -/
theorem paths_balanced (key : Nat → UInt8 × List UInt8) (n : Nat) (hn : 1 ≤ n) :
    ∃ t, TapTree.balanced (List.range n) = some t ∧
      TapTree.paths key t = (List.range n).map (fun j : Nat =>
        (j, pathRange (fun i => tapLeafHash (key i).1 (key i).2) 0 n (j : Int))) := by
  obtain ⟨t, hb, -, hp⟩ := build_paths' key n n 0 hn (le_refl _)
  refine ⟨t, ?_, ?_⟩
  · simpa [TapTree.balanced, List.range_eq_range'] using hb
  · rw [hp, List.range_eq_range']

end PqGoose.Script
