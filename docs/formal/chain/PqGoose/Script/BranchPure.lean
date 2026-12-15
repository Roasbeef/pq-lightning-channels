import PqGoose.Base
import Perennial.Proof.bytes.Base
import BtcLean.Script.Taproot.Hash
/-!
  # `bytes.Compare` against btclean's byte order

  `TapBranchHash` orders its children with `bytes.Compare`, whose result
  Perennial states through Go's string order `go.GoStringLt`. btclean's
  `tapBranchHash` orders them with `bytesLe`. This lemma says the two agree.
-/

namespace Perennial
namespace PqGoose

/-- Two non-empty lists are in lexicographic order when their heads are, or
when their heads are equal and their tails are. -/
theorem lex_cons_iff' {α : Type} (r : α → α → Prop) (a b : α) (l m : List α) :
    List.Lex r (a :: l) (b :: m) ↔ r a b ∨ a = b ∧ List.Lex r l m := by
  constructor
  · intro h; cases h <;> simp_all
  · rintro (h | ⟨rfl, h⟩)
    · exact List.Lex.rel h
    · exact List.Lex.cons h

open BtcLean.Script.Taproot in
/-- `bytesLe` holds exactly when the first string is less than the second in
Go's order or equal to it. -/
theorem bytesLe_iff (a b : List w8) :
    bytesLe (toU8 a) (toU8 b) = true ↔ go.GoStringLt a b ∨ a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [toU8, bytesLe]
    | cons y ys => simp [toU8, bytesLe, go.GoStringLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [toU8, bytesLe, go.GoStringLt]
    | cons y ys =>
      have hlt : UInt8.ofBitVec x < UInt8.ofBitVec y ↔ uint.Z x < uint.Z y := by
        rw [UInt8.lt_iff_toNat_lt]; simp [uint.Z]
      have heq : UInt8.ofBitVec x = UInt8.ofBitVec y ↔ x = y := by
        constructor
        · intro h; exact congrArg UInt8.toBitVec h
        · intro h; rw [h]
      have ih' := ih ys
      simp only [toU8, List.map_cons] at ih' ⊢
      simp only [bytesLe, go.GoStringLt, lex_cons_iff', List.cons.injEq] at ih' ⊢
      by_cases h1 : uint.Z x < uint.Z y
      · simp [hlt.mpr h1, h1]
      · have : ¬ UInt8.ofBitVec x < UInt8.ofBitVec y := fun h => h1 (hlt.mp h)
        by_cases h2 : x = y
        · subst h2; simp [this, ih']
        · have : ¬ UInt8.ofBitVec x = UInt8.ofBitVec y := fun h => h2 (heq.mp h)
          simp [*]

end PqGoose
end Perennial
