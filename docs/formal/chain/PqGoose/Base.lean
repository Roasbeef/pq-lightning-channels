import PqGoose.GeneratedProof.github_com.roasbeef.pq_lightning_channels.pqtx
import PqGoose.GeneratedProof.github_com.roasbeef.pq_lightning_channels.pqwire
import PqGoose.GeneratedProof.github_com.roasbeef.pq_lightning_channels.pqscript
import Perennial.Golang.Theory
import Perennial.Golang.Theory.IfJoin
import Perennial.Proof.ProofPrelude
import Perennial.Proof.fmt.Base
import BtcLean.Crypto.Sha256
/-!
  # What every Goose proof of this package shares

  The Go code works on slices of Goose's bytes, `w8`, and the Lean
  definitions of `PqChain` on lists of `UInt8`. `toU8` and `ofU8` move a byte
  string between the two. The other definitions here are the hypotheses
  every proof may take about code outside the three packages, each stated as
  a `Prop` and passed as an argument, never as an axiom:

  * `ErrorfContract`: `fmt.Errorf` returns a non-nil error, given that `fmt`
    is initialised and the caller owns the arguments' slice. btclean's
    contract of the same name has the precondition `True`, which the
    translated `fmt` does not meet, since it reads the slice and the
    package's globals. Perennial's `fmt.Errorf.spec` has the same
    precondition and also asks that the arguments suit the format, which
    this contract leaves out; the two are not derived from each other.
  * `Sum256Contract`: `crypto/sha256.Sum256` returns btclean's
    `Sha256.sha256` of the slice's bytes. It is btclean's statement of the
    same name without the package-initialisation fact: Perennial's
    `Sum256` is a trusted primitive returning an opaque hash, and this
    contract names that hash as the FIPS 180-4 function btclean checks
    against the NIST vectors.

  The packages' error variables are package state. A theorem that reads one
  takes its value as a persistent points-to fact in its precondition and
  assumes that value is not nil, which is what `errors.New` returns. The
  package initialisers that set them are not proved here.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- A Goose byte string as a Lean one. -/
def toU8 (bs : List w8) : List UInt8 := bs.map UInt8.ofBitVec

/-- A Lean byte string as a Goose one. -/
def ofU8 (bs : List UInt8) : List w8 := bs.map UInt8.toBitVec

@[simp] theorem toU8_ofU8 (bs : List UInt8) : toU8 (ofU8 bs) = bs := by
  simp [toU8, ofU8, Function.comp_def]

@[simp] theorem ofU8_toU8 (bs : List w8) : ofU8 (toU8 bs) = bs := by
  simp [toU8, ofU8, Function.comp_def]

@[simp] theorem length_toU8 (bs : List w8) : (toU8 bs).length = bs.length := by
  simp [toU8]

@[simp] theorem length_ofU8 (bs : List UInt8) : (ofU8 bs).length = bs.length := by
  simp [ofU8]

theorem toU8_append (a b : List w8) : toU8 (a ++ b) = toU8 a ++ toU8 b := by
  simp [toU8]

theorem ofU8_append (a b : List UInt8) : ofU8 (a ++ b) = ofU8 a ++ ofU8 b := by
  simp [ofU8]

theorem toU8_take (n : Nat) (bs : List w8) : toU8 (bs.take n) = (toU8 bs).take n := by
  simp [toU8, List.map_take]

theorem toU8_drop (n : Nat) (bs : List w8) : toU8 (bs.drop n) = (toU8 bs).drop n := by
  simp [toU8, List.map_drop]

theorem ofU8_take (n : Nat) (bs : List UInt8) : ofU8 (bs.take n) = (ofU8 bs).take n := by
  simp [ofU8, List.map_take]

theorem ofU8_drop (n : Nat) (bs : List UInt8) : ofU8 (bs.drop n) = (ofU8 bs).drop n := by
  simp [ofU8, List.map_drop]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- Read access to a slice gives read access to any window of it. -/
theorem ownSlice_window (s : GoSlice) (bs : List w8) (lo hi : w64)
    (h : 0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z s.len) :
    (s ↦*□ bs : IProp GF) ⊢ slice.slice s w8 lo hi ↦*□ subslice (sint.nat lo) (sint.nat hi) bs := by
  iintro #H
  icases (ownSlice_slice lo hi s DFrac.discard bs h).1 $$ H with ⟨-, H2, -⟩
  iexact H2

/-- Read access to a slice gives read access to any suffix of it. -/
theorem ownSlice_suffix (s : GoSlice) (bs : List w8) (lo : w64)
    (h : 0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z s.len) :
    (s ↦*□ bs : IProp GF) ⊢ slice.slice s w8 lo s.len ↦*□ bs.drop (sint.nat lo) := by
  iintro #H
  ihave %Hl := ownSlice_len $$ H
  ihave H2 := ownSlice_window GF s bs lo s.len ⟨h.1, h.2, Int.le_refl _⟩ $$ H
  have : subslice (sint.nat lo) (sint.nat s.len) bs = bs.drop (sint.nat lo) := by
    simp only [subslice]; rw [← Hl.1, List.take_length]
  rw [this]
  iexact H2

/-- A full 32-byte slice over `l` is the array at `l`, the converse of
Perennial's `slice_array` at this length. The proof is btclean's
`array_of_slice`. -/
theorem array_of_slice (l : Loc) (vs : List w8) :
    (slice.mk l (W64 32) (W64 32) ↦* vs : IProp GF) ⊢
      typedPointsto (GF := GF) l (array.mk 32 vs : GoArray w8 32) (DFrac.own 1) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (⟨%h, -⟩ | ⟨H, -⟩)
  · exfalso
    have := congrArg (fun s : GoSlice => s.len) h
    simp only [slice.nil] at this
    exact absurd this (by decide)
  · iExactEq H
    rfl

/-- The slice `l[0:32]` of a 32-byte array at `l`, as the translation writes
it, is the full slice over `l`. -/
theorem slice_arrayIndexRef_zero32 (l : Loc) :
    slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 32 - W64 0) (W64 32 - W64 0) =
      slice.mk l (W64 32) (W64 32) := by
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl

/-- `fmt.Errorf(format, args...)` returns a non-nil error, given that package
`fmt` is initialised and the caller owns the arguments' slice. Go's `Errorf`
returns a non-nil error for every format and arguments. -/
def ErrorfContract : Prop :=
  ∀ (f : GoString) (args : GoSlice) (xs : List GoInterface) (dq : DFrac),
    {{ (isPkgInit pkg_id.fmt ∗ args ↦*{dq} xs : IProp GF) }}
      (App (App (Val #(functions fmt.Errorf [])) (Val #f)) (Val #args))
    {{ (e : GoInterface), RET #e; ⌜e ≠ interface.nil⌝ }}

/-- `crypto/sha256.Sum256(data)` returns, by value, the SHA-256 digest of
the slice's bytes, and gives the slice back. -/
def Sum256Contract : Prop :=
  ∀ (s : GoSlice) (data : List w8) (dq : DFrac),
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions crypto.sha256.Sum256 [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (BtcLean.Sha256.sha256 (toU8 data))) : GoArray w8 32);
        s ↦*{dq} data }}

end

end PqGoose
end Perennial
