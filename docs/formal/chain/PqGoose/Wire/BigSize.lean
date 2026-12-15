import PqGoose.Base
import PqGoose.Wire.BigSizePure
/-!
  # `pqwire.ReadBigSize` is `BigSize.decode`

  Checked claims:

  * `wpReadBigSize`: given read access to a slice holding `bs`, the
    translated `ReadBigSize` returns the nil error, the value and the bytes
    after it exactly when `PqChain.Wire.BigSize.decode` returns that value
    and those bytes, and a non-nil error exactly when it returns nothing.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-- One step of the Go loop: shift the accumulator left by a byte and or in
the next byte. -/
theorem shift_or_step (a : Nat) (x : w8) (ha : a < 2 ^ 56) :
    W64 (a : Int) <<< W64 8 ||| W64 (uint.Z x) = W64 ((a * 256 + x.toNat : Nat) : Int) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  have e1 : (W64 (a : Int)).toNat = a := by
    simp [W64]; omega
  have e2 : (W64 (uint.Z x)).toNat = x.toNat := by
    simp [W64, uint.Z]; omega
  have e3 : (W64 ((a * 256 + x.toNat : Nat) : Int)).toNat = a * 256 + x.toNat := by
    simp [W64]; omega
  have e4 : (W64 8).toNat = 8 := rfl
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, e1, e2, e3, e4,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : x.toNat < 2 ^ 8),
    Nat.shiftLeft_eq]

set_option hygiene false in
/-- The three multi-byte branches of `ReadBigSize` differ only in the
prefix byte, the width and the minimum. This tactic proves one of them from
the point where the branch is taken, so the proof is written once. -/
macro "width_branch " b:num k:num m:num : tactic => `(tactic| (
  have Hlen1 : sint.Z (W64 1) ≤ sint.Z s.len := by
    have : (bs.length : Int) = sint.Z s.len := by rw [Hlen.1]; word
    rw [show sint.Z (W64 1) = 1 from rfl]; omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, Hlen1, Hwf.2⟩)]
  wp_auto
  ihave Hrest := ownSlice_suffix GF s bs (W64 1) ⟨by decide, Hlen1⟩ $$ Hs
  obtain ⟨tl, rfl⟩ : ∃ tl, bs = W8 $b :: tl := by
    cases bs with
    | nil => simp at Hpos
    | cons x tl => simp at Hb0; exact ⟨tl, by rw [Hb0]; rfl⟩
  rw [show sint.nat (W64 1) = 1 from rfl, List.drop_one, List.tail_cons] at *
  have htl : (tl.length : Int) = sint.Z s.len - 1 := by
    have : ((W8 $b :: tl).length : Int) = sint.Z s.len := by rw [Hlen.1]; word
    simp at this; omega
  generalize hwk : W64 $k = wk at *
  generalize hwm : W64 $m = wm at *
  have hK : sint.Z wk = $k := by rw [← hwk]; rfl
  have hM : uint.Z wm = $m := by rw [← hwm]; rfl
  have hdec : _root_.PqChain.Wire.BigSize.decode (toU8 (W8 $b :: tl)) =
      _root_.PqChain.Wire.BigSize.decodeFixedWidth (sint.Z wk).toNat (uint.Z wm).toNat
        (toU8 tl) := by rw [hK, hM]; rfl
  have hK8 : 0 < sint.Z wk ∧ sint.Z wk ≤ 8 := by rw [hK]; decide
  have hMlt : uint.Z wm < 2 ^ 63 := by rw [hM]; decide
  generalize W8 $b :: tl = bs at *
  clear hwk hwm Hb0 Hbd Hpos Hlen1 hK hM
  have hfw := _root_.PqGoose.Wire.decodeFixedWidth_eq (sint.Z wk).toNat (uint.Z wm).toNat
    (by omega) (toU8 tl)
  rw [hfw] at hdec
  clear hfw
  wp_if_destruct
  · iapply HΦ
    have hshort : ¬ (sint.Z wk).toNat ≤ (toU8 tl).length := by
      have h1 : sint.Z (s.len - W64 1) = sint.Z s.len - 1 := by word
      rw [length_toU8]; rw [h1] at Hif; omega
    simp only [ReadBigSizeOut, hdec, hshort, ↓reduceIte]
    ipureintro
    exact hShort
  have hnshort := Hif
  have hlong : (sint.Z wk).toNat ≤ (toU8 tl).length := by
    have h1 : sint.Z (s.len - W64 1) = sint.Z s.len - 1 := by word
    rw [length_toU8]; rw [h1] at hnshort
    omega
  rw [ite_eq_left hlong] at hdec
  ihave IH : iprop(∃ (iv nv : w64),
      "i" ∷ i_ptr ↦ iv ∗ "n" ∷ n_ptr ↦ nv ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z wk⌝ ∗
      "%Hn" ∷ ⌜nv = W64 (_root_.PqGoose.Wire.beNat ((toU8 tl).take (sint.Z iv).toNat) : Int)⌝)
    $$ [i n]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩, rfl⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z wk
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have h1 : sint.Z (s.len - W64 1) = sint.Z s.len - 1 := by word
    have hiv : (sint.Z iv).toNat < tl.length := by omega
    have Hbi : 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z (s.len - W64 1) := ⟨Hi.1, by omega⟩
    simp only [Hbi, _root_.and_self, ↓reduceIte]
    obtain ⟨x, Hx⟩ : ∃ y, tl[(sint.Z iv).toNat]? = some y := ⟨_, List.getElem?_eq_getElem hiv⟩
    wp_apply wp_load_slice_index (slice.slice s w8 (W64 1) s.len) (sint.Z iv) tl DFrac.discard x
      Hi.1 $$ [Hrest] with Hr2
    · isplit
      · iexact Hrest
      · ipureintro; exact Hx
    wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    have hstep : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hlen8 : (sint.Z iv).toNat < (toU8 tl).length := by rw [length_toU8]; exact hiv
    have hbnd : _root_.PqGoose.Wire.beNat ((toU8 tl).take (sint.Z iv).toNat) < 2 ^ 56 := by
      have := _root_.PqGoose.Wire.beNat_lt ((toU8 tl).take (sint.Z iv).toNat)
      rw [List.length_take_of_le (by omega)] at this
      have h7 : (256 : Nat) ^ (sint.Z iv).toNat ≤ 256 ^ 7 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have : (256 : Nat) ^ 7 = 2 ^ 56 := by norm_num
      omega
    rw [Hn, shift_or_step _ x hbnd, hstep,
      _root_.PqGoose.Wire.beNat_take_succ (toU8 tl) _ hlen8]
    have hxe : (toU8 tl)[(sint.Z iv).toNat] = UInt8.ofBitVec x := by
      simp only [toU8, List.getElem_map]
      rw [List.getElem?_eq_getElem hiv] at Hx
      rw [Option.some.inj Hx]
    rw [hxe]
    rfl
  simp only [decide_eq_false live]
  rw [if_neg (by simp)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hivk : iv = wk := by
    apply BitVec.eq_of_toInt_eq; show sint.Z iv = sint.Z wk; omega
  subst hivk
  have hVlt : _root_.PqGoose.Wire.beNat ((toU8 tl).take (sint.Z iv).toNat) < 2 ^ 64 := by
    have := _root_.PqGoose.Wire.beNat_lt ((toU8 tl).take (sint.Z iv).toNat)
    rw [List.length_take_of_le hlong] at this
    have h7 : (256 : Nat) ^ (sint.Z iv).toNat ≤ 256 ^ 8 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
    omega
  generalize hV : _root_.PqGoose.Wire.beNat ((toU8 tl).take (sint.Z iv).toNat) = V at *
  have hnv : uint.Z nv = V := by
    rw [Hn]; simp [W64]; omega
  wp_if_destruct
  · wp_apply wp_slice_literal (V := GoInterface)
      [eNon, interface.mkOk go.uint64 #nv, interface.mkOk go.int #iv]
    isplitr
    · ipureintro; rfl
    iintro %args ⟨Hargs, -⟩
    try wp_auto
    wp_apply (Errorf _ _ _ _) $$ [Hargs] as %e %He0
    · iexact Hargs
    try wp_auto
    iapply HΦ
    have hmin : ¬ (uint.Z wm).toNat ≤ V := by omega
    simp only [ReadBigSizeOut, hdec, hmin, ↓reduceIte]
    ipureintro
    exact He0
  have hsub : sint.Z (s.len - W64 1) = sint.Z s.len - 1 := by word
  have hcap : sint.Z (s.cap - W64 1) = sint.Z s.cap - 1 := by word
  have Hbd2 : 0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z (s.len - W64 1) ∧
      sint.Z (s.len - W64 1) ≤ sint.Z (s.cap - W64 1) := ⟨Hi.1, by omega, by omega⟩
  simp only [Hbd2, _root_.and_self, ↓reduceIte]
  wp_auto
  ihave Hout := ownSlice_window GF (slice.slice s w8 (W64 1) s.len) tl iv (s.len - W64 1)
    ⟨Hi.1, by omega, le_refl _⟩ $$ Hrest
  iapply HΦ
  have hle : (uint.Z wm).toNat ≤ V := by omega
  simp only [ReadBigSizeOut, hdec, hle, ↓reduceIte]
  have htake : subslice (sint.nat iv) (sint.nat (s.len - W64 1)) tl = tl.drop (sint.Z iv).toNat := by
    have : sint.nat (s.len - W64 1) = tl.length := by
      rw [show sint.nat (s.len - W64 1) = (sint.Z (s.len - W64 1)).toNat from rfl, hsub]
      omega
    simp only [subslice, this, List.take_length]
  rw [htake] at *
  isplitr
  · ipureintro
    refine ⟨trivial, ?_⟩
    rw [Hn]; apply BitVec.eq_of_toNat_eq
    simp [W64]
  · have : ofU8 (List.drop (sint.Z iv).toNat (toU8 tl)) = tl.drop (sint.Z iv).toNat := by
      rw [← toU8_drop, ofU8_toU8]
    rw [this]; iexact Hout))

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqwire.Assumptions]

/-- What `ReadBigSize` returns, against the Lean decoder: on `some (v, r)`
the value `v`, a slice holding `r` and the nil error; on `none` a non-nil
error. -/
noncomputable def ReadBigSizeOut (bs : List w8) (n : w64) (rest : GoSlice) (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.BigSize.decode (toU8 bs) with
  | some (v, r) => iprop(⌜err = interface.nil ∧ n = v.toBitVec⌝ ∗ rest ↦*□ ofU8 r)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- Given read access to a slice holding `bs` and the package variables
`ErrShort` holding a non-nil error and `ErrNonMinimal` holding any value,
and package `fmt` initialised, the translated
`ReadBigSize` returns what `BigSize.decode` returns. -/
theorem wpReadBigSize (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List w8)
    (eShort eNon : GoInterface) (hShort : eShort ≠ interface.nil) :
    {{ (s ↦*□ bs ∗ globalAddr pqwire.ErrShort ↦□ eShort ∗
        globalAddr pqwire.ErrNonMinimal ↦□ eNon ∗ isPkgInit pkg_id.fmt : IProp GF) }}
      (App (Val #(functions pqwire.ReadBigSize [])) (Val #s))
    {{ (n : w64) (rest : GoSlice) (err : GoInterface), RET (PairV (PairV #n #rest) #err);
        ReadBigSizeOut bs n rest err }} := by
  wp_start as ⟨#Hs, #HeS, #HeN, #Hfmt⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  wp_auto
  wp_if_destruct
  · have empty : bs = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, Hif]; rfl)
    subst empty
    iapply HΦ
    simp only [ReadBigSizeOut, toU8, List.map_nil, _root_.PqChain.Wire.BigSize.decode]
    ipureintro
    exact hShort
  have Hpos : 0 < bs.length := by
    have h0 : sint.Z s.len ≠ 0 := fun h => Hif (by word)
    have : (bs.length : Int) = sint.Z s.len := by rw [Hlen.1]; word
    omega
  obtain ⟨b0, Hb0⟩ : ∃ y, bs[0]? = some y := ⟨_, List.getElem?_eq_getElem Hpos⟩
  have Hbd : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z s.len := ⟨by decide, by word⟩
  simp only [Hbd, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index s (sint.Z (W64 0)) bs DFrac.discard b0 (by decide) $$ [Hs] with Hs2
  · isplit
    · iexact Hs
    · ipureintro; exact Hb0
  wp_if_destruct
  · width_branch 253 2 253
  have n253 := Hif
  wp_if_destruct
  · width_branch 254 4 65536
  have n254 := Hif
  wp_if_destruct
  · width_branch 255 8 4294967296
  have n255 := Hif
  simp only [Hbd, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index s (sint.Z (W64 0)) bs DFrac.discard b0 (by decide) $$ [Hs] with Hs3
  · isplit
    · iexact Hs
    · ipureintro; exact Hb0
  have Hlen1 : sint.Z (W64 1) ≤ sint.Z s.len := by
    have : (bs.length : Int) = sint.Z s.len := by rw [Hlen.1]; word
    rw [show sint.Z (W64 1) = 1 from rfl]; omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, Hlen1, Hwf.2⟩)]
  wp_auto
  ihave Hrest := ownSlice_suffix GF s bs (W64 1) ⟨by decide, Hlen1⟩ $$ Hs
  iapply HΦ
  obtain ⟨tl, rfl⟩ : ∃ tl, bs = b0 :: tl := by
    cases bs with
    | nil => simp at Hpos
    | cons x tl => simp at Hb0; exact ⟨tl, by rw [Hb0]⟩
  have Hlt : (UInt8.ofBitVec b0) < 0xFD := by
    rw [UInt8.lt_iff_toNat_lt]
    show b0.toNat < 253
    have h1 : b0.toNat ≠ 253 := fun h => n253 (BitVec.eq_of_toNat_eq (by simpa using h))
    have h2 : b0.toNat ≠ 254 := fun h => n254 (BitVec.eq_of_toNat_eq (by simpa using h))
    have h3 : b0.toNat ≠ 255 := fun h => n255 (BitVec.eq_of_toNat_eq (by simpa using h))
    have := b0.isLt
    omega
  simp only [ReadBigSizeOut, toU8, List.map_cons, _root_.PqChain.Wire.BigSize.decode, Hlt,
    ↓reduceIte]
  have hn1 : sint.nat (W64 1) = 1 := rfl
  have htl : ofU8 (List.map UInt8.ofBitVec tl) = tl := ofU8_toU8 tl
  rw [hn1, List.drop_one, List.tail_cons, htl]
  isplit
  · ipureintro
    refine ⟨trivial, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have := b0.isLt
    simp [uint.Z]
  · iexact Hrest

end

end PqGoose
end Perennial
