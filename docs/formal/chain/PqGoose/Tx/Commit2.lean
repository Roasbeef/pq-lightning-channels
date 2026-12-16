import PqGoose.Tx.Builders2Tx
import Perennial.Proof.slices.Concat
import Perennial.Proof.slices.Grow
/-!
  # pqtx's obscuring factor

  `ObscuringFactor` against `PqChain.Tx.obscuringFactor` (CT2): the low 48
  bits of the SHA-256 of the two basepoints. It hashes with
  `crypto/sha256.Sum256`, whose contract `Sum256Contract` is a named
  hypothesis, and joins the basepoints with `slices.Concat`, whose spec
  Perennial proves from `slices.Grow`'s.
-/

namespace Perennial
namespace PqGoose
namespace Builders2

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-- The fold of `obscuringFactor`, over a prefix. -/
def obsFold (l : List UInt8) : Nat := l.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem obsFold_take_succ (l : List UInt8) (k : Nat) (hk : k < l.length) :
    obsFold (l.take (k + 1)) = obsFold (l.take k) * 256 + l[k].toNat := by
  unfold obsFold
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

theorem obsFold_take_lt (l : List UInt8) (k : Nat) (hk : k ≤ l.length) :
    obsFold (l.take k) < 256 ^ k := by
  induction k with
  | zero => simp [obsFold]
  | succ k ih =>
    rw [obsFold_take_succ l k (by omega), Nat.pow_succ]
    have := ih (by omega)
    have : l[k].toNat < 256 := l[k].toNat_lt
    omega

/-- Go's step `n<<8 | uint64(b)` appends the byte to `n` in base 256, for
an `n` under 2^56. -/
theorem obs_shl8_or (n : w64) (b : w8) (hn : uint.Z n < 2 ^ 56) :
    uint.Z (n <<< W64 8 ||| W64 (uint.Z b)) = uint.Z n * 256 + uint.Z b := by
  have hb : b.toNat < 256 := b.isLt
  have h1 : (W64 (uint.Z b)).toNat = b.toNat := by
    simp [W64, uint.Z]; omega
  have h8 : (W64 8).toNat = 8 := rfl
  simp only [uint.Z] at *
  rw [BitVec.shiftLeft_eq', BitVec.toNat_or, BitVec.toNat_shiftLeft, h8, h1]
  have hn' : n.toNat < 2 ^ 56 := by omega
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt hb,
    Nat.shiftLeft_eq]
  rw [show (2:Nat)^8 = 256 from rfl]; omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions] [slices.Assumptions]

/-- `ObscuringFactor(open, accept)` returns `obscuringFactor` of the two
basepoints' bytes (CT2), given the contract of `sha256.Sum256`. -/
theorem wpObscuringFactor (Sum : Sum256Contract GF) (so sa : GoSlice) (a b : List w8)
    (hlen : a.length + b.length < 2 ^ 63) :
    {{ (so ↦*□ a ∗ sa ↦*□ b : IProp GF) }}
      (App (App (Val #(functions pqtx.ObscuringFactor [])) (Val #so)) (Val #sa))
    {{ RET #(W64 (_root_.PqChain.Tx.obscuringFactor (toU8 a) (toU8 b) : Int)); True }} := by
  wp_start as ⟨#Ho, #Ha⟩
  wp_auto
  wp_apply wp_slice_literal (V := GoSlice) [so, sa]
  isplitr
  · ipureintro; rfl
  iintro %ss ⟨Hss, -⟩
  try wp_auto
  wp_apply (_root_.Perennial.slices.Concat.wp_proof (GF := GF)
    (_root_.Perennial.slices.Grow.wp_proof (GF := GF)) (V := w8) (Et := go.byte) _ (DFrac.own 1)
    [so, sa] [a, b] DFrac.discard rfl (by simpa using hlen)) $$ [Hss] as %c ⟨-, -, Hc, -, -⟩
  · isplitl [Hss]
    · iexact Hss
    simp only [List.zip_cons_cons, List.zip_nil_right]
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iexact Ho
    iapply BigSepL.bigSepL_singleton.2
    iexact Ha
  try wp_auto
  wp_apply (Sum c _ (DFrac.own 1)) $$ [Hc] as -
  · iexact Hc
  try wp_auto
  set H := BtcLean.Sha256.sha256 (toU8 [a, b].flatten) with hH
  have hHl : (ofU8 H).length = 32 := by simp [hH, BtcLean.Sha256.sha256_length]
  ihave Hs := slice_array (GF := GF) h_ptr 32 (array.mk 32 (ofU8 H)) (by simp [hHl]) $$ h
  imod ownSlice_persist $$ Hs with #Hs
  ihave Hm := (ownSlice_slice (GF := GF) (W64 26) (W64 32) _ DFrac.discard (ofU8 H)
    ⟨by decide, by decide, le_refl _⟩).1 $$ Hs
  icases Hm with ⟨-, #Hm, -⟩
  set L := H.drop 26 with hL
  have hLl : L.length = 6 := by
    have : H.length = 32 := by simpa using hHl
    simp [hL, this]
  have hsub : subslice (sint.nat (W64 26)) (sint.nat (W64 32)) (ofU8 H) = ofU8 L := by
    rw [show sint.nat (W64 26) = 26 from rfl, show sint.nat (W64 32) = 32 from rfl]
    unfold subslice
    rw [List.take_of_length_le (by omega), hL]
    simp [ofU8, List.map_drop]
  rw [hsub]
  ihave IH : iprop(∃ (iv nv : w64) (bv : w8),
      "Hiv" ∷ i_ptr ↦ iv ∗ "Hnv" ∷ n_ptr ↦ nv ∗ "Hbv" ∷ b_ptr ↦ bv ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ 6⌝ ∗
      "%Hn" ∷ ⌜uint.Z nv = obsFold (L.take (sint.Z iv).toNat)⌝) $$ [i n b]
  · iexists _, _, _
    iframe
    ipureintro
    exact ⟨⟨by decide, by decide⟩, by simp [obsFold]⟩
  wp_for IH
  have h6 : sint.Z (W64 32 - W64 26) = 6 := rfl
  by_cases live : sint.Z iv < sint.Z (W64 32 - W64 26)
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    rw [ite_eq_left ⟨Hi.1, live⟩]
    set k := (sint.Z iv).toNat with hkdef
    have hk : k < L.length := by rw [hLl]; omega
    wp_apply wp_load_slice_index
      (slice.mk (arrayIndexRef w8 (sint.Z (W64 26)) h_ptr) (W64 32 - W64 26) (W64 32 - W64 26))
      (sint.Z iv) (ofU8 L) DFrac.discard (L[k].toBitVec) Hi.1 $$ [] as -
    · isplitr
      · iExactEq Hm; rfl
      ipureintro
      simp only [ofU8, List.getElem?_map]
      rw [List.getElem?_eq_getElem hk]
      rfl
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    ipureintro
    have hnext : (sint.Z (iv + W64 1)).toNat = k + 1 := by word
    refine ⟨⟨by word, by word⟩, ?_⟩
    rw [hnext, obsFold_take_succ L k hk]
    have hlt := obsFold_take_lt L k (by omega)
    have hp : 256 ^ k ≤ 256 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    have hbound : uint.Z nv < 2 ^ 56 := by
      rw [Hn]; have : (256 : Nat) ^ 5 < 2 ^ 56 := by decide
      omega
    rw [obs_shl8_or nv _ hbound, Hn]
    have : uint.Z L[k].toBitVec = (L[k].toNat : Int) := rfl
    rw [this]
    push_cast
    rfl
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hend : (sint.Z iv).toNat = 6 := by omega
    rw [hend, ← hLl, List.take_length] at Hn
    have hob : _root_.PqChain.Tx.obscuringFactor (toU8 a) (toU8 b) = obsFold L := by
      rw [hL, hH]
      simp [_root_.PqChain.Tx.obscuringFactor, obsFold, toU8]
    have e : nv = W64 (_root_.PqChain.Tx.obscuringFactor (toU8 a) (toU8 b) : Int) := by
      rw [hob, ← Hn]; word
    rw [← e]
    iapply HΦ
    itrivial

end

end Builders2
end PqGoose
end Perennial
