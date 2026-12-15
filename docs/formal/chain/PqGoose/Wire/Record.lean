import PqGoose.Wire.BigSize
import PqGoose.Wire.TlvPure
/-!
  # `pqwire.ReadRecord` is the TLV record decoder

  Checked claims:

  * `wpReadRecord`: given read access to a slice holding `bs`, the
    translated `ReadRecord` returns the nil error, a record and the bytes
    after it exactly when `PqChain.Wire`'s record codec decodes that record
    and leaves those bytes, and a non-nil error exactly when it fails.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqwire.Assumptions]

omit [pqwire.Assumptions] in
theorem ReadBigSizeOut_none {bs : List w8} {n rest err}
    (h : _root_.PqChain.Wire.BigSize.decode (toU8 bs) = none) :
    ReadBigSizeOut (GF := GF) bs n rest err ⊢ ⌜err ≠ interface.nil⌝ := by
  simp only [ReadBigSizeOut, h]; exact .rfl

omit [pqwire.Assumptions] in
theorem ReadBigSizeOut_some {bs : List w8} {n rest err v r}
    (h : _root_.PqChain.Wire.BigSize.decode (toU8 bs) = some (v, r)) :
    ReadBigSizeOut (GF := GF) bs n rest err ⊢
      ⌜err = interface.nil ∧ n = v.toBitVec⌝ ∗ rest ↦*□ ofU8 r := by
  simp only [ReadBigSizeOut, h]; exact .rfl

/-- What `ReadRecord` returns, against the Lean record codec. -/
noncomputable def ReadRecordOut (bs : List w8) (rd : pqwire.Record) (rest : GoSlice)
    (err : GoInterface) : IProp GF :=
  match _root_.BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.TlvRecord) (toU8 bs) with
  | some (r, tl) => iprop(⌜err = interface.nil ∧ rd.Type' = r.type.toBitVec⌝ ∗
      rd.Value' ↦*□ ofU8 r.value.1 ∗ rest ↦*□ ofU8 tl)
  | none => iprop(⌜err ≠ interface.nil⌝)

omit [pqwire.Assumptions] in
theorem ReadRecordOut_none {bs : List w8} {rd rest err}
    (h : _root_.BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.TlvRecord) (toU8 bs) = none) :
    ReadRecordOut (GF := GF) bs rd rest err ⊢ ⌜err ≠ interface.nil⌝ := by
  simp only [ReadRecordOut, h]; exact .rfl

omit [pqwire.Assumptions] in
theorem ReadRecordOut_some {bs : List w8} {rd rest err r tl}
    (h : _root_.BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.TlvRecord) (toU8 bs) =
      some (r, tl)) :
    ReadRecordOut (GF := GF) bs rd rest err ⊢
      ⌜err = interface.nil ∧ rd.Type' = r.type.toBitVec⌝ ∗
        rd.Value' ↦*□ ofU8 r.value.1 ∗ rest ↦*□ ofU8 tl := by
  simp only [ReadRecordOut, h]; exact .rfl

theorem wpReadRecord (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List w8)
    (eShort eNon : GoInterface) (hShort : eShort ≠ interface.nil) :
    {{ (s ↦*□ bs ∗ globalAddr pqwire.ErrShort ↦□ eShort ∗
        globalAddr pqwire.ErrNonMinimal ↦□ eNon ∗ isPkgInit pkg_id.fmt : IProp GF) }}
      (App (Val #(functions pqwire.ReadRecord [])) (Val #s))
    {{ (rd : pqwire.Record) (rest : GoSlice) (err : GoInterface),
        RET (PairV (PairV #rd #rest) #err); ReadRecordOut bs rd rest err }} := by
  wp_start as ⟨#Hs, #HeS, #HeN, #Hfmt⟩
  wp_auto
  wp_apply (wpReadBigSize Errorf s bs eShort eNon hShort) as %t %r1 %e1 Hout1
  · isplitr; iexact Hs; isplitr; iexact HeS; isplitr; iexact HeN; iexact Hfmt
  cases hd1 : _root_.PqChain.Wire.BigSize.decode (toU8 bs) with
  | none =>
    ihave %He1 := ReadBigSizeOut_none hd1 $$ Hout1
    cases e1 with
    | nil => exact absurd rfl He1
    | ok i1 => ?_
    wp_auto
    iapply HΦ
    simp only [ReadRecordOut, _root_.PqGoose.Wire.decodeRecord_none_type _ hd1]
    ipureintro
    exact He1
  | some p1 =>
    obtain ⟨v1, tl1⟩ := p1
    ihave ⟨%He1, #Hr1⟩ := ReadBigSizeOut_some hd1 $$ Hout1
    obtain ⟨rfl, rfl⟩ := He1
    wp_auto
    wp_apply (wpReadBigSize Errorf r1 (ofU8 tl1) eShort eNon hShort) as %n %r2 %e2 Hout2
    · isplitr; iexact Hr1; isplitr; iexact HeS; isplitr; iexact HeN; iexact Hfmt
    cases hd2 : _root_.PqChain.Wire.BigSize.decode tl1 with
    | none =>
      have hd2' : _root_.PqChain.Wire.BigSize.decode (toU8 (ofU8 tl1)) = none := by
        rw [toU8_ofU8]; exact hd2
      ihave %He2 := ReadBigSizeOut_none hd2' $$ Hout2
      cases e2 with
      | nil => exact absurd rfl He2
      | ok i2 => ?_
      wp_auto
      iapply HΦ
      simp only [ReadRecordOut, _root_.PqGoose.Wire.decodeRecord_none_len _ _ _ hd1 hd2]
      ipureintro
      exact He2
    | some p2 =>
      obtain ⟨v2, tl2⟩ := p2
      have hd2' : _root_.PqChain.Wire.BigSize.decode (toU8 (ofU8 tl1)) = some (v2, tl2) := by
        rw [toU8_ofU8]; exact hd2
      ihave ⟨%He2, #Hr2⟩ := ReadBigSizeOut_some hd2' $$ Hout2
      obtain ⟨rfl, rfl⟩ := He2
      wp_auto
      ihave %Hl2 := ownSlice_len $$ Hr2
      ihave %Hw2 := ownSlice_wf $$ Hr2
      have hlenR : uint.Z r2.len = (tl2.length : Int) := by
        have h := Hl2.1
        rw [length_ofU8] at h
        rw [h, show sint.nat r2.len = (sint.Z r2.len).toNat from rfl]
        have : uint.Z r2.len = sint.Z r2.len := by
          have := Hw2.1; word
        omega
      have hv2 : uint.Z v2.toBitVec = (v2.toNat : Int) := by simp [uint.Z]
      wp_if_destruct
      · wp_apply wp_slice_literal (V := GoInterface)
          [eShort, interface.mkOk go.uint64 #v2.toBitVec, interface.mkOk go.int #r2.len]
        isplitr
        · ipureintro; rfl
        iintro %args ⟨Hargs, -⟩
        try wp_auto
        wp_apply (Errorf _ _ _ _) $$ [Hargs] as %e %He0
        · iexact Hargs
        try wp_auto
        iapply HΦ
        have hshort : tl2.length < v2.toNat := by omega
        simp only [ReadRecordOut,
          _root_.PqGoose.Wire.decodeRecord_none_short _ _ _ _ _ hd1 hd2 hshort]
        ipureintro
        exact He0
      have hle : v2.toNat ≤ tl2.length := by omega
      have hsv : sint.Z v2.toBitVec = (v2.toNat : Int) := by
        have h1 : uint.Z v2.toBitVec ≤ uint.Z r2.len := by omega
        have h2 : uint.Z r2.len = sint.Z r2.len := by have := Hw2.1; word
        have h3 : sint.Z v2.toBitVec = uint.Z v2.toBitVec := by word
        rw [h3, hv2]
      have Hbd : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z v2.toBitVec ∧
          sint.Z v2.toBitVec ≤ sint.Z r2.cap := by
        refine ⟨by decide, by rw [hsv, show sint.Z (W64 0) = 0 from rfl]; omega, ?_⟩
        rw [hsv]; have : uint.Z r2.len = sint.Z r2.len := by have := Hw2.1; word
        omega
      simp only [Hbd, _root_.and_self, ↓reduceIte]
      wp_auto
      have hcl : uint.Z r2.len = sint.Z r2.len := by have := Hw2.1; word
      have Hbd2 : 0 ≤ sint.Z v2.toBitVec ∧ sint.Z v2.toBitVec ≤ sint.Z r2.len ∧
          sint.Z r2.len ≤ sint.Z r2.cap := ⟨by omega, by omega, Hw2.2⟩
      simp only [Hbd2, _root_.and_self, ↓reduceIte]
      wp_auto
      ihave Hval := ownSlice_window GF r2 (ofU8 tl2) (W64 0) v2.toBitVec
        ⟨by decide, Hbd.2.1, by omega⟩ $$ Hr2
      ihave Hrest := ownSlice_suffix GF r2 (ofU8 tl2) v2.toBitVec ⟨by omega, by omega⟩ $$ Hr2
      iapply HΦ
      obtain ⟨rd, hrd, hty, hval⟩ :=
        _root_.PqGoose.Wire.decodeRecord_some _ _ _ _ _ hd1 hd2 hle
      simp only [ReadRecordOut, hrd]
      have hn : sint.nat v2.toBitVec = v2.toNat := by
        rw [show sint.nat v2.toBitVec = (sint.Z v2.toBitVec).toNat from rfl, hsv]; simp
      have h0 : sint.nat (W64 0) = 0 := rfl
      rw [hn, h0] at *
      isplitr
      · ipureintro; exact ⟨trivial, by rw [hty]⟩
      isplitr
      · have hsub : subslice 0 v2.toNat (ofU8 tl2) = (ofU8 tl2).take v2.toNat := by
          simp [subslice]
        rw [hsub] at *
        rw [hval, ofU8_take]; iexact Hval
      rw [ofU8_drop]; iexact Hrest

end

end PqGoose
end Perennial
