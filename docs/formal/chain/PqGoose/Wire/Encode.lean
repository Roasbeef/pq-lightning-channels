import PqGoose.Binary
import PqGoose.Wire.Stream
/-!
  # The `pqwire` encoders are the `PqChain.Wire` encoders

  Checked claims:

  * `bigSize_one`, `bigSize_two`, `bigSize_four`, `bigSize_eight`: the
    bytes of `BigSize.encode` in each of its four forms, as the Go encoder
    computes them.
  * `wpAppendBigSize`: the translated `AppendBigSize` appends
    `PqChain.Wire.BigSize.encode` of the value.
  * `wpAppendRecord`: the translated `AppendRecord` appends the encoding of
    the record under `PqChain.Wire`'s record codec.
  * `wpEncodeStream`: the translated `EncodeStream` returns the records'
    encodings one after another, `encodeMany`, which for a stream is
    `PqChain.Wire`'s stream encoder.
  * `wpEncodeDecodeStream`: decoding with `DecodeStream` what
    `EncodeStream` returns gives the records back, type for type and value
    for value, when their types strictly increase.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

theorem bigSize_one (n : w64) (h : uint.Z n < uint.Z (W64 253)) :
    ofU8 (_root_.PqChain.Wire.BigSize.encode ⟨n⟩) = [W8 (uint.Z n)] := by
  have h' : n.toNat < 253 := by simp [uint.Z] at h; omega
  have : (⟨n⟩ : UInt64) < 0xFD := by rw [UInt64.lt_iff_toNat_lt]; simpa using h'
  simp only [_root_.PqChain.Wire.BigSize.encode, this, ↓reduceIte, ofU8, List.map]
  congr 1

theorem bigSize_two (n : w64) (h1 : ¬ uint.Z n < uint.Z (W64 253)) (h2 : uint.Z n < uint.Z (W64 65536)) :
    ofU8 (_root_.PqChain.Wire.BigSize.encode ⟨n⟩) =
      W8 253 :: [W8 (uint.Z (W16 (uint.Z n) >>> W64 8)), W8 (uint.Z (W16 (uint.Z n)))] := by
  have h1' : ¬ n.toNat < 253 := by simp [uint.Z] at h1; omega
  have h2' : n.toNat < 65536 := by simp [uint.Z] at h2; omega
  have a : ¬ (⟨n⟩ : UInt64) < 0xFD := by rw [UInt64.lt_iff_toNat_lt]; simpa using h1'
  have b : (⟨n⟩ : UInt64) < 2 ^ 16 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec, show ((2:UInt64)^16).toNat = 65536 from rfl]; omega
  simp only [_root_.PqChain.Wire.BigSize.encode, a, b, ↓reduceIte, ofU8, List.map,
    _root_.PqChain.Wire.BigSize.encodeFixedWidth, _root_.PqChain.Wire.encodeBitVecBE,
    BtcLean.Serialize.encodeBitVecLE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W16, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

theorem bigSize_four (n : w64) (h1 : ¬ uint.Z n < uint.Z (W64 253)) (h2 : ¬ uint.Z n < uint.Z (W64 65536))
    (h3 : uint.Z n < uint.Z (W64 4294967296)) :
    ofU8 (_root_.PqChain.Wire.BigSize.encode ⟨n⟩) =
      W8 254 :: [W8 (uint.Z (W32 (uint.Z n) >>> W64 24)), W8 (uint.Z (W32 (uint.Z n) >>> W64 16)),
        W8 (uint.Z (W32 (uint.Z n) >>> W64 8)), W8 (uint.Z (W32 (uint.Z n)))] := by
  have h1' : ¬ n.toNat < 253 := by simp [uint.Z] at h1; omega
  have h2' : ¬ n.toNat < 65536 := by simp [uint.Z] at h2; omega
  have h3' : n.toNat < 4294967296 := by simp [uint.Z] at h3; omega
  have a : ¬ (⟨n⟩ : UInt64) < 0xFD := by rw [UInt64.lt_iff_toNat_lt]; simpa using h1'
  have b : ¬ (⟨n⟩ : UInt64) < 2 ^ 16 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec, show ((2:UInt64)^16).toNat = 65536 from rfl]; omega
  have c : (⟨n⟩ : UInt64) < 2 ^ 32 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec, show ((2:UInt64)^32).toNat = 4294967296 from rfl]; omega
  simp only [_root_.PqChain.Wire.BigSize.encode, a, b, c, ↓reduceIte, ofU8, List.map,
    _root_.PqChain.Wire.BigSize.encodeFixedWidth, _root_.PqChain.Wire.encodeBitVecBE,
    BtcLean.Serialize.encodeBitVecLE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)))) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W32, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

theorem bigSize_eight (n : w64) (h1 : ¬ uint.Z n < uint.Z (W64 253)) (h2 : ¬ uint.Z n < uint.Z (W64 65536))
    (h3 : ¬ uint.Z n < uint.Z (W64 4294967296)) :
    ofU8 (_root_.PqChain.Wire.BigSize.encode ⟨n⟩) =
      W8 255 :: [W8 (uint.Z (n >>> W64 56)), W8 (uint.Z (n >>> W64 48)),
        W8 (uint.Z (n >>> W64 40)), W8 (uint.Z (n >>> W64 32)),
        W8 (uint.Z (n >>> W64 24)), W8 (uint.Z (n >>> W64 16)),
        W8 (uint.Z (n >>> W64 8)), W8 (uint.Z n)] := by
  have h1' : ¬ n.toNat < 253 := by simp [uint.Z] at h1; omega
  have h2' : ¬ n.toNat < 65536 := by simp [uint.Z] at h2; omega
  have h3' : ¬ n.toNat < 4294967296 := by simp [uint.Z] at h3; omega
  have a : ¬ (⟨n⟩ : UInt64) < 0xFD := by rw [UInt64.lt_iff_toNat_lt]; simpa using h1'
  have b : ¬ (⟨n⟩ : UInt64) < 2 ^ 16 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec, show ((2:UInt64)^16).toNat = 65536 from rfl]; omega
  have c : ¬ (⟨n⟩ : UInt64) < 2 ^ 32 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec, show ((2:UInt64)^32).toNat = 4294967296 from rfl]; omega
  simp only [_root_.PqChain.Wire.BigSize.encode, a, b, c, ↓reduceIte, ofU8, List.map,
    _root_.PqChain.Wire.BigSize.encodeFixedWidth, _root_.PqChain.Wire.encodeBitVecBE,
    BtcLean.Serialize.encodeBitVecLE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_
    (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)))))))) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    try omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqwire.Assumptions]

-- Keep slice literals folded so that `wp_slice_literal` applies.
attribute [-instance] go.SliceSemantics.composite_literal_slice

set_option hygiene false in
/-- Append the one-byte literal of a branch of `AppendBigSize`. -/
macro "append_prefix" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) s bs _ _ (DFrac.own 1))
    $$ [Hs Hcap Hlit] as %s1 ⟨Hs1, Hcap1, -⟩
  · iframe
  try wp_auto))

/-- `AppendBigSize(b, n)` appends `BigSize.encode n` to the bytes of `b`. -/
theorem wpAppendBigSize (s : GoSlice) (bs : List w8) (n : w64) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(functions pqwire.AppendBigSize [])) (Val #s)) (Val #n))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (_root_.PqChain.Wire.BigSize.encode ⟨n⟩)) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  wp_start as ⟨Hs, Hcap⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · append_prefix
    iapply HΦ
    rw [bigSize_one n (by simpa using Hif.symm)]
    iframe
  have h1 := Hif
  wp_if_destruct
  · append_prefix
    wp_apply (wpBigEndianAppendUint16 s1 _ _) $$ [Hs1 Hcap1] as %s2 Hs2
    · iframe
    try wp_auto
    iapply HΦ
    rw [List.append_assoc, List.singleton_append, ← bigSize_two n (by simpa using h1)
      (by simpa using Hif.symm)]
    iframe
  have h2 := Hif
  wp_if_destruct
  · append_prefix
    wp_apply (wpBigEndianAppendUint32 s1 _ _) $$ [Hs1 Hcap1] as %s2 Hs2
    · iframe
    try wp_auto
    iapply HΦ
    rw [List.append_assoc, List.singleton_append, ← bigSize_four n (by simpa using h1)
      (by simpa using h2) (by simpa using Hif.symm)]
    iframe
  have h3 := Hif
  append_prefix
  wp_apply (wpBigEndianAppendUint64 s1 _ _) $$ [Hs1 Hcap1] as %s2 Hs2
  · iframe
  try wp_auto
  iapply HΦ
  rw [List.append_assoc, List.singleton_append, ← bigSize_eight n (by simpa using h1)
    (by simpa using h2) (by simpa using h3)]
  iframe

/-- `AppendRecord(b, r)` appends the record codec's encoding of the Lean
record `r` that the Go record `rd` holds: its type, and a value slice holding
its value's bytes. -/
theorem wpAppendRecord (s : GoSlice) (bs : List w8) (rd : pqwire.Record)
    (r : _root_.PqChain.Wire.TlvRecord) (dq : DFrac) (hty : rd.Type' = r.type.toBitVec) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗
        rd.Value' ↦*{dq} ofU8 r.value.1 : IProp GF) }}
      (App (App (Val #(functions pqwire.AppendRecord [])) (Val #s)) (Val #rd))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (_root_.BtcLean.Serialize.Codec.encode r)) ∗
        ownSliceCap w8 s' (DFrac.own 1) ∗ rd.Value' ↦*{dq} ofU8 r.value.1 }} := by
  wp_start as ⟨Hs, Hcap, Hv⟩
  wp_auto
  ihave %Hlv := ownSlice_len $$ Hv
  ihave %Hwv := ownSlice_wf $$ Hv
  wp_apply (wpAppendBigSize s bs rd.Type') $$ [Hs Hcap] as %s1 ⟨Hs1, Hcap1⟩
  · iframe
  wp_apply (wpAppendBigSize s1 _ rd.Value'.len) $$ [Hs1 Hcap1] as %s2 ⟨Hs2, Hcap2⟩
  · iframe
  try wp_auto
  wp_apply (wp_slice_append_dfrac (V := w8) (t := go.byte) s2 _ (DFrac.own 1) _ _ dq)
    $$ [Hs2 Hcap2 Hv] as %s3 ⟨Hs3, Hcap3, Hv⟩
  · iframe
    ipureintro; exact DFrac.valid_own_one
  try wp_auto
  iapply HΦ
  have hlen : (⟨rd.Value'.len⟩ : UInt64) = UInt64.ofNat r.value.1.length := by
    have h1 : r.value.1.length = (sint.Z rd.Value'.len).toNat := by
      rw [length_ofU8] at Hlv; exact Hlv.1
    have h2 : uint.Z rd.Value'.len = sint.Z rd.Value'.len := by have := Hwv.1; word
    have h3 : (sint.Z rd.Value'.len).toNat = rd.Value'.len.toNat := by
      rw [← h2]; simp [uint.Z]
    have h4 := rd.Value'.len.isLt
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat_of_lt' (by rw [h1, h3]; exact h4), h1, h3, UInt64.toNat_ofBitVec]
  have e : bs ++ ofU8 (_root_.PqChain.Wire.BigSize.encode ⟨rd.Type'⟩) ++
      ofU8 (_root_.PqChain.Wire.BigSize.encode ⟨rd.Value'.len⟩) ++ ofU8 r.value.1 =
      bs ++ ofU8 (_root_.BtcLean.Serialize.Codec.encode r) := by
    rw [_root_.PqChain.Wire.TlvRecord.encode_eq, hlen, hty]
    show _ = bs ++ ofU8 (_ ++ _root_.PqChain.Wire.encodeVarBytes r.value)
    simp [_root_.PqChain.Wire.encodeVarBytes, ofU8_append]
  rw [e]
  iframe

/-- `EncodeStream(rs)` returns the encodings of the records one after
another, given read access to the slice of Go records and the Lean records
they hold. It does not check their order; for records whose types strictly
increase, the result is `PqChain.Wire`'s stream encoding. -/
theorem wpEncodeStream (rsl : GoSlice) (dq : DFrac) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ rsl ↦*{dq} rds ∗ RecsRep rds rs : IProp GF) }}
      (App (Val #(functions pqwire.EncodeStream [])) (Val #rsl))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.encodeMany rs) ∗ ownSliceCap w8 out (DFrac.own 1) ∗
        rsl ↦*{dq} rds }} := by
  wp_start as ⟨Hrs, #Hrep⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hrs
  iunfold RecsRep at Hrep
  icases Hrep with ⟨%Htys, #Hvals⟩
  have hlen : rds.length = rs.length := by simpa using congrArg List.length Htys
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  ihave IH : iprop(∃ (iv : w64) (bcur : GoSlice) (rv : pqwire.Record),
      "i" ∷ i_ptr ↦ iv ∗ "b" ∷ b_ptr ↦ bcur ∗ "r" ∷ r_ptr ↦ rv ∗
      "Hb" ∷ bcur ↦* ofU8 (_root_.PqChain.Wire.encodeMany (rs.take (sint.Z iv).toNat)) ∗
      "Hbc" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z rsl.len⌝) $$ [i b r Hnil Hcap]
  · iexists _, _, _
    iframe
    rw [show zero_val GoSlice = slice.nil from rfl, show sint.Z (W64 0) = 0 from rfl]
    simp only [Int.toNat_zero, List.take_zero, _root_.PqChain.Wire.encodeMany, List.flatMap_nil,
      ofU8, List.map_nil]
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    ipureintro
    exact ⟨le_refl 0, Hlen.2⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z rsl.len
  · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z rsl.len := ⟨by word, by word⟩
    simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < rds.length := by rw [Hlen.1]; word
    have hj' : (sint.Z iv).toNat < rs.length := by rw [← hlen]; exact hj
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index rsl (sint.Z iv) rds dq rds[(sint.Z iv).toNat] Hi.1 $$ [Hrs] as Hrs
    · iframe; ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    have hz : (rds.zip rs)[(sint.Z iv).toNat]? =
        some (rds[(sint.Z iv).toNat], rs[(sint.Z iv).toNat]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
    ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(p.1.Value' ↦*□ ofU8 p.2.value.1)) hz $$ Hvals
    have hty : rds[(sint.Z iv).toNat].Type' = rs[(sint.Z iv).toNat].type.toBitVec := by
      have := congrArg (·[(sint.Z iv).toNat]?) Htys
      simpa [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] using this
    wp_apply (wpAppendRecord bcur _ rds[(sint.Z iv).toNat] rs[(sint.Z iv).toNat] DFrac.discard hty)
      $$ [Hb Hbc] as %b2 ⟨Hb2, Hbc2, -⟩
    · iframe
      iexact Hv
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    have e : _root_.PqChain.Wire.encodeMany (rs.take (sint.Z iv).toNat ++ [rs[(sint.Z iv).toNat]]) =
        _root_.PqChain.Wire.encodeMany (rs.take (sint.Z iv).toNat) ++
          _root_.BtcLean.Serialize.Codec.encode rs[(sint.Z iv).toNat] := by
      simp only [_root_.PqChain.Wire.encodeMany, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [hnext, List.take_succ_eq_append_getElem hj', e, ofU8_append]
    isplitl [Hb2]
    · iexact Hb2
    ipureintro
    exact hbnd
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hend : (sint.Z iv).toNat = rs.length := by rw [← hlen, Hlen.1]; word
    rw [hend, List.take_length]
    iapply HΦ
    iframe

/-- What `EncodeStream` returns, `DecodeStream` reads back: given Go records
holding Lean records whose types strictly increase, decoding the encoded
stream returns the nil error and Go records holding the same Lean records, in
order. This is the round trip of the stream layer that the message codecs
use, run through the two Go functions, not only through their Lean models;
no message codec is proved to call them. -/
theorem wpEncodeDecodeStream (Errorf : ErrorfContract GF) (rsl : GoSlice) (dq : DFrac)
    (rds : List pqwire.Record) (rs : List _root_.PqChain.Wire.TlvRecord)
    (hinc : _root_.PqChain.Wire.Increasing rs)
    (eShort eNon eOrd : GoInterface) (hShort : eShort ≠ interface.nil) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ rsl ↦*{dq} rds ∗ RecsRep rds rs ∗
        globalAddr pqwire.ErrShort ↦□ eShort ∗ globalAddr pqwire.ErrNonMinimal ↦□ eNon ∗
        globalAddr pqwire.ErrOrder ↦□ eOrd ∗ isPkgInit pkg_id.fmt : IProp GF) }}
      (App (Val #(functions pqwire.DecodeStream []))
        (App (Val #(functions pqwire.EncodeStream [])) (Val #rsl)))
    {{ (out : GoSlice) (err : GoInterface), RET (PairV #out #err);
        ⌜err = interface.nil⌝ ∗ (∃ rds', out ↦* rds' ∗ RecsRep rds' rs) ∗ rsl ↦*{dq} rds }} := by
  wp_start_folded as ⟨Hrs, #Hrep, #HeS, #HeN, #HeO, #Hfmt⟩
  wp_apply (wpEncodeStream rsl dq rds rs) $$ [Hrs] as %b ⟨Hb, -, Hrs⟩
  · iframe; iexact Hrep
  imod ownSlice_persist $$ Hb with #Hb
  wp_apply (wpDecodeStream Errorf b (ofU8 (_root_.PqChain.Wire.encodeMany rs)) eShort eNon eOrd
    hShort) as %out %err Hout
  · isplitr; iexact Hb; isplitr; iexact HeS; isplitr; iexact HeN; isplitr; iexact HeO
    iexact Hfmt
  have hd : _root_.PqChain.Wire.TlvStream.decode (toU8 (ofU8 (_root_.PqChain.Wire.encodeMany rs))) =
      some ⟨rs, hinc⟩ := by
    rw [toU8_ofU8]
    exact _root_.PqChain.Wire.WholeCodec.decode_encode (α := _root_.PqChain.Wire.TlvStream)
      ⟨rs, hinc⟩
  simp only [DecodeStreamOut, hd]
  icases Hout with ⟨%He, Hout⟩
  iapply HΦ
  iframe
  ipureintro; exact He

end

end PqGoose
end Perennial
