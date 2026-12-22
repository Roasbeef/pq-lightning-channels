import PqGoose.Script.Tagged
import PqGoose.Binary
import BtcLean.Script.Taproot.Hash
import PqGoose.Script.LeafPure
/-!
  # `pqscript.TapLeafHash` and `Leaf.Script`

  Checked claims:

  * `wpAppendCompactSize`: the translated `appendCompactSize` appends
    btclean's `CompactSize.encode` of its argument, through the four
    widths, given the `encoding/binary` specs of `PqGoose.Binary`.
  * `wpTapLeafHash`: the translated `TapLeafHash(v, script)` returns
    btclean's `tapLeafHash v script`, for a script under 2^62 bytes, given
    the `sha256.Sum256` contract.
  * `wpAppendPush`, `wpScriptNum`, `wpAppendNum`, `wpAppendSizedHash`: the
    script helpers append btclean's tokens: a direct push, `ScriptNum.encode`
    of a lock, the minimal push of a number, and the sized hash check.
  * `wpLeafScript`: the translated `Leaf.Script` returns `leafScript` of
    the leaf's requirements, `PqGoose.Script.leafScript`, when the Go
    `Reqs` slice holds them (`ReqsRep`).

  `leafScript` is written in btclean's token vocabulary (`pushToken`,
  `pushNum`, `opToken`, `encodeTokens`). That it equals the script of the
  `LeanScript.Pq.Leaf` PqChain builds for each channel leaf is not proved
  here; the vectors tie those bytes.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-- A CompactSize below 253 is one byte. -/
theorem compactSize_one (n : w64) (h : uint.Z n < uint.Z (W64 253)) :
    ofU8 (BtcLean.CompactSize.encode ⟨n⟩) = [W8 (uint.Z n)] := by
  have h' : n.toNat < 253 := by simp [uint.Z] at h; omega
  have : (⟨n⟩ : UInt64) < 253 := by rw [UInt64.lt_iff_toNat_lt]; simpa using h'
  simp only [BtcLean.CompactSize.encode, this, ↓reduceIte, ofU8, List.map]
  congr 1

/-- A CompactSize from 253 to `0xffff`: `0xfd` and two bytes, low byte
first. -/
theorem compactSize_two (n : w64) (h1 : ¬ uint.Z n < uint.Z (W64 253))
    (h2 : uint.Z n ≤ uint.Z (W64 65535)) :
    ofU8 (BtcLean.CompactSize.encode ⟨n⟩) =
      W8 253 :: [W8 (uint.Z (W16 (uint.Z n))), W8 (uint.Z (W16 (uint.Z n) >>> W64 8))] := by
  have h1' : ¬ n.toNat < 253 := by simp [uint.Z] at h1; omega
  have h2' : n.toNat < 65536 := by simp [uint.Z] at h2; omega
  have a : ¬ (⟨n⟩ : UInt64) < 253 := by rw [UInt64.lt_iff_toNat_lt]; simpa using h1'
  have b : (⟨n⟩ : UInt64) < 2 ^ 16 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec,
      show ((2:UInt64)^16).toNat = 65536 from rfl]; omega
  simp only [BtcLean.CompactSize.encode, a, b, ↓reduceIte, ofU8, List.map,
    BtcLean.CompactSize.encodeFixedWidth, BtcLean.Serialize.encodeBitVecLE, List.map_cons]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W16, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    try omega

/-- A CompactSize from `0x10000` to `0xffffffff`: `0xfe` and four bytes, low
byte first. -/
theorem compactSize_four (n : w64) (h1 : ¬ uint.Z n < uint.Z (W64 253))
    (h2 : ¬ uint.Z n ≤ uint.Z (W64 65535)) (h3 : uint.Z n ≤ uint.Z (W64 4294967295)) :
    ofU8 (BtcLean.CompactSize.encode ⟨n⟩) =
      W8 254 :: [W8 (uint.Z (W32 (uint.Z n))), W8 (uint.Z (W32 (uint.Z n) >>> W64 8)),
        W8 (uint.Z (W32 (uint.Z n) >>> W64 16)), W8 (uint.Z (W32 (uint.Z n) >>> W64 24))] := by
  have h1' : ¬ n.toNat < 253 := by simp [uint.Z] at h1; omega
  have h2' : ¬ n.toNat < 65536 := by simp [uint.Z] at h2; omega
  have h3' : n.toNat < 4294967296 := by simp [uint.Z] at h3; omega
  have a : ¬ (⟨n⟩ : UInt64) < 253 := by rw [UInt64.lt_iff_toNat_lt]; simpa using h1'
  have b : ¬ (⟨n⟩ : UInt64) < 2 ^ 16 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec,
      show ((2:UInt64)^16).toNat = 65536 from rfl]; omega
  have c : (⟨n⟩ : UInt64) < 2 ^ 32 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec,
      show ((2:UInt64)^32).toNat = 4294967296 from rfl]; omega
  simp only [BtcLean.CompactSize.encode, a, b, c, ↓reduceIte, ofU8, List.map,
    BtcLean.CompactSize.encodeFixedWidth, BtcLean.Serialize.encodeBitVecLE, List.map_cons]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)))) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W32, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    try omega

/-- A CompactSize of `0x100000000` or more: `0xff` and eight bytes, low byte
first. -/
theorem compactSize_eight (n : w64) (h1 : ¬ uint.Z n < uint.Z (W64 253))
    (h2 : ¬ uint.Z n ≤ uint.Z (W64 65535)) (h3 : ¬ uint.Z n ≤ uint.Z (W64 4294967295)) :
    ofU8 (BtcLean.CompactSize.encode ⟨n⟩) =
      W8 255 :: [W8 (uint.Z n), W8 (uint.Z (n >>> W64 8)), W8 (uint.Z (n >>> W64 16)),
        W8 (uint.Z (n >>> W64 24)), W8 (uint.Z (n >>> W64 32)), W8 (uint.Z (n >>> W64 40)),
        W8 (uint.Z (n >>> W64 48)), W8 (uint.Z (n >>> W64 56))] := by
  have h1' : ¬ n.toNat < 253 := by simp [uint.Z] at h1; omega
  have h2' : ¬ n.toNat < 65536 := by simp [uint.Z] at h2; omega
  have h3' : ¬ n.toNat < 4294967296 := by simp [uint.Z] at h3; omega
  have a : ¬ (⟨n⟩ : UInt64) < 253 := by rw [UInt64.lt_iff_toNat_lt]; simpa using h1'
  have b : ¬ (⟨n⟩ : UInt64) < 2 ^ 16 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec,
      show ((2:UInt64)^16).toNat = 65536 from rfl]; omega
  have c : ¬ (⟨n⟩ : UInt64) < 2 ^ 32 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofBitVec,
      show ((2:UInt64)^32).toNat = 4294967296 from rfl]; omega
  simp only [BtcLean.CompactSize.encode, a, b, c, ↓reduceIte, ofU8, List.map,
    BtcLean.CompactSize.encodeFixedWidth, BtcLean.Serialize.encodeBitVecLE, List.map_cons]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_
    (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)))))))) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    try omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqscript.Assumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

set_option hygiene false in
/-- Append the one-byte literal of a branch of `appendCompactSize`. -/
macro "cs_prefix" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) s bs _ _ (DFrac.own 1))
    $$ [Hs Hcap Hlit] as %s1 ⟨Hs1, Hcap1, -⟩
  · iframe
  try wp_auto))

set_option hygiene false in
/-- The proof of an `appendCompactSize`: Go's four width cases against
btclean's `CompactSize.encode`. Package pqtx has its own copy of the
function, which this proves too. -/
macro "compact_size_body" : tactic => `(tactic| (
    wp_start as ⟨Hs, Hcap⟩
    wp_auto
    wp_if_destruct
    · cs_prefix
      iapply HΦ
      rw [compactSize_one n (by simpa using Hif.symm)]
      iframe
    have h1 := Hif
    wp_if_destruct
    · cs_prefix
      wp_apply (wpLittleEndianAppendUint16 s1 _ _) $$ [Hs1 Hcap1] as %s2 Hs2
      · iframe
      try wp_auto
      iapply HΦ
      rw [List.append_assoc, List.singleton_append, ← compactSize_two n (by simpa using h1)
        (by simpa using Hif.symm)]
      iframe
    have h2 := Hif
    wp_if_destruct
    · cs_prefix
      wp_apply (wpLittleEndianAppendUint32 s1 _ _) $$ [Hs1 Hcap1] as %s2 Hs2
      · iframe
      try wp_auto
      iapply HΦ
      rw [List.append_assoc, List.singleton_append, ← compactSize_four n (by simpa using h1)
        (by simpa using h2) (by simpa using Hif.symm)]
      iframe
    have h3 := Hif
    cs_prefix
    wp_apply (wpLittleEndianAppendUint64 s1 _ _) $$ [Hs1 Hcap1] as %s2 Hs2
    · iframe
    try wp_auto
    iapply HΦ
    rw [List.append_assoc, List.singleton_append, ← compactSize_eight n (by simpa using h1)
      (by simpa using h2) (by simpa using h3)]
    iframe))

theorem wpAppendCompactSize (s : GoSlice) (bs : List w8) (n : w64) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(functions pqscript.appendCompactSize [])) (Val #s)) (Val #n))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (BtcLean.CompactSize.encode ⟨n⟩)) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  compact_size_body

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- The tag `"TapLeaf"` as the bytes the translation writes. -/
theorem tapLeafTag :
    ofU8 "TapLeaf".toUTF8.toList = [84#8, 97#8, 112#8, 76#8, 101#8, 97#8, 102#8] := by
  decide +kernel

/-- `TapLeafHash(version, script)` returns btclean's `tapLeafHash` of the
version and the script's bytes, for a script under 2^62 bytes. -/
theorem wpTapLeafHash (Sum : Sum256Contract GF) (s : GoSlice) (bs : List w8) (dq : DFrac)
    (v : w8) (small : bs.length < 2 ^ 62) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦*{dq} bs : IProp GF) }}
      (App (App (Val #(functions pqscript.TapLeafHash [])) (Val #v)) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (BtcLean.Script.Taproot.tapLeafHash (UInt8.ofBitVec v)
          (toU8 bs))) : GoArray w8 32);
        s ↦*{dq} bs }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  have hsl : sint.Z s.len = bs.length := by
    have := Hlen.1; rw [this, show sint.nat s.len = (sint.Z s.len).toNat from rfl]; omega
  wp_auto
  have hb : sint.Z s.len < 2 ^ 62 := by rw [hsl]; exact_mod_cast small
  have hcap : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 10 + s.len) :=
    ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; word⟩
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 10 + s.len) hcap) as %sl ⟨Hsl, Hcap, -⟩
  wp_apply wp_slice_literal (V := w8) [v]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl _ _ _ (DFrac.own 1))
    $$ [Hsl Hcap Hlit] as %sl1 ⟨Hsl1, Hcap1, -⟩
  · iframe
  try wp_auto
  wp_apply (wpAppendCompactSize sl1 _ s.len) $$ [Hsl1 Hcap1] as %sl2 ⟨Hsl2, Hcap2⟩
  · iframe
  try wp_auto
  wp_apply (wp_slice_append_dfrac (V := w8) (t := go.byte) sl2 _ (DFrac.own 1) s bs dq)
    $$ [Hsl2 Hcap2 Hs] as %sl3 ⟨Hsl3, Hcap3, Hs⟩
  · iframe
    ipureintro; exact DFrac.valid_own_one
  try wp_auto
  have hcs : (⟨s.len⟩ : UInt64) = UInt64.ofNat bs.length := by
    apply UInt64.toNat_inj.mp
    have h2 : uint.Z s.len = sint.Z s.len := by have := Hwf.1; word
    have h3 : (s.len.toNat : Int) = bs.length := by rw [← hsl, ← h2]
    rw [UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega),
      UInt64.toNat_ofBitVec]
    omega
  have hcl : (BtcLean.CompactSize.encode (UInt64.ofNat bs.length)).length ≤ 9 :=
    BtcLean.CompactSize.encode_length_le _
  have hT := wpTaggedHash Sum "TapLeaf" sl3
    (List.replicate 0 (zero_val w8) ++ [v] ++ ofU8 (BtcLean.CompactSize.encode ⟨s.len⟩) ++ bs)
    (DFrac.own 1) (by rw [hcs]; simp; omega)
  rw [tapLeafTag] at hT
  wp_apply hT $$ [Hsl3] as -
  · iexact Hsl3
  try wp_auto
  have hout : BtcLean.Secp256k1.taggedHash "TapLeaf"
      (toU8 (List.replicate 0 (zero_val w8) ++ [v] ++
        ofU8 (BtcLean.CompactSize.encode ⟨s.len⟩) ++ bs)) =
      BtcLean.Script.Taproot.tapLeafHash (UInt8.ofBitVec v) (toU8 bs) := by
    rw [hcs]
    simp only [List.replicate_zero, List.nil_append, toU8_append, toU8_ofU8,
      BtcLean.Script.Taproot.tapLeafHash, length_toU8]
    rfl
  rw [hout]
  iapply HΦ
  iexact Hs

omit [encoding.binary.Assumptions] in
/-- `appendPush(b, data)` appends the direct push of the data: its length
as a byte, then the bytes. -/
theorem wpAppendPush (s : GoSlice) (bs : List w8) (d : GoSlice) (ds : List w8) (dq : DFrac) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗ d ↦*{dq} ds : IProp GF) }}
      (App (App (Val #(functions pqscript.appendPush [])) (Val #s)) (Val #d))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (LeanScript.encodeToken (LeanScript.pushToken (toU8 ds)))) ∗
        ownSliceCap w8 s' (DFrac.own 1) ∗ d ↦*{dq} ds }} := by
  wp_start as ⟨Hs, Hcap, Hd⟩
  ihave %Hlen := ownSlice_len $$ Hd
  wp_auto
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) s bs _ _ (DFrac.own 1))
    $$ [Hs Hcap Hlit] as %s1 ⟨Hs1, Hcap1, -⟩
  · iframe
  try wp_auto
  wp_apply (wp_slice_append_dfrac (V := w8) (t := go.byte) s1 _ (DFrac.own 1) d ds dq)
    $$ [Hs1 Hcap1 Hd] as %s2 ⟨Hs2, Hcap2, Hd⟩
  · iframe
    ipureintro; exact DFrac.valid_own_one
  try wp_auto
  iapply HΦ
  have e : bs ++ [W8 (sint.Z d.len)] ++ ds =
      bs ++ ofU8 (LeanScript.encodeToken (LeanScript.pushToken (toU8 ds))) := by
    rw [_root_.PqGoose.Script.encodeToken_push, List.append_assoc]
    simp only [ofU8, List.map_cons, length_toU8, List.singleton_append]
    congr 2
    · apply BitVec.eq_of_toNat_eq
      rw [Hlen.1]
      have h0 := Hlen.2
      simp only [sint.nat, sint.Z] at h0 ⊢
      simp [W8]
      omega
    · exact (ofU8_toU8 ds).symm
  rw [e]
  iframe

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- The top-bit test of `scriptNum`: a byte masked with `0x80` is zero exactly
when the byte is below 128. -/
theorem and128 (x : w8) : (x &&& W8 128 = W8 0) ↔ x.toNat < 128 := by
  have key : ∀ n, n < 256 → ((n &&& 128 = 0) ↔ n < 128) := by decide +kernel
  have k := key x.toNat (by simpa using x.isLt)
  constructor
  · intro h
    apply k.mp
    have := congrArg BitVec.toNat h
    simpa [W8] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [W8] using k.mpr h

omit [encoding.binary.Assumptions] in
/-- `scriptNum(n)` returns btclean's `ScriptNum.encode` of `n`. -/
theorem wpScriptNum (n : w32) :
    {{ (True : IProp GF) }}
      (App (Val #(functions pqscript.scriptNum [])) (Val #n))
    {{ (s' : GoSlice), RET #s';
        s' ↦* ofU8 (BtcLean.Script.ScriptNum.encode (n.toNat : Int)) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  wp_start as -
  wp_auto
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  ihave IH : iprop(∃ (nv : w32) (ov : GoSlice) (acc : List UInt8),
      "n" ∷ n_ptr ↦ nv ∗ "out" ∷ out_ptr ↦ ov ∗ "Ho" ∷ ov ↦* ofU8 acc ∗
      "Hoc" ∷ ownSliceCap w8 ov (DFrac.own 1) ∗
      "%Hacc" ∷ ⌜acc ++ BtcLean.Script.ScriptNum.magnitudeBytes nv.toNat =
        BtcLean.Script.ScriptNum.magnitudeBytes n.toNat⌝) $$ [n out Hnil Hcap]
  · iexists n, slice.nil, []
    iframe
    simp only [ofU8, List.map_nil]
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    ipureintro; rfl
  wp_for IH
  by_cases live : uint.Z (W32 0) < uint.Z nv
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    wp_apply wp_slice_literal (V := w8) [_]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_auto
    wp_apply (wp_slice_append (V := w8) (t := go.byte) ov _ _ _ (DFrac.own 1))
      $$ [Ho Hoc Hlit] as %o2 ⟨Ho2, Hoc2, -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, acc ++ [UInt8.ofNat (nv.toNat % 256)]
    have hpos : nv.toNat ≠ 0 := by simp [uint.Z] at live; omega
    have hb : [W8 (uint.Z nv)] = ofU8 [UInt8.ofNat (nv.toNat % 256)] := by
      simp only [ofU8, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      simp [W8, uint.Z]
    rw [hb, ← ofU8_append]
    iframe
    ipureintro
    rw [← Hacc, BtcLean.Script.ScriptNum.magnitudeBytes_of_ne_zero hpos, List.append_assoc,
      List.singleton_append]
    congr 3
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hz : nv.toNat = 0 := by simp [uint.Z] at live; omega
    rw [hz, BtcLean.Script.ScriptNum.magnitudeBytes_zero, List.append_nil] at Hacc
    have henc : BtcLean.Script.ScriptNum.encode (n.toNat : Int) = _root_.PqGoose.Script.scriptNumGo n.toNat :=
      (_root_.PqGoose.Script.scriptNum_eq _).symm
    rw [henc]
    unfold _root_.PqGoose.Script.scriptNumGo
    simp only [← Hacc]
    ihave %Hlo := ownSlice_len $$ Ho
    rcases List.eq_nil_or_concat acc with h | ⟨low, top, rfl⟩
    · subst h
      have h0 : ¬ sint.Z (W64 0) < sint.Z ov.len := by
        rw [show sint.Z (W64 0) = 0 from rfl]
        have := Hlo.1
        rw [length_ofU8, show sint.nat ov.len = (sint.Z ov.len).toNat from rfl] at this
        simp at this; omega
      simp only [decide_eq_false h0]
      wp_auto
      iapply HΦ
      iframe
    · have hl : sint.Z ov.len = low.length + 1 := by
        have := Hlo.1
        rw [length_ofU8, show sint.nat ov.len = (sint.Z ov.len).toNat from rfl,
          List.length_concat] at this
        have := Hlo.2
        omega
      have h0 : sint.Z (W64 0) < sint.Z ov.len := by
        rw [show sint.Z (W64 0) = 0 from rfl]; omega
      simp only [decide_eq_true h0]
      wp_auto
      have hi : sint.Z (ov.len - W64 1) = low.length := by word
      have Hbd : 0 ≤ sint.Z (ov.len - W64 1) ∧ sint.Z (ov.len - W64 1) < sint.Z ov.len := by
        omega
      simp only [Hbd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index ov (sint.Z (ov.len - W64 1)) (ofU8 (low.concat top)) (DFrac.own 1)
        top.toBitVec Hbd.1 $$ [Ho] as Ho
      · iframe; ipureintro
        rw [hi]; simp [ofU8]
      simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
        Option.some_or]
      by_cases ht : top.toNat < 128
      · have hm : top.toBitVec &&& W8 128 = W8 0 := (and128 _).mpr ht
        simp only [hm, decide_true, Bool.not_true, ht, ↓reduceIte]
        wp_auto
        iapply HΦ
        rw [← List.concat_eq_append]
        iframe
      · have hm : ¬ top.toBitVec &&& W8 128 = W8 0 := fun h => ht ((and128 _).mp h)
        simp only [hm, decide_false, Bool.not_false, ht, ↓reduceIte]
        wp_auto
        wp_apply wp_slice_literal (V := w8) [_]
        isplitr
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        wp_auto
        wp_apply (wp_slice_append (V := w8) (t := go.byte) ov _ _ _ (DFrac.own 1))
          $$ [Ho Hoc Hlit] as %o2 ⟨Ho2, Hoc2, -⟩
        · iframe
        try wp_auto
        iapply HΦ
        have e : ofU8 (low ++ [top]) ++ [W8 0] = ofU8 (low ++ [top] ++ [0]) := by
          simp [ofU8]
        rw [← e]
        iframe

set_option hygiene false in
/-- Append a slice literal of one byte to the slice held by `Hb` and `Hbc`,
renaming the result back to `Hb` and `Hbc`. -/
macro "app_lit1" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  try wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) _ _ _ _ (DFrac.own 1))
    $$ [Hb Hbc Hlit] as %sb ⟨Hb, Hbc, -⟩
  · iframe
  try wp_auto))

omit [encoding.binary.Assumptions] in
/-- `appendNum(b, n)` appends btclean's minimal push of `n`. -/
theorem wpAppendNum (s : GoSlice) (bs : List w8) (n : w32) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(functions pqscript.appendNum [])) (Val #s)) (Val #n))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (LeanScript.encodeToken (LeanScript.pushNum n.toNat))) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  wp_start as ⟨Hb, Hbc⟩
  wp_auto
  wp_if_destruct
  · app_lit1
    iapply HΦ
    have h0 : n.toNat = 0 := by simp at Hif; subst Hif; rfl
    rw [h0]
    iframe
  have h0 : n.toNat ≠ 0 := by
    intro h; apply Hif; simp; exact BitVec.eq_of_toNat_eq h
  wp_if_destruct
  · app_lit1
    iapply HΦ
    have h16 : n.toNat ≤ 16 := by simp [uint.Z] at Hif; omega
    have e : [W8 (uint.Z (W32 80 + n))] =
        ofU8 (LeanScript.encodeToken (LeanScript.pushNum n.toNat)) := by
      simp only [LeanScript.pushNum, h0, h16, ↓reduceIte, LeanScript.opToken,
        LeanScript.encodeToken, ofU8, List.map]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [uint.Z, W8, W32]
      omega
    rw [← e]
    iframe
  have h16 : ¬ n.toNat ≤ 16 := by simp [uint.Z] at Hif; omega
  wp_apply (wpScriptNum n) as %sn ⟨Hsn, Hsnc⟩
  wp_apply (wpAppendPush _ bs sn _ (DFrac.own 1)) $$ [Hb Hbc Hsn] as %s' ⟨Hb, Hbc, -⟩
  · iframe
  try wp_auto
  iapply HΦ
  simp only [LeanScript.pushNum, h0, h16, ↓reduceIte, toU8_ofU8]
  iframe

omit [encoding.binary.Assumptions] in
/-- `appendSizedHash(b, d)` appends `OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256
<d>`. -/
theorem wpAppendSizedHash (s : GoSlice) (bs : List w8) (d : List w8) (hd : d.length = 32) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(functions pqscript.appendSizedHash [])) (Val #s))
        (Val #(array.mk 32 d : GoArray w8 32)))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (LeanScript.encodeTokens [LeanScript.opToken 0x82,
          LeanScript.pushToken [0x20], LeanScript.opToken 0x88, LeanScript.opToken 0xa8,
          LeanScript.pushToken (toU8 d)])) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  wp_start as ⟨Hb, Hbc⟩
  wp_auto
  app_lit1
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit2 ⟨Hlit2, -⟩
  wp_apply (wpAppendPush _ _ _ _ (DFrac.own 1)) $$ [Hb Hbc Hlit2] as %s2 ⟨Hb, Hbc, -⟩
  · iframe
  try wp_auto
  wp_apply wp_slice_literal (V := w8) [_, _]
  isplitr
  · ipureintro; rfl
  iintro %lit3 ⟨Hlit3, -⟩
  try wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) _ _ _ _ (DFrac.own 1))
    $$ [Hb Hbc Hlit3] as %s3 ⟨Hb, Hbc, -⟩
  · iframe
  try wp_auto
  rw [slice_arrayIndexRef_zero32]
  ihave Hsd := slice_array (GF := GF) d_ptr 32 (array.mk 32 d) (by simp [hd]) $$ d
  wp_apply (wpAppendPush _ _ _ _ (DFrac.own 1)) $$ [Hb Hbc Hsd] as %s4 ⟨Hb, Hbc, -⟩
  · iframe
  try wp_auto
  iapply HΦ
  have e : bs ++ [W8 130] ++ ofU8 (LeanScript.encodeToken (LeanScript.pushToken (toU8 [W8 32]))) ++
      [W8 136, W8 168] ++
      ofU8 (LeanScript.encodeToken (LeanScript.pushToken (toU8 (array.mk 32 d).arr))) =
      bs ++ ofU8 (LeanScript.encodeTokens [LeanScript.opToken 0x82,
          LeanScript.pushToken [0x20], LeanScript.opToken 0x88, LeanScript.opToken 0xa8,
          LeanScript.pushToken (toU8 d)]) := by
    simp only [LeanScript.encodeTokens, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ofU8_append, List.append_assoc]
    rfl
  rw [e]
  iframe

/-- A Go `Req` holds the Lean requirement: its kind, and the key, digest or
lock the kind reads. A key is held read-only, under `↦*□`. -/
noncomputable def ReqRep (g : pqscript.Req) : _root_.PqGoose.Script.Req → IProp GF
  | .sig k => iprop(⌜g.Kind' = W8 0⌝ ∗ g.Key' ↦*□ ofU8 k)
  | .hash d => iprop(⌜g.Kind' = W8 1 ∧ g.Digest' = array.mk 32 (ofU8 d) ∧ d.length = 32⌝)
  | .hashUnsized d => iprop(⌜g.Kind' = W8 2 ∧ g.Digest' = array.mk 32 (ofU8 d) ∧ d.length = 32⌝)
  | .older n => iprop(⌜g.Kind' = W8 3 ∧ g.Lock'.n'.toNat = n⌝)
  | .after n => iprop(⌜g.Kind' = W8 4 ∧ g.Lock'.n'.toNat = n⌝)
  | .sigByHash k d => iprop(⌜g.Kind' = W8 5 ∧ g.Digest' = array.mk 32 (ofU8 d) ∧ d.length = 32⌝ ∗
      g.Key' ↦*□ ofU8 k)

instance ReqRep_persistent (g : pqscript.Req) (r : _root_.PqGoose.Script.Req) :
    Persistent (ReqRep (GF := GF) g r) := by
  cases r <;> unfold ReqRep <;> infer_instance

/-- A Go slice of `Req` values holds a Lean requirement list, entry by entry. -/
noncomputable def ReqsRep (gs : List pqscript.Req) (rs : List _root_.PqGoose.Script.Req) :
    IProp GF :=
  iprop(⌜gs.length = rs.length⌝ ∗ [∗list] p ∈ gs.zip rs, ReqRep p.1 p.2)

instance ReqsRep_persistent (gs : List pqscript.Req) (rs : List _root_.PqGoose.Script.Req) :
    Persistent (ReqsRep (GF := GF) gs rs) := by
  unfold ReqsRep; infer_instance

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- Appending the bytes of one requirement's tokens. -/
theorem tok_step (P : List BtcLean.Script.Token) (lst : Bool) (r : _root_.PqGoose.Script.Req)
    (a : List w8) (h : a = ofU8 (LeanScript.encodeTokens (_root_.PqGoose.Script.reqTokens lst r))) :
    ofU8 (LeanScript.encodeTokens P) ++ a =
      ofU8 (LeanScript.encodeTokens (P ++ _root_.PqGoose.Script.reqTokens lst r)) := by
  rw [h, LeanScript.encodeTokens, LeanScript.encodeTokens, LeanScript.encodeTokens,
    List.flatMap_append, ofU8_append]

set_option hygiene false in
/-- Append a slice literal of two bytes, as `app_lit1` does one. -/
macro "app_lit2" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := w8) [_, _]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  try wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) _ _ _ _ (DFrac.own 1))
    $$ [Hb Hbc Hlit] as %sb ⟨Hb, Hbc, -⟩
  · iframe
  try wp_auto))

set_option hygiene false in
/-- The end of one turn of the `Leaf.Script` loop: `e` says the bytes now in
`Hb` are the tokens of the first `j + 1` requirements. -/
macro "req_post" : tactic => `(tactic| (
  wp_for_post
  iframe
  iexists _, _, _
  iframe
  simp only [List.append_assoc]
  rw [hnext, hstep, ← tok_step _ _ _ _ ?bytes]
  isplitl [Hb]
  · iexact Hb
  ipureintro
  exact hbnd
  case bytes =>
    simp only [LeanScript.encodeTokens, _root_.PqGoose.Script.reqTokens, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ofU8_append, toU8_ofU8, List.append_assoc]
    rfl))

omit [encoding.binary.Assumptions] in
/-- `Leaf.Script` returns the Lean script of the leaf's requirements. -/
theorem wpLeafScript (lv : pqscript.Leaf) (dq : DFrac) (gs : List pqscript.Req)
    (rs : List _root_.PqGoose.Script.Req) :
    {{ (lv.Reqs' ↦*{dq} gs ∗ ReqsRep gs rs : IProp GF) }}
      (App (Val (lv @!! pqscript.Leaf.ty @!! go!"Script")) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqGoose.Script.leafScript rs) ∗ ownSliceCap w8 out (DFrac.own 1) ∗
        lv.Reqs' ↦*{dq} gs }} := by
  wp_start as ⟨Hrs, #Hrep⟩
  wp_auto
  rename_i ki_ptr
  ihave %Hlen := ownSlice_len $$ Hrs
  iunfold ReqsRep at Hrep
  icases Hrep with ⟨%hlen, #Hreqs⟩
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  ihave IH : iprop(∃ (iv kv : w64) (bcur : GoSlice),
      "i" ∷ i_ptr ↦ iv ∗ "k" ∷ ki_ptr ↦ kv ∗ "b" ∷ b_ptr ↦ bcur ∗ "l" ∷ l_ptr ↦ lv ∗
      "Hb" ∷ bcur ↦* ofU8 (LeanScript.encodeTokens (_root_.PqGoose.Script.leafTokensFrom
        rs.length 0 (rs.take (sint.Z iv).toNat))) ∗
      "Hbc" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z lv.Reqs'.len⌝) $$ [-HΦ Hrs «$res0»]
  · iexists _, _, _
    iframe
    rw [show zero_val GoSlice = slice.nil from rfl, show sint.Z (W64 0) = 0 from rfl]
    simp only [Int.toNat_zero, List.take_zero, _root_.PqGoose.Script.leafTokensFrom,
      LeanScript.encodeTokens, List.flatMap_nil, ofU8, List.map_nil]
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    ipureintro
    exact ⟨le_refl 0, Hlen.2⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z lv.Reqs'.len
  · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z lv.Reqs'.len :=
      ⟨by word, by word⟩
    simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < gs.length := by rw [Hlen.1]; word
    have hj' : (sint.Z iv).toNat < rs.length := by rw [← hlen]; exact hj
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index lv.Reqs' (sint.Z iv) gs dq gs[(sint.Z iv).toNat] Hi.1 $$ [Hrs] as Hrs
    · iframe; ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    have hz : (gs.zip rs)[(sint.Z iv).toNat]? =
        some (gs[(sint.Z iv).toNat], rs[(sint.Z iv).toNat]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
    ihave #Hr := BigSepL.bigSepL_lookup (Φ := fun _ p => ReqRep (GF := GF) p.1 p.2) hz $$ Hreqs
    have hlast : decide (iv = lv.Reqs'.len - W64 1) =
        ((sint.Z iv).toNat + 1 == rs.length) := by
      have hl : (rs.length : Int) = sint.Z lv.Reqs'.len := by
        rw [← hlen, Hlen.1, show sint.nat lv.Reqs'.len = (sint.Z lv.Reqs'.len).toNat from rfl]
        omega
      by_cases h : iv = lv.Reqs'.len - W64 1
      · subst h
        simp only [decide_true]
        symm; rw [beq_iff_eq]
        have : sint.Z (lv.Reqs'.len - W64 1) = sint.Z lv.Reqs'.len - 1 := by word
        omega
      · simp only [h, decide_false]
        symm; rw [beq_eq_false_iff_ne]
        intro h2; apply h
        have h3 : sint.Z iv = sint.Z lv.Reqs'.len - 1 := by omega
        word
    rw [hlast]
    have hstep := _root_.PqGoose.Script.leafTokens_snoc rs (sint.Z iv).toNat hj'
    generalize gs[(sint.Z iv).toNat] = g at *
    generalize hrj : rs[(sint.Z iv).toNat] = r at *
    generalize ((sint.Z iv).toNat + 1 == rs.length) = lst at *
    cases r with
    | sig k =>
      iunfold ReqRep at Hr
      icases Hr with ⟨%hk, #Hkey⟩
      simp only at hk
      rw [hk]
      wp_auto
      wp_apply (wpAppendPush bcur _ g.Key' (ofU8 k) DFrac.discard) $$ [Hb Hbc] as %sb ⟨Hb, Hbc, -⟩
      · iframe; iexact Hkey
      try wp_auto
      cases lst <;> (try wp_auto) <;> app_lit1
      all_goals req_post
    | hash d =>
      iunfold ReqRep at Hr
      icases Hr with %hk
      obtain ⟨hk, hdg, hd⟩ := hk
      simp only at hk hdg
      rw [hk]
      wp_auto
      rw [hdg]
      wp_apply (wpAppendSizedHash bcur _ (ofU8 d) (by simp [hd])) $$ [Hb Hbc] as %sb ⟨Hb, Hbc⟩
      · iframe
      try wp_auto
      cases lst <;> (try wp_auto) <;> app_lit1
      all_goals req_post
    | hashUnsized d =>
      iunfold ReqRep at Hr
      icases Hr with %hk
      obtain ⟨hk, hdg, hd⟩ := hk
      simp only at hk hdg
      rw [hk]
      wp_auto
      app_lit1
      icases (pqscript.Req.Req_access_load_Digest (GF := GF) r_ptr g (DFrac.own 1)).access_strict $$ r
        with ⟨Hdg, -⟩
      rw [slice_arrayIndexRef_zero32, hdg]
      ihave Hsd := slice_array (GF := GF) _ 32 (array.mk 32 (ofU8 d)) (by simp [hd]) $$ Hdg
      wp_apply (wpAppendPush _ _ _ _ (DFrac.own 1)) $$ [Hb Hbc Hsd] as %s2 ⟨Hb, Hbc, -⟩
      · iframe
      try wp_auto
      app_lit1
      req_post
    | older n =>
      iunfold ReqRep at Hr
      icases Hr with %hk
      obtain ⟨hk, hn⟩ := hk
      simp only at hk hn
      rw [hk]
      wp_auto
      wp_apply (wpAppendNum _ _ g.Lock'.n') $$ [Hb Hbc] as %sb ⟨Hb, Hbc⟩
      · iframe
      try wp_auto
      app_lit1
      rw [hn] at *
      req_post
    | after n =>
      iunfold ReqRep at Hr
      icases Hr with %hk
      obtain ⟨hk, hn⟩ := hk
      simp only at hk hn
      rw [hk]
      wp_auto
      wp_apply (wpAppendNum _ _ g.Lock'.n') $$ [Hb Hbc] as %sb ⟨Hb, Hbc⟩
      · iframe
      try wp_auto
      app_lit1
      rw [hn] at *
      req_post
    | sigByHash k d =>
      iunfold ReqRep at Hr
      icases Hr with ⟨%hk, -⟩
      obtain ⟨hk, hdg, hd⟩ := hk
      simp only at hk hdg
      rw [hk]
      wp_auto
      app_lit2
      icases (pqscript.Req.Req_access_load_Digest (GF := GF) r_ptr g (DFrac.own 1)).access_strict $$ r
        with ⟨Hdg, -⟩
      rw [slice_arrayIndexRef_zero32, hdg]
      ihave Hsd := slice_array (GF := GF) _ 32 (array.mk 32 (ofU8 d)) (by simp [hd]) $$ Hdg
      wp_apply (wpAppendPush _ _ _ _ (DFrac.own 1)) $$ [Hb Hbc Hsd] as %s2 ⟨Hb, Hbc, -⟩
      · iframe
      try wp_auto
      app_lit2
      req_post
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hend : (sint.Z iv).toNat = rs.length := by rw [← hlen, Hlen.1]; word
    rw [hend, List.take_length]
    iapply HΦ
    iframe

end

end PqGoose
end Perennial
