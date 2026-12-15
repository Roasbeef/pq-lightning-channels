import PqGoose.Wire.Lists
import PqGoose.Wire.Encode
import PqGoose.Wire.FundingCreated
/-!
  # The pqwire signature codecs of commitment_signed

  The value codecs that only `commitment_signed` uses, against
  `PqChain.Wire.Fields`: a pre-signature and the list of them, the list of
  length-prefixed SHRINCS signatures, and the P-521 HTLC signature list,
  whose entries are split by the receiver's shape. The encoders return the
  bytes of the Lean encoding, and the decoders return what the Lean decoders
  return. The helper lemmas here carry a `sigs_` prefix, or live in the
  `PqGoose.Wire.Sigs` namespace, so that they cannot clash with other files'
  lemmas in the audit.
-/

namespace PqGoose.Wire.Sigs

open PqChain.Wire BtcLean BtcLean.Serialize

/-- The pre-signature that the first 133 bytes of `cur` encode. -/
def preOf (cur : List UInt8) (h : 133 ≤ cur.length) : PreSig :=
  ⟨⟨cur.take 67, by simp; omega⟩, ⟨(cur.take 133).drop 67, by simp; omega⟩⟩

/-- `preOf` encodes as the first 133 bytes. -/
theorem preOf_encode (cur : List UInt8) (h : 133 ≤ cur.length) :
    Codec.encode (preOf cur h) = cur.take 133 := by
  show cur.take 67 ++ (cur.take 133).drop 67 = cur.take 133
  conv_rhs => rw [← List.take_append_drop 67 (cur.take 133)]
  rw [List.take_take, Nat.min_eq_left (by omega)]

/-- The Lean decoder of a pre-signature reads `preOf` off an input of at
least 133 bytes. -/
theorem decode_pre_long (cur : List UInt8) (h : 133 ≤ cur.length) :
    Codec.decode (α := PreSig) cur = some (preOf cur h, cur.drop 133) := by
  have := Codec.decode_encode (preOf cur h) (cur.drop 133)
  rwa [preOf_encode, List.take_append_drop] at this

/-- The Lean decoder of a pre-signature rejects an input under 133 bytes. -/
theorem decode_pre_short (cur : List UInt8) (h : cur.length < 133) :
    Codec.decode (α := PreSig) cur = none := by
  cases hd : Codec.decode (α := PreSig) cur with
  | none => rfl
  | some p =>
    obtain ⟨a, rest⟩ := p
    have := congrArg List.length (Codec.decode_canonical _ a rest hd)
    rw [List.length_append, PreSig.encode_length a] at this
    omega

/-- A non-empty input whose front is not a pre-signature is not a list of
them. -/
theorem decodeMany_pre_short (cur : List UInt8) (h0 : cur ≠ [])
    (h : Codec.decode (α := PreSig) cur = none) : decodeMany (α := PreSig) cur = none := by
  by_cases hl : cur.length < 133
  · exact _root_.PqGoose.Wire.decodeMany_fixed_short 133 PreSig.encode_length cur h0 hl
  · rw [decode_pre_long cur (by omega)] at h; cases h

/-- A decoded front pre-signature is `preOf`, and the rest is the input
after 133 bytes. -/
theorem decode_pre_some (cur : List UInt8) (p : PreSig) (r : List UInt8)
    (h : Codec.decode (α := PreSig) cur = some (p, r)) :
    ∃ hl : 133 ≤ cur.length, p = preOf cur hl ∧ r = cur.drop 133 := by
  by_cases hl : 133 ≤ cur.length
  · rw [decode_pre_long cur hl] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hl, h.1.symm, h.2.symm⟩
  · rw [decode_pre_short cur (by omega)] at h; cases h

/-- The `u16` of two bytes, high byte first, encodes as those bytes. -/
theorem u16_encode_bytes (a b : UInt8) :
    Codec.encode (U16.ofNat (a.toNat * 256 + b.toNat)) = [a, b] := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [Codec.encode, U16.ofNat, U16.equiv, encodeBitVecBE, encodeBitVecLE,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl) <;>
  · apply UInt8.toNat.inj
    simp [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat]
    try omega

/-- The Lean `u16` decoder reads two bytes, high byte first. -/
theorem u16_decode_two (a b : UInt8) (rest : List UInt8) :
    Codec.decode (α := U16) (a :: b :: rest) = some (U16.ofNat (a.toNat * 256 + b.toNat), rest) := by
  have := Codec.decode_encode (U16.ofNat (a.toNat * 256 + b.toNat)) rest
  rwa [u16_encode_bytes] at this

/-- The Lean `u16` decoder rejects fewer than two bytes. -/
theorem u16_decode_short (bs : List UInt8) (h : bs.length < 2) :
    Codec.decode (α := U16) bs = none := by
  cases hd : Codec.decode (α := U16) bs with
  | none => rfl
  | some p =>
    obtain ⟨u, rest⟩ := p
    have := congrArg List.length (Codec.decode_canonical _ u rest hd)
    rw [List.length_append, U16.encode_length u] at this
    omega

/-- `decodeMany` reads one entry off the front when the decoder consumes
some input. -/
theorem decodeMany_step {α : Type} [Codec α] (cur : List UInt8) (e : α) (r : List UInt8)
    (hd : Codec.decode (α := α) cur = some (e, r)) (hl : r.length < cur.length) :
    decodeMany cur = (decodeMany r).map (e :: ·) := by
  match cur, hd, hl with
  | [], _, hl => simp at hl
  | b :: bs', hd, hl =>
    rw [decodeMany, hd]
    simp only [hl, ↓reduceIte]

/-- `decodeMany` rejects a non-empty input whose front is not an entry. -/
theorem decodeMany_none {α : Type} [Codec α] (cur : List UInt8) (h0 : cur ≠ [])
    (hd : Codec.decode (α := α) cur = none) : decodeMany (α := α) cur = none := by
  match cur, h0, hd with
  | b :: bs', _, hd => rw [decodeMany, hd]

/-- The length a SHRINCS signature's two-byte prefix gives. -/
def preLen (a b : UInt8) : Nat := a.toNat * 256 + b.toNat

/-- A prefix length is under 2^16. -/
theorem preLen_lt (a b : UInt8) : preLen a b < 2 ^ 16 := by
  have := a.toNat_lt; have := b.toNat_lt; unfold preLen; omega

/-- `decodePrefixed` reads the length, and rejects it unless it is valid. -/
theorem prefixed_invalid (a b : UInt8) (rest : List UInt8) (hv : ¬ ShrincsSig.ValidLen (preLen a b)) :
    ShrincsSig.decodePrefixed (a :: b :: rest) = none := by
  have hu : (U16.ofNat (preLen a b)).val.toNat = preLen a b := by
    simp only [U16.ofNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (preLen_lt a b)
  unfold ShrincsSig.decodePrefixed
  rw [u16_decode_two, show a.toNat * 256 + b.toNat = preLen a b from rfl]
  simp only [hu, hv, dite_false]

/-- `decodePrefixed` rejects a valid length that runs past the input. -/
theorem prefixed_short (a b : UInt8) (rest : List UInt8) (hv : ShrincsSig.ValidLen (preLen a b))
    (hs : rest.length < preLen a b) :
    ShrincsSig.decodePrefixed (a :: b :: rest) = none := by
  have hu : (U16.ofNat (preLen a b)).val.toNat = preLen a b := by
    simp only [U16.ofNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (preLen_lt a b)
  unfold ShrincsSig.decodePrefixed
  rw [u16_decode_two, show a.toNat * 256 + b.toNat = preLen a b from rfl]
  simp only [hu, hv, dite_true]
  rw [dif_neg (by omega)]

/-- `decodePrefixed` of a valid length that fits takes that many bytes. -/
theorem prefixed_ok (a b : UInt8) (rest : List UInt8) (hv : ShrincsSig.ValidLen (preLen a b))
    (hle : preLen a b ≤ rest.length) :
    ShrincsSig.decodePrefixed (a :: b :: rest) =
      some (⟨rest.take (preLen a b), by rw [List.length_take_of_le hle]; exact hv⟩,
        rest.drop (preLen a b)) := by
  have hu : (U16.ofNat (preLen a b)).val.toNat = preLen a b := by
    simp only [U16.ofNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (preLen_lt a b)
  unfold ShrincsSig.decodePrefixed
  rw [u16_decode_two, show a.toNat * 256 + b.toNat = preLen a b from rfl]
  simp only [hu, hv, dite_true]
  rw [dif_pos hle]

/-- An entry of a signature list with its kind. -/
abbrev Entry := Σ k : EntryKind, k.Sig

/-- The entries of a tuple, with their kinds, in order. -/
def toList : (ks : List EntryKind) → SigTuple ks → List Entry
  | [], _ => []
  | k :: ks, t => ⟨k, t.1⟩ :: toList ks t.2

/-- The tuple decoder read entry by entry, as Go's loop reads it. -/
def decodeL : List EntryKind → List UInt8 → Option (List Entry × List UInt8)
  | [], bs => some ([], bs)
  | k :: ks, bs =>
    match Codec.decode (α := k.Sig) bs with
    | none => none
    | some (x, r) => (decodeL ks r).map (fun p => (⟨k, x⟩ :: p.1, p.2))

/-- `decodeL` is the tuple decoder, up to `toList`. -/
theorem decodeL_eq : (ks : List EntryKind) → (bs : List UInt8) →
    decodeL ks bs = (Codec.decode (α := SigTuple ks) bs).map (fun p => (toList ks p.1, p.2))
  | [], bs => rfl
  | k :: ks, bs => by
    show _ = (decodeProd (α := k.Sig) (β := SigTuple ks) bs).map _
    unfold decodeL decodeProd
    cases h : Codec.decode (α := k.Sig) bs with
    | none => rfl
    | some p =>
      obtain ⟨x, r⟩ := p
      simp only [decodeL_eq ks r]
      cases h2 : Codec.decode (α := SigTuple ks) r <;> simp [h2, toList] <;> rfl

/-- A tuple encodes as its entries' encodings one after another. -/
theorem encode_toList : (ks : List EntryKind) → (t : SigTuple ks) →
    Codec.encode t = (toList ks t).flatMap (fun e => @Codec.encode e.1.Sig (instCodecEntryKindSig e.1) e.2)
  | [], _ => rfl
  | k :: ks, t => by
    show Codec.encode t.1 ++ Codec.encode (α := SigTuple ks) t.2 = _
    rw [encode_toList ks t.2]
    simp [toList]

/-- The kinds after `i` are the `i`th kind and those after it. -/
theorem decodeL_drop (ks : List EntryKind) (i : Nat) (hi : i < ks.length) (bs : List UInt8) :
    decodeL (ks.drop i) bs = decodeL (ks[i] :: ks.drop (i + 1)) bs := by
  rw [List.drop_eq_getElem_cons hi]

/-- `decodeL` fails when the front entry does not decode. -/
theorem decodeL_cons_none (k : EntryKind) (ks : List EntryKind) (bs : List UInt8)
    (h : Codec.decode (α := k.Sig) bs = none) : decodeL (k :: ks) bs = none := by
  simp only [decodeL, h]

/-- `decodeL` reads the front entry, then the rest. -/
theorem decodeL_cons_some (k : EntryKind) (ks : List EntryKind) (bs : List UInt8) (x : k.Sig)
    (r : List UInt8) (h : Codec.decode (α := k.Sig) bs = some (x, r)) :
    decodeL (k :: ks) bs = (decodeL ks r).map (fun p => (⟨k, x⟩ :: p.1, p.2)) := by
  simp only [decodeL, h]

/-- The Lean decoder of `n` bytes takes the first `n`. -/
theorem bytes_decode_long (n : Nat) (cur : List UInt8) (h : n ≤ cur.length) :
    Codec.decode (α := Bytes n) cur = some (⟨cur.take n, by simp; omega⟩, cur.drop n) := by
  have := Codec.decode_encode (α := Bytes n) ⟨cur.take n, by simp; omega⟩ (cur.drop n)
  rwa [show Codec.encode (α := Bytes n) ⟨cur.take n, by simp; omega⟩ = cur.take n from rfl,
    List.take_append_drop] at this

/-- The Lean decoder of `n` bytes rejects a shorter input. -/
theorem bytes_decode_short (n : Nat) (cur : List UInt8) (h : cur.length < n) :
    Codec.decode (α := Bytes n) cur = none := by
  cases hd : Codec.decode (α := Bytes n) cur with
  | none => rfl
  | some p =>
    obtain ⟨a, rest⟩ := p
    have := congrArg List.length (Codec.decode_canonical _ a rest hd)
    rw [List.length_append, Bytes.encode_length a] at this
    omega

/-- When `decodeL` reads every kind and nothing is left, the whole-value
decoder returns the tuple. -/
theorem decodeExact_of_decodeL (ks : List EntryKind) (bs : List UInt8) (acc : List Entry)
    (h : decodeL ks bs = some (acc, [])) :
    ∃ t, decodeExact (α := SigTuple ks) bs = some t ∧ toList ks t = acc := by
  rw [decodeL_eq] at h
  cases hd : Codec.decode (α := SigTuple ks) bs with
  | none => rw [hd] at h; cases h
  | some p =>
    obtain ⟨t, r⟩ := p
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨t, by simp [decodeExact, hd], h1⟩

/-- When bytes are left after the last kind, the whole-value decoder
rejects the input. -/
theorem decodeExact_none_rest (ks : List EntryKind) (bs : List UInt8) (acc : List Entry)
    (cur : List UInt8) (hc : cur ≠ []) (h : decodeL ks bs = some (acc, cur)) :
    decodeExact (α := SigTuple ks) bs = none := by
  rw [decodeL_eq] at h
  cases hd : Codec.decode (α := SigTuple ks) bs with
  | none => rw [hd] at h; cases h
  | some p =>
    obtain ⟨t, r⟩ := p
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [decodeExact, hd]
    split
    · rename_i h3; simp at h3; exact absurd h3.2 hc
    · rfl

/-- When `decodeL` fails, so does the whole-value decoder. -/
theorem decodeExact_none (ks : List EntryKind) (bs : List UInt8)
    (h : decodeL ks bs = none) : decodeExact (α := SigTuple ks) bs = none := by
  rw [decodeL_eq] at h
  cases hd : Codec.decode (α := SigTuple ks) bs with
  | none => simp [decodeExact, hd]
  | some p => rw [hd] at h; cases h

end PqGoose.Wire.Sigs

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqwire.Assumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- A Go `PreSig` holds a Lean one: each array holds the bytes of the Lean
part. -/
def PreSigRep (v : pqwire.PreSig) (p : _root_.PqChain.Wire.PreSig) : Prop :=
  v.Nonce'.arr = ofU8 p.nonce.1 ∧ v.Scalar'.arr = ofU8 p.scalar.1

/-- `PreSig.encode` returns the 133 bytes of the Lean codec. -/
theorem wpPreSigEncode (v : pqwire.PreSig) (p : _root_.PqChain.Wire.PreSig)
    (h : PreSigRep v p) :
    {{ (True : IProp GF) }}
      (App (Val #(methods pqwire.PreSig.ty go!"encode" #v)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Serialize.Codec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start
  wp_auto
  obtain ⟨h1, h2⟩ := h
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 133) (by decide)) as %sl ⟨Hsl, Hcap, -⟩
  try wp_auto
  imod (typedPointsto_dfractional p_ptr _).dfractional_persist (DFrac.own 1) $$ p with #Hp
  icases (pqwire.PreSig.PreSig_access_load_Nonce (GF := GF) p_ptr v
    DFrac.discard).access_strict $$ Hp with ⟨#Hf1, -⟩
  ihave #Hs1 := slice_array_dq (GF := GF) _ 67 v.Nonce' DFrac.discard
    (by rw [h1]; simp [p.nonce.2]) $$ Hf1
  rw [slice_arrayIndexRef_zeroW]
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl _ _ _ DFrac.discard)
    $$ [Hsl Hcap] as %sl1 ⟨Hsl1, Hcap1, -⟩
  · iframe; iexact Hs1
  try wp_auto
  icases (pqwire.PreSig.PreSig_access_load_Scalar (GF := GF) p_ptr v
    DFrac.discard).access_strict $$ Hp with ⟨#Hf2, -⟩
  ihave #Hs2 := slice_array_dq (GF := GF) _ 66 v.Scalar' DFrac.discard
    (by rw [h2]; simp [p.scalar.2]) $$ Hf2
  rw [slice_arrayIndexRef_zeroW]
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl1 _ _ _ DFrac.discard)
    $$ [Hsl1 Hcap1] as %sl2 ⟨Hsl2, Hcap2, -⟩
  · iframe; iexact Hs2
  try wp_auto
  iapply HΦ
  rw [h1, h2]
  simp only [sint.nat, List.replicate_zero, List.nil_append]
  rw [show BtcLean.Serialize.Codec.encode p = p.nonce.1 ++ p.scalar.1 from rfl, ofU8_append]
  iframe

/-- What `decodePreSig` returns against the Lean decoder: on success the nil
error, a Go value holding the pre-signature, and the rest of the input; and
otherwise a non-nil error. -/
noncomputable def PreSigOut (bs : List UInt8) (pv : pqwire.PreSig) (rest : GoSlice)
    (err : GoInterface) : IProp GF :=
  match BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.PreSig) bs with
  | some (p, r) => iprop(⌜err = interface.nil ∧ PreSigRep pv p⌝ ∗ rest ↦*□ ofU8 r)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `decodePreSig` reads one pre-signature off the front of its input as the
Lean decoder does. -/
theorem wpDecodePreSig (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodePreSig [])) (Val #s))
    {{ (pv : pqwire.PreSig) (rest : GoSlice) (err : GoInterface),
        RET (PairV (PairV #pv #rest) #err); PreSigOut bs pv rest err }} := by
  wp_start as ⟨#Henv, #Hs⟩
  ihave %Hl := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  have hcl : (bs.length : Int) = sint.Z s.len := by
    have := Hl.1
    rw [length_ofU8, show sint.nat s.len = (sint.Z s.len).toNat from rfl] at this
    omega
  wp_auto
  wp_if_destruct
  · wp_apply (wpBadLen Errorf) $$ [] as %e %He
    · iexact Henv
    try wp_auto
    iapply HΦ
    have hshort : bs.length < 133 := by
      have : sint.Z s.len < 133 := by rw [show (133 : Int) = sint.Z (W64 133) from rfl]; exact Hif
      omega
    simp only [PreSigOut, _root_.PqGoose.Wire.Sigs.decode_pre_short bs hshort]
    ipureintro; exact He
  · have hlong : 133 ≤ bs.length := by
      have : ¬ sint.Z s.len < 133 := by
        rw [show (133 : Int) = sint.Z (W64 133) from rfl]; exact Hif
      omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
      rw [show sint.Z (W64 67) = 67 from rfl]; omega⟩)]
    icases (pqwire.PreSig.PreSig_access_store_Nonce (GF := GF) p_ptr _
      (array.mk 67 (subslice 0 67 (ofU8 bs)))).access_strict $$ p with ⟨Hfld, Hclose⟩
    wp_apply (wpCopyArray (GF := GF) _ 67 (by norm_num) _ _ (subslice 0 67 (ofU8 bs))
      (by simp [subslice]; omega)) $$ [Hfld] as %k1 Hfld
    · iframe
      iapply (window_nat s (ofU8 bs) 0 67 (by norm_num) (by norm_num) (by simp; omega))
      iexact Hs
    ihave p := Hclose $$ Hfld
    try wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
      rw [show sint.Z (W64 133) = 133 from rfl]; omega⟩)]
    icases (pqwire.PreSig.PreSig_access_store_Scalar (GF := GF) p_ptr _
      (array.mk 66 (subslice 67 133 (ofU8 bs)))).access_strict $$ p with ⟨Hfld, Hclose⟩
    wp_apply (wpCopyArray (GF := GF) _ 66 (by norm_num) _ _ (subslice 67 133 (ofU8 bs))
      (by simp [subslice]; omega)) $$ [Hfld] as %k2 Hfld
    · iframe
      iapply (window_nat s (ofU8 bs) 67 133 (by norm_num) (by norm_num) (by simp; omega))
      iexact Hs
    ihave p := Hclose $$ Hfld
    try wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      rw [show sint.Z (W64 133) = 133 from rfl]; omega, Hwf.2⟩)]
    try wp_auto
    iapply HΦ
    ihave #Hr := suffix_nat s (ofU8 bs) 133 (by norm_num) (by simp; omega) $$ Hs
    simp only [PreSigOut, _root_.PqGoose.Wire.Sigs.decode_pre_long bs hlong]
    rw [← ofU8_drop]
    isplitr
    · ipureintro
      refine ⟨trivial, ?_, ?_⟩
      · show subslice 0 67 (ofU8 bs) = ofU8 (bs.take 67)
        simp [subslice, ofU8_take]
      · show subslice 67 133 (ofU8 bs) = ofU8 ((bs.take 133).drop 67)
        simp [subslice, ofU8_take, ofU8_drop]
    iexact Hr

/-- `encode` through a pointer returns the bytes of the Lean codec. -/
theorem wpPreSigEncodePtr (m : Loc) (v : pqwire.PreSig) (p : _root_.PqChain.Wire.PreSig)
    (h : PreSigRep v p) :
    {{ (m ↦□ v : IProp GF) }}
      (App (Val #(methods pqwire.PreSig.ty.PointerType go!"encode" #m)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Serialize.Codec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as #Hm
  wp_auto
  wp_apply (wpPreSigEncode v p h) as %out ⟨Hout, Hcap⟩
  iapply HΦ
  iframe

/-- `encode` through an owned pointer, as the list encoders call it on their
loop variable, returns the bytes of the Lean codec and gives the pointer
back. -/
theorem wpPreSigEncodeOwn (m : Loc) (v : pqwire.PreSig) (p : _root_.PqChain.Wire.PreSig)
    (h : PreSigRep v p) :
    {{ (m ↦ v : IProp GF) }}
      (App (Val #(methods pqwire.PreSig.ty.PointerType go!"encode" #m)) (Val #()))
    {{ (out : GoSlice), RET #out;
        m ↦ v ∗ out ↦* ofU8 (BtcLean.Serialize.Codec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as Hm
  wp_auto
  wp_apply (wpPreSigEncode v p h) as %out ⟨Hout, Hcap⟩
  iapply HΦ
  iframe

/-- `encodePreSigs` returns the bytes of the Lean list's encoding and the nil
error. -/
theorem wpEncodePreSigs (ps : GoSlice) (gs : List pqwire.PreSig)
    (l : _root_.PqChain.Wire.BList _root_.PqChain.Wire.PreSig)
    (h : List.Forall₂ PreSigRep gs l.1) :
    {{ (ps ↦*□ gs : IProp GF) }}
      (App (Val #(functions pqwire.encodePreSigs [])) (Val #ps))
    {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
        ⌜err = interface.nil⌝ ∗
        b ↦* ofU8 (_root_.PqChain.Wire.encodeMany l.1) ∗ ownSliceCap w8 b (DFrac.own 1) }} := by
  wp_start as #Hns
  ihave %Hl := ownSlice_len $$ Hns
  wp_auto
  have hgl : gs.length = l.1.length := h.length_eq
  have hlt : gs.length < 65536 := by have := l.2; omega
  have hnl : sint.Z ps.len = gs.length := by
    rw [Hl.1, show sint.nat ps.len = (sint.Z ps.len).toNat from rfl]; omega
  rw [decide_eq_false (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
  wp_auto
  have hmul : sint.Z (ps.len * W64 133) = gs.length * 133 := by
    have : sint.Z ps.len < 65536 := by omega
    have h0 : 0 ≤ sint.Z ps.len := Hl.2
    rw [← hnl]; word
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (ps.len * W64 133) ⟨by decide, by rw [hmul, show sint.Z (W64 0) = 0 from rfl]; omega⟩)
    as %sl0 ⟨Hsl, Hcap, -⟩
  try wp_auto
  ihave IH : iprop(∃ (iv : w64) (bcur : GoSlice) (pv : pqwire.PreSig),
      "i" ∷ i_ptr ↦ iv ∗ "b" ∷ b_ptr ↦ bcur ∗ "p" ∷ p_ptr ↦ pv ∗
      "Hsl" ∷ bcur ↦* ofU8 (_root_.PqChain.Wire.encodeMany (l.1.take (sint.Z iv).toNat)) ∗
      "Hcap" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ gs.length⌝) $$ [i b p Hsl Hcap]
  · iexists W64 0, sl0, _
    iframe
    ipureintro
    exact ⟨le_refl 0, by simp⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z ps.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    rw [ite_eq_left ⟨Hi.1, live⟩]
    have hj : (sint.Z iv).toNat < gs.length := by omega
    have hj' : (sint.Z iv).toNat < l.1.length := by omega
    have hrep : PreSigRep gs[(sint.Z iv).toNat] l.1[(sint.Z iv).toNat] := by
      have := h.get hj hj'
      simpa using this
    wp_apply wp_load_slice_index ps (sint.Z iv) gs DFrac.discard gs[(sint.Z iv).toNat] Hi.1
      $$ [] as -
    · isplitr; iexact Hns; ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    wp_apply (wpPreSigEncodeOwn p_ptr _ _ hrep) $$ [p] as %out ⟨p, Hout, Hocap⟩
    · iexact p
    try wp_auto
    wp_apply (wp_slice_append (V := w8) (t := go.byte) bcur _ _ _ (DFrac.own 1))
      $$ [Hsl Hcap Hout] as %b2 ⟨Hsl, Hcap, -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    rw [hnext, List.take_add_one, List.getElem?_eq_getElem hj']
    simp only [Option.toList_some, _root_.PqChain.Wire.encodeMany, List.flatMap_append,
      List.flatMap_singleton, ofU8_append, List.append_assoc]
    isplitl [Hsl]
    · iexact Hsl
    ipureintro
    constructor <;> word
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    have hall : (sint.Z iv).toNat = l.1.length := by omega
    rw [hall, List.take_length]
    iframe
    ipureintro; trivial

/-- What `decodePreSigs` returns against `BList.decode`. -/
noncomputable def PreSigsOut (bs : List UInt8) (psl : GoSlice) (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.WholeCodec.decode
      (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.PreSig) bs with
  | some l => iprop(⌜err = interface.nil⌝ ∗ ∃ gs, psl ↦*□ gs ∗ ⌜List.Forall₂ PreSigRep gs l.1⌝)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `decodePreSigs` returns what the Lean decoder returns. -/
theorem wpDecodePreSigs (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodePreSigs [])) (Val #s))
    {{ (psl : GoSlice) (err : GoInterface), RET (PairV #psl #err); PreSigsOut bs psl err }} := by
  wp_start as ⟨#Henv, #Hs⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := pqwire.PreSig) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := pqwire.PreSig) (GF := GF)
  ihave IH : iprop(∃ (vcur psl : GoSlice) (cur : List UInt8) (gs : List pqwire.PreSig)
      (acc : List _root_.PqChain.Wire.PreSig),
      "v" ∷ v_ptr ↦ vcur ∗ "#Hv" ∷ vcur ↦*□ ofU8 cur ∗
      "ps" ∷ ps_ptr ↦ psl ∗ "Hns" ∷ psl ↦* gs ∗
      "Hcap" ∷ ownSliceCap pqwire.PreSig psl (DFrac.own 1) ∗
      "%Hinv" ∷ ⌜List.Forall₂ PreSigRep gs acc ∧
        _root_.PqChain.Wire.decodeMany bs =
          (_root_.PqChain.Wire.decodeMany cur).map (acc ++ ·)⌝) $$ [v ps Hnil Hcap]
  · iexists s, slice.nil, bs, [], []
    rw [show zero_val GoSlice = slice.nil from rfl]
    iframe
    isplitr
    · iexact Hs
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    ipureintro
    refine ⟨List.Forall₂.nil, ?_⟩
    cases _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.PreSig) bs <;> rfl
  wp_for IH
  ihave %Hlv := ownSlice_len $$ Hv
  have hcl : (cur.length : Int) = sint.Z vcur.len := by
    have := Hlv.1
    rw [length_ofU8, show sint.nat vcur.len = (sint.Z vcur.len).toNat from rfl] at this
    omega
  by_cases hc : sint.Z (W64 0) < sint.Z vcur.len
  · simp only [decide_eq_true hc, ↓reduceIte]
    have hne : cur ≠ [] := by
      intro h0; subst h0
      simp only [List.length_nil, Nat.cast_zero] at hcl
      rw [show sint.Z (W64 0) = 0 from rfl] at hc
      omega
    wp_auto
    wp_apply (wpDecodePreSig Errorf vcur cur) $$ [] as %pv %rest %e Hd
    · isplitr; iexact Henv; iexact Hv
    cases hd : BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.PreSig) cur with
    | none =>
      simp only [PreSigOut, hd]
      icases Hd with %He
      cases e with
      | nil => exact absurd rfl He
      | ok ie => ?_
      try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      have hdm : _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.PreSig) bs = none := by
        rw [Hinv.2, _root_.PqGoose.Wire.Sigs.decodeMany_pre_short cur hne hd]
        rfl
      simp only [PreSigsOut]
      rw [show _root_.PqChain.Wire.WholeCodec.decode
          (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.PreSig) bs =
          _root_.PqChain.Wire.BList.decode bs from rfl]
      simp only [_root_.PqChain.Wire.BList.decode, hdm]
      ipureintro; exact He
    | some pr =>
      obtain ⟨pl, r⟩ := pr
      simp only [PreSigOut, hd]
      icases Hd with ⟨%He, #Hr⟩
      obtain ⟨He, Hrep⟩ := He
      subst He
      obtain ⟨hlong, hpl, hr⟩ := _root_.PqGoose.Wire.Sigs.decode_pre_some cur pl r hd
      try wp_auto
      wp_apply wp_slice_literal (V := pqwire.PreSig)
      isplitr
      · ipureintro; rfl
      iintro %lit ⟨Hlit, -⟩
      try wp_auto
      wp_apply (wp_slice_append (V := pqwire.PreSig) (t := pqwire.PreSig.ty) psl gs _ _
        (DFrac.own 1)) $$ [Hns Hcap Hlit] as %psl' ⟨Hns, Hcap, -⟩
      · iframe
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, r, _, acc ++ [pl]
      iframe
      isplitr
      · iexact Hr
      ipureintro
      constructor
      · exact List.rel_append Hinv.1 (List.Forall₂.cons Hrep List.Forall₂.nil)
      · rw [Hinv.2, _root_.PqGoose.Wire.decodeMany_fixed_step 133 (by norm_num) cur
          pl (by rw [hpl]; exact _root_.PqGoose.Wire.Sigs.preOf_encode cur hlong) hlong,
          Option.map_map, hr]
        congr 1
        funext x
        simp
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hnil : cur = [] := by
      rw [show sint.Z (W64 0) = 0 from rfl] at hc
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hdm : _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.PreSig) bs =
        some acc := by
      rw [Hinv.2, _root_.PqGoose.Wire.decodeMany_nil]; simp
    ihave %Hln := ownSlice_len $$ Hns
    have hgl : gs.length = acc.length := Hinv.1.length_eq
    have hnl : sint.Z psl.len = gs.length := by
      rw [Hln.1, show sint.nat psl.len = (sint.Z psl.len).toNat from rfl]; omega
    imod ownSlice_persist $$ Hns with #Hns
    iunfold WireEnv at Henv
    icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, -, -, -, -, -, -, -, #HeT,
      -, -, -⟩
    wp_auto
    simp only [PreSigsOut]
    rw [show _root_.PqChain.Wire.WholeCodec.decode
        (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.PreSig) bs =
        _root_.PqChain.Wire.BList.decode bs from rfl]
    simp only [_root_.PqChain.Wire.BList.decode, hdm]
    by_cases hbig : acc.length < 2 ^ 16
    · rw [decide_eq_false (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
      wp_auto
      iapply HΦ
      simp only [hbig, ↓reduceDIte]
      isplitr
      · ipureintro; trivial
      iexists gs
      isplitr
      · iexact Hns
      ipureintro; exact Hinv.1
    · rw [decide_eq_true (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
      wp_auto
      iapply HΦ
      simp only [hbig, ↓reduceDIte]
      ipureintro; exact Hne.2.2

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- The two bytes of a `u16` under 2^16, as Go's `AppendUint16` writes
them. -/
theorem sigs_u16_enc (n : Int) (h0 : 0 ≤ n) (h : n < 2 ^ 16) :
    ofU8 (BtcLean.Serialize.Codec.encode (_root_.PqChain.Wire.U16.ofNat n.toNat)) =
      [W8 (uint.Z (W16 n >>> W64 8)), W8 (uint.Z (W16 n))] := by
  simp only [BtcLean.Serialize.Codec.encode, _root_.PqChain.Wire.U16.ofNat,
    _root_.PqChain.Wire.U16.equiv, _root_.PqChain.Wire.encodeBitVecBE,
    BtcLean.Serialize.encodeBitVecLE, ofU8, List.map, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W16, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- A list of Go SHRINCS signatures holds a list of Lean ones: entry for
entry, the slice gives read access to the Lean signature's bytes. -/
noncomputable def ShRep : List pqwire.ShrincsSig → List _root_.PqChain.Wire.ShrincsSig → IProp GF
  | [], [] => iprop(True)
  | g :: gs, s :: ss => iprop(g.b' ↦*□ ofU8 s.1 ∗ ShRep gs ss)
  | _, _ => iprop(False)

instance ShRep_persistent (gs : List pqwire.ShrincsSig)
    (ss : List _root_.PqChain.Wire.ShrincsSig) : Persistent (ShRep (GF := GF) gs ss) := by
  induction gs generalizing ss with
  | nil => cases ss <;> unfold ShRep <;> infer_instance
  | cons g gs ih => cases ss <;> unfold ShRep <;> infer_instance

/-- The lists `ShRep` relates have the same length. -/
theorem ShRep_length (gs : List pqwire.ShrincsSig) (ss : List _root_.PqChain.Wire.ShrincsSig) :
    ShRep (GF := GF) gs ss ⊢ ⌜gs.length = ss.length⌝ := by
  induction gs generalizing ss with
  | nil =>
    cases ss with
    | nil => unfold ShRep; iintro -; ipureintro; rfl
    | cons s ss => unfold ShRep; iintro %H; exact H.elim
  | cons g gs ih =>
    cases ss with
    | nil => unfold ShRep; iintro %H; exact H.elim
    | cons s ss =>
      unfold ShRep
      iintro ⟨-, H⟩
      ihave %h := ih ss $$ H
      ipureintro; simp [h]

/-- The `i`th entries of lists `ShRep` relates are related. -/
theorem ShRep_get (gs : List pqwire.ShrincsSig) (ss : List _root_.PqChain.Wire.ShrincsSig)
    (i : Nat) (hg : i < gs.length) (hs : i < ss.length) :
    ShRep (GF := GF) gs ss ⊢ gs[i].b' ↦*□ ofU8 ss[i].1 := by
  induction gs generalizing ss i with
  | nil => simp at hg
  | cons g gs ih =>
    cases ss with
    | nil => simp at hs
    | cons s ss =>
      unfold ShRep
      iintro ⟨#H0, #H⟩
      cases i with
      | zero => simp only [List.getElem_cons_zero]; iexact H0
      | succ i =>
        simp only [List.getElem_cons_succ]
        iapply (ih ss i (Nat.lt_of_succ_lt_succ hg) (Nat.lt_of_succ_lt_succ hs))
        iexact H

/-- Appending one related pair keeps `ShRep`. -/
theorem ShRep_snoc (gs : List pqwire.ShrincsSig) (ss : List _root_.PqChain.Wire.ShrincsSig)
    (g : pqwire.ShrincsSig) (s : _root_.PqChain.Wire.ShrincsSig) :
    ShRep (GF := GF) gs ss ∗ g.b' ↦*□ ofU8 s.1 ⊢ ShRep (gs ++ [g]) (ss ++ [s]) := by
  induction gs generalizing ss with
  | nil =>
    cases ss with
    | nil =>
      simp only [List.nil_append]
      unfold ShRep; unfold ShRep
      iintro ⟨-, #H⟩
      isplitr
      · iexact H
      ipureintro; trivial
    | cons s0 ss => unfold ShRep; iintro ⟨%H, -⟩; exact H.elim
  | cons g0 gs ih =>
    cases ss with
    | nil => unfold ShRep; iintro ⟨%H, -⟩; exact H.elim
    | cons s0 ss =>
      simp only [List.cons_append]
      unfold ShRep
      iintro ⟨⟨#H0, #H⟩, #Hg⟩
      isplitr
      · iexact H0
      iapply (ih ss)
      isplitr
      · iexact H
      iexact Hg

/-- `encodeShrincsSigs` returns the bytes of the Lean list's encoding and the
nil error. -/
theorem wpEncodeShrincsSigs (ssl : GoSlice) (gs : List pqwire.ShrincsSig)
    (l : _root_.PqChain.Wire.BList _root_.PqChain.Wire.ShrincsSig) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ ssl ↦*□ gs ∗ ShRep gs l.1 : IProp GF) }}
      (App (Val #(functions pqwire.encodeShrincsSigs [])) (Val #ssl))
    {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
        ⌜err = interface.nil⌝ ∗
        b ↦* ofU8 (_root_.PqChain.Wire.encodeMany l.1) ∗ ownSliceCap w8 b (DFrac.own 1) }} := by
  wp_start as ⟨#Hns, #Hrep⟩
  ihave %Hl := ownSlice_len $$ Hns
  ihave %hgl := ShRep_length gs l.1 $$ Hrep
  wp_auto
  have hlt : gs.length < 65536 := by have := l.2; omega
  have hnl : sint.Z ssl.len = gs.length := by
    rw [Hl.1, show sint.nat ssl.len = (sint.Z ssl.len).toNat from rfl]; omega
  rw [decide_eq_false (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
  wp_auto
  ihave Hsl := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  ihave IH : iprop(∃ (iv : w64) (bcur : GoSlice) (sv : pqwire.ShrincsSig),
      "i" ∷ i_ptr ↦ iv ∗ "b" ∷ b_ptr ↦ bcur ∗ "s" ∷ s_ptr ↦ sv ∗
      "Hsl" ∷ bcur ↦* ofU8 (_root_.PqChain.Wire.encodeMany (l.1.take (sint.Z iv).toNat)) ∗
      "Hcap" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ gs.length⌝) $$ [i b s Hsl Hcap]
  · iexists W64 0, slice.nil, _
    rw [show zero_val GoSlice = slice.nil from rfl]
    iframe
    have e0 : ofU8 (_root_.PqChain.Wire.encodeMany (l.1.take (sint.Z (W64 0)).toNat)) = [] := by
      simp [_root_.PqChain.Wire.encodeMany, ofU8]
    rw [e0]
    isplitl [Hsl]
    · iexact Hsl
    isplitl [Hcap]
    · iexact Hcap
    ipureintro
    exact ⟨le_refl 0, by simp⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z ssl.len
  · simp only [decide_eq_true live, _root_.decide_true, ↓reduceIte]
    wp_auto
    rw [ite_eq_left ⟨Hi.1, live⟩]
    have hj : (sint.Z iv).toNat < gs.length := by omega
    have hj' : (sint.Z iv).toNat < l.1.length := by omega
    ihave #Hb := ShRep_get gs l.1 (sint.Z iv).toNat hj hj' $$ Hrep
    wp_apply wp_load_slice_index ssl (sint.Z iv) gs DFrac.discard gs[(sint.Z iv).toNat] Hi.1
      $$ [] as -
    · isplitr; iexact Hns; ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    ihave %Hbl := ownSlice_len $$ Hb
    have hsl : (l.1[(sint.Z iv).toNat]).1.length = (sint.Z gs[(sint.Z iv).toNat].b'.len).toNat := by
      have := Hbl.1
      rw [length_ofU8, show sint.nat gs[(sint.Z iv).toNat].b'.len =
        (sint.Z gs[(sint.Z iv).toNat].b'.len).toNat from rfl] at this
      exact this
    have hvl := (l.1[(sint.Z iv).toNat]).2
    have hv16 := _root_.PqChain.Wire.ShrincsSig.ValidLen.lt hvl
    wp_apply (wpBigEndianAppendUint16 bcur _ _) $$ [Hsl Hcap] as %b1 ⟨Hsl, Hcap⟩
    · iframe
    try wp_auto
    wp_apply (wp_slice_append (V := w8) (t := go.byte) b1 _ _ _ DFrac.discard)
      $$ [Hsl Hcap] as %b2 ⟨Hsl, Hcap, -⟩
    · iframe; iexact Hb
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    rw [hnext, List.take_add_one, List.getElem?_eq_getElem hj']
    simp only [Option.toList_some, _root_.PqChain.Wire.encodeMany, List.flatMap_append,
      List.flatMap_singleton, ofU8_append, List.append_assoc]
    rw [show BtcLean.Serialize.Codec.encode l.1[(sint.Z iv).toNat] =
      BtcLean.Serialize.Codec.encode (_root_.PqChain.Wire.U16.ofNat (l.1[(sint.Z iv).toNat]).1.length) ++
        (l.1[(sint.Z iv).toNat]).1 from rfl, ofU8_append, hsl,
      sigs_u16_enc _ Hbl.2 (by omega)]
    isplitl [Hsl]
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      iexact Hsl
    ipureintro
    constructor <;> word
  · simp only [decide_eq_false live, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    have hall : (sint.Z iv).toNat = l.1.length := by omega
    rw [hall, List.take_length]
    iframe
    ipureintro; trivial

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- Two bytes joined high byte first, as `bigEndian.Uint16` joins them. -/
theorem sigs_or16 (w0 w1 : w8) :
    uint.Z (W16 (uint.Z w1) ||| W16 (uint.Z w0) <<< W64 8) = uint.Z w0 * 256 + uint.Z w1 := by
  have h0 := w0.isLt
  have h1 := w1.isLt
  have e0 : (W16 (uint.Z w0)).toNat = w0.toNat := by simp [W16, uint.Z]; omega
  have e1 : (W16 (uint.Z w1)).toNat = w1.toNat := by simp [W16, uint.Z]; omega
  have key : ∀ x y : BitVec 16, x.toNat < 256 → y.toNat < 256 →
      (y ||| x <<< (8#64)).toNat = x.toNat * 256 + y.toNat := by
    intro x y hx hy
    rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
    have : (8#64).toNat = 8 := rfl
    rw [this, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  have := key (W16 (uint.Z w0)) (W16 (uint.Z w1)) (by omega) (by omega)
  simp only [uint.Z] at *
  rw [show W64 8 = 8#64 from rfl, this, e0, e1]
  push_cast; ring

open encoding.binary in
/-- `bigEndian.Uint16`, the value method, which Perennial does not prove:
it reads the first two bytes, high byte first. -/
theorem wp_sigs_bigEndian_Uint16 (be : encoding.binary.bigEndian) (b : GoSlice) (w0 w1 : w8)
    (rem : List w8) (dq : DFrac) :
    {{ (b ↦*{dq} ([w0, w1] ++ rem) : IProp GF) }}
      (App (Val (be @!! encoding.binary.bigEndian.ty @!! go!"Uint16")) (Val #b))
    {{ (r : w16), RET #r; ⌜uint.Z r = uint.Z w0 * 256 + uint.Z w1⌝ ∗ b ↦*{dq} ([w0, w1] ++ rem) }} := by
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w0 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  iapply HΦ
  iframe
  ipureintro
  exact sigs_or16 w0 w1

/-- `(*bigEndian).Uint16` on the global `BigEndian`: load the global and call
the value method. -/
theorem wp_sigs_BigEndian_Uint16 (b : GoSlice) (w0 w1 : w8) (rem : List w8) (dq : DFrac) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ b ↦*{dq} ([w0, w1] ++ rem) : IProp GF) }}
      (App (Val ((globalAddr encoding.binary.BigEndian) @!!
        go.GoType.PointerType encoding.binary.bigEndian.ty @!! go!"Uint16")) (Val #b))
    {{ (r : w16), RET #r; ⌜uint.Z r = uint.Z w0 * 256 + uint.Z w1⌝ ∗ b ↦*{dq} ([w0, w1] ++ rem) }} := by
  wp_start as Hb
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hinit := encoding.binary.isInit_access $$ Hpkg
  icases Hinit with ⟨-, #Hg, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hg
  wp_auto
  wp_apply (wp_sigs_bigEndian_Uint16 _ b w0 w1 rem dq) $$ [Hb] as %r Hr
  · iexact Hb
  iapply HΦ $$ Hr

/-- What `decodeShrincsSigs` returns against `BList.decode`. -/
noncomputable def ShsOut (bs : List UInt8) (ssl : GoSlice) (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.WholeCodec.decode
      (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.ShrincsSig) bs with
  | some l => iprop(⌜err = interface.nil⌝ ∗ ∃ gs, ssl ↦*□ gs ∗ ShRep gs l.1)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `decodeShrincsSigs` returns what the Lean decoder returns. -/
theorem wpDecodeShrincsSigs (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodeShrincsSigs [])) (Val #s))
    {{ (ssl : GoSlice) (err : GoInterface), RET (PairV #ssl #err); ShsOut bs ssl err }} := by
  wp_start as ⟨#Henv, #Hs⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := pqwire.ShrincsSig) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := pqwire.ShrincsSig) (GF := GF)
  ihave IH : iprop(∃ (vcur ssl : GoSlice) (cur : List UInt8) (gs : List pqwire.ShrincsSig)
      (acc : List _root_.PqChain.Wire.ShrincsSig),
      "v" ∷ v_ptr ↦ vcur ∗ "#Hv" ∷ vcur ↦*□ ofU8 cur ∗
      "ss" ∷ ss_ptr ↦ ssl ∗ "Hns" ∷ ssl ↦* gs ∗
      "Hcap" ∷ ownSliceCap pqwire.ShrincsSig ssl (DFrac.own 1) ∗
      "#Hrep" ∷ ShRep gs acc ∗
      "%Hinv" ∷ ⌜_root_.PqChain.Wire.decodeMany bs =
          (_root_.PqChain.Wire.decodeMany cur).map (acc ++ ·)⌝) $$ [v ss Hnil Hcap]
  · iexists s, slice.nil, bs, [], []
    rw [show zero_val GoSlice = slice.nil from rfl]
    iframe
    isplitr
    · iexact Hs
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    isplitr
    · unfold ShRep; ipureintro; trivial
    ipureintro
    cases _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.ShrincsSig) bs <;> rfl
  wp_for IH
  ihave %Hlv := ownSlice_len $$ Hv
  ihave %Hwv := ownSlice_wf $$ Hv
  have hcl : (cur.length : Int) = sint.Z vcur.len := by
    have := Hlv.1
    rw [length_ofU8, show sint.nat vcur.len = (sint.Z vcur.len).toNat from rfl] at this
    omega
  by_cases hc : sint.Z (W64 0) < sint.Z vcur.len
  · simp only [decide_eq_true hc, _root_.decide_true, ↓reduceIte]
    have hne : cur ≠ [] := by
      intro h0; subst h0
      simp only [List.length_nil, Nat.cast_zero] at hcl
      rw [show sint.Z (W64 0) = 0 from rfl] at hc
      omega
    wp_auto
    wp_if_destruct
    · wp_apply (wpBadLen Errorf) $$ [] as %e %He
      · iexact Henv
      try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      have hshort : cur.length < 2 := by
        have : sint.Z vcur.len < 2 := by rw [show (2 : Int) = sint.Z (W64 2) from rfl]; exact Hif
        omega
      have hdm : _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.ShrincsSig) bs = none := by
        rw [Hinv, _root_.PqGoose.Wire.Sigs.decodeMany_none cur hne (by
          show _root_.PqChain.Wire.ShrincsSig.decodePrefixed cur = none
          unfold _root_.PqChain.Wire.ShrincsSig.decodePrefixed
          rw [_root_.PqGoose.Wire.Sigs.u16_decode_short cur hshort])]
        rfl
      simp only [ShsOut]
      rw [show _root_.PqChain.Wire.WholeCodec.decode
          (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.ShrincsSig) bs =
          _root_.PqChain.Wire.BList.decode bs from rfl]
      simp only [_root_.PqChain.Wire.BList.decode, hdm]
      ipureintro; exact He
    have hlong : 2 ≤ cur.length := by
      have : ¬ sint.Z vcur.len < 2 := by rw [show (2 : Int) = sint.Z (W64 2) from rfl]; exact Hif
      omega
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, cur = a :: b :: rest := by
      match cur, hlong with
      | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
    ihave #HenvK : (WireEnv (GF := GF)) $$ []
    · iexact Henv
    iunfold WireEnv at Henv
    icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, -, -, -, -, -, #HeB, -, #HeT,
      #Hfmt, -, #Hbin⟩
    wp_apply (wp_sigs_BigEndian_Uint16 vcur a.toBitVec b.toBitVec (ofU8 rest) DFrac.discard)
      $$ [] as %r ⟨%Hr, -⟩
    · rw [show ofU8 (a :: b :: rest) = [a.toBitVec, b.toBitVec] ++ ofU8 rest from rfl]
      iexact Hv
    have hpl := _root_.PqGoose.Wire.Sigs.preLen_lt a b
    have hrn : uint.Z r = (_root_.PqGoose.Wire.Sigs.preLen a b : Int) := by
      rw [Hr]; simp [uint.Z, _root_.PqGoose.Wire.Sigs.preLen]
    have hn : sint.Z (W64 (uint.Z r)) = (_root_.PqGoose.Wire.Sigs.preLen a b : Int) := by
      rw [hrn]; word
    have hrl : (rest.length : Int) = sint.Z vcur.len - 2 := by
      simp only [List.length_cons, Nat.cast_add] at hcl; omega
    try wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      rw [show sint.Z (W64 2) = 2 from rfl]; omega, Hwv.2⟩)]
    have hsuf := suffix_nat (GF := GF) vcur (ofU8 (a :: b :: rest)) 2 (by norm_num) (by simp)
    rw [show (ofU8 (a :: b :: rest)).drop 2 = ofU8 rest from rfl] at hsuf
    ihave #Hv2 := hsuf $$ Hv
    try wp_auto
    wp_apply (wpValidShrincsLen (W64 (uint.Z r)) (by rw [hn]; omega))
    rw [hn, show ((_root_.PqGoose.Wire.Sigs.preLen a b : Int)).toNat =
      _root_.PqGoose.Wire.Sigs.preLen a b from rfl]
    by_cases hv : _root_.PqChain.Wire.ShrincsSig.ValidLen (_root_.PqGoose.Wire.Sigs.preLen a b)
    · rw [decide_eq_true hv]
      try wp_auto
      have hvl : sint.Z (vcur.len - W64 2) = (rest.length : Int) := by
        have : 2 ≤ sint.Z vcur.len := by omega
        rw [hrl]; word
      rw [hvl, hn]
      by_cases hfit : _root_.PqGoose.Wire.Sigs.preLen a b ≤ rest.length
      · rw [decide_eq_false (by omega)]
        try wp_auto
        have hw : W64 (uint.Z r) = W64 (_root_.PqGoose.Wire.Sigs.preLen a b : Int) := by rw [hrn]
        rw [hw]
        have hpz : sint.Z (W64 (_root_.PqGoose.Wire.Sigs.preLen a b : Int)) =
            (_root_.PqGoose.Wire.Sigs.preLen a b : Int) := by word
        have hcap2 : sint.Z (vcur.cap - W64 2) = sint.Z vcur.cap - 2 := by
          have : 2 ≤ sint.Z vcur.cap := by omega
          word
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
          rw [hpz, show sint.Z (W64 0) = 0 from rfl]; omega, by rw [hpz, hcap2]; omega⟩)]
        have hwin := window_nat (GF := GF) (slice.slice vcur w8 (W64 2) vcur.len) (ofU8 rest) 0
          (_root_.PqGoose.Wire.Sigs.preLen a b) (by omega) (by omega) (by simp; omega)
        rw [show subslice 0 (_root_.PqGoose.Wire.Sigs.preLen a b) (ofU8 rest) =
          ofU8 (rest.take (_root_.PqGoose.Wire.Sigs.preLen a b)) from by
            simp [subslice, ofU8_take]] at hwin
        rw [show ((0 : Nat) : Int) = 0 from rfl] at hwin
        ihave #Hw := hwin $$ Hv2
        try wp_auto
        wp_apply wp_slice_literal (V := pqwire.ShrincsSig)
        isplitr
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        try wp_auto
        wp_apply (wp_slice_append (V := pqwire.ShrincsSig) (t := pqwire.ShrincsSig.ty) ssl gs _ _
          (DFrac.own 1)) $$ [Hns Hcap Hlit] as %ssl' ⟨Hns, Hcap, -⟩
        · iframe
        try wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hpz]; omega, by rw [hpz, hvl]; omega,
          by rw [hvl, hcap2]; omega⟩)]
        have hsuf2 := suffix_nat (GF := GF) (slice.slice vcur w8 (W64 2) vcur.len) (ofU8 rest)
          (_root_.PqGoose.Wire.Sigs.preLen a b) (by omega) (by simp; omega)
        rw [← ofU8_drop, show (slice.slice vcur w8 (W64 2) vcur.len).len = vcur.len - W64 2 from rfl]
          at hsuf2
        ihave #Hv3 := hsuf2 $$ Hv2
        try wp_auto
        wp_for_post
        iframe
        let sg : _root_.PqChain.Wire.ShrincsSig :=
          ⟨rest.take (_root_.PqGoose.Wire.Sigs.preLen a b), by
            rw [List.length_take_of_le hfit]; exact hv⟩
        iexists _, _, rest.drop (_root_.PqGoose.Wire.Sigs.preLen a b), _, acc ++ [sg]
        iframe
        isplitr
        · iexact Hv3
        isplitr
        · iapply ShRep_snoc
          isplitr
          · iexact Hrep
          iexact Hw
        ipureintro
        rw [Hinv, _root_.PqGoose.Wire.Sigs.decodeMany_step (a :: b :: rest) sg _
          (_root_.PqGoose.Wire.Sigs.prefixed_ok a b rest hv hfit) (by simp; omega), Option.map_map]
        congr 1
        funext x
        simp
      · rw [decide_eq_true (by omega)]
        try wp_auto
        wp_apply (wpBadLen Errorf) $$ [] as %e %He
        · iexact HenvK
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ
        have hdm : _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.ShrincsSig) bs = none := by
          rw [Hinv, _root_.PqGoose.Wire.Sigs.decodeMany_none _ hne
            (_root_.PqGoose.Wire.Sigs.prefixed_short a b rest hv (by omega))]
          rfl
        simp only [ShsOut]
        rw [show _root_.PqChain.Wire.WholeCodec.decode
            (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.ShrincsSig) bs =
            _root_.PqChain.Wire.BList.decode bs from rfl]
        simp only [_root_.PqChain.Wire.BList.decode, hdm]
        ipureintro; exact He
    · rw [decide_eq_false hv]
      try wp_auto
      call_errorf
      wp_for_post
      try wp_auto
      iapply HΦ
      have hdm : _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.ShrincsSig) bs = none := by
        rw [Hinv, _root_.PqGoose.Wire.Sigs.decodeMany_none _ hne
          (_root_.PqGoose.Wire.Sigs.prefixed_invalid a b rest hv)]
        rfl
      simp only [ShsOut]
      rw [show _root_.PqChain.Wire.WholeCodec.decode
          (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.ShrincsSig) bs =
          _root_.PqChain.Wire.BList.decode bs from rfl]
      simp only [_root_.PqChain.Wire.BList.decode, hdm]
      ipureintro; exact He0
  · simp only [decide_eq_false hc, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnil : cur = [] := by
      rw [show sint.Z (W64 0) = 0 from rfl] at hc
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hdm : _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.ShrincsSig) bs =
        some acc := by
      rw [Hinv, _root_.PqGoose.Wire.decodeMany_nil]; simp
    ihave %Hln := ownSlice_len $$ Hns
    ihave %hgl := ShRep_length gs acc $$ Hrep
    have hnl : sint.Z ssl.len = gs.length := by
      rw [Hln.1, show sint.nat ssl.len = (sint.Z ssl.len).toNat from rfl]; omega
    imod ownSlice_persist $$ Hns with #Hns
    iunfold WireEnv at Henv
    icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, -, -, -, -, -, -, -, #HeT,
      -, -, -⟩
    wp_auto
    simp only [ShsOut]
    rw [show _root_.PqChain.Wire.WholeCodec.decode
        (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.ShrincsSig) bs =
        _root_.PqChain.Wire.BList.decode bs from rfl]
    simp only [_root_.PqChain.Wire.BList.decode, hdm]
    by_cases hbig : acc.length < 2 ^ 16
    · rw [decide_eq_false (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
      wp_auto
      iapply HΦ
      simp only [hbig, ↓reduceDIte]
      isplitr
      · ipureintro; trivial
      iexists gs
      isplitr
      · iexact Hns
      iexact Hrep
    · rw [decide_eq_true (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
      wp_auto
      iapply HΦ
      simp only [hbig, ↓reduceDIte]
      ipureintro; exact Hne.2.2

/-- A Go `HtlcSig` holds a Lean entry: its kind byte is the entry's kind, and
the field of that kind holds the entry. The other field is not read. -/
def HtlcRep (g : pqwire.HtlcSig) : _root_.PqGoose.Wire.Sigs.Entry → Prop
  | ⟨.plain, x⟩ => g.Kind' = W8 0 ∧ g.Sig'.arr = ofU8 (show _root_.PqChain.Wire.Sig521 from x).1
  | ⟨.pre, x⟩ => g.Kind' = W8 1 ∧ PreSigRep g.Pre' x

/-- The bytes of an entry, as the list encoder writes them. -/
noncomputable def entryBytes (e : _root_.PqGoose.Wire.Sigs.Entry) : List UInt8 :=
  @BtcLean.Serialize.Codec.encode e.1.Sig (_root_.PqChain.Wire.instCodecEntryKindSig e.1) e.2

/-- `encodeSigs` returns the bytes of the Lean tuple's encoding. -/
theorem wpEncodeSigs (sl : GoSlice) (gs : List pqwire.HtlcSig)
    (ks : List _root_.PqChain.Wire.EntryKind) (t : _root_.PqChain.Wire.SigTuple ks)
    (h : List.Forall₂ HtlcRep gs (_root_.PqGoose.Wire.Sigs.toList ks t)) :
    {{ (sl ↦*□ gs : IProp GF) }}
      (App (Val #(functions pqwire.encodeSigs [])) (Val #sl))
    {{ (b : GoSlice), RET #b;
        b ↦* ofU8 (BtcLean.Serialize.Codec.encode t) ∗ ownSliceCap w8 b (DFrac.own 1) }} := by
  wp_start as #Hns
  ihave %Hl := ownSlice_len $$ Hns
  wp_auto
  have hgl : gs.length = (_root_.PqGoose.Wire.Sigs.toList ks t).length := h.length_eq
  have hnl : sint.Z sl.len = gs.length := by
    rw [Hl.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]
    have := Hl.2; omega
  ihave Hsl := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  ihave IH : iprop(∃ (iv : w64) (bcur : GoSlice),
      "i" ∷ i_ptr ↦ iv ∗ "b" ∷ b_ptr ↦ bcur ∗
      "Hsl" ∷ bcur ↦* ofU8 (((_root_.PqGoose.Wire.Sigs.toList ks t).take (sint.Z iv).toNat).flatMap
        entryBytes) ∗
      "Hcap" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ gs.length⌝) $$ [i b Hsl Hcap]
  · iexists W64 0, slice.nil
    rw [show zero_val GoSlice = slice.nil from rfl]
    iframe
    have e0 : ofU8 (((_root_.PqGoose.Wire.Sigs.toList ks t).take (sint.Z (W64 0)).toNat).flatMap
        entryBytes) = [] := by simp [ofU8]
    rw [e0]
    isplitl [Hsl]
    · iexact Hsl
    isplitl [Hcap]
    · iexact Hcap
    ipureintro
    exact ⟨le_refl 0, by simp⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z sl.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    rw [ite_eq_left ⟨Hi.1, live⟩]
    have hj : (sint.Z iv).toNat < gs.length := by omega
    have hj' : (sint.Z iv).toNat < (_root_.PqGoose.Wire.Sigs.toList ks t).length := by omega
    have hrep : HtlcRep gs[(sint.Z iv).toNat] (_root_.PqGoose.Wire.Sigs.toList ks t)[(sint.Z iv).toNat] := by
      have := h.get hj hj'
      simpa using this
    wp_apply wp_load_slice_index sl (sint.Z iv) gs DFrac.discard gs[(sint.Z iv).toNat] Hi.1
      $$ [] as -
    · isplitr; iexact Hns; ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    imod (typedPointsto_dfractional s_ptr _).dfractional_persist (DFrac.own 1) $$ s with #Hs
    icases (pqwire.HtlcSig.HtlcSig_access_load_Kind (GF := GF) s_ptr _
      DFrac.discard).access_strict $$ Hs with ⟨#Hk, -⟩
    try wp_auto
    have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have htk : (_root_.PqGoose.Wire.Sigs.toList ks t).take ((sint.Z iv).toNat + 1) =
        (_root_.PqGoose.Wire.Sigs.toList ks t).take (sint.Z iv).toNat ++
          [(_root_.PqGoose.Wire.Sigs.toList ks t)[(sint.Z iv).toNat]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj']; rfl
    obtain ⟨⟨k, x⟩, he⟩ : ∃ e, (_root_.PqGoose.Wire.Sigs.toList ks t)[(sint.Z iv).toNat] = e :=
      ⟨_, rfl⟩
    rw [he] at hrep htk
    cases k with
    | plain =>
      obtain ⟨h1, h2⟩ := hrep
      rw [h1, decide_eq_false (by intro hh; have := congrArg (fun w : w8 => uint.Z w) hh; simp at this)]
      try wp_auto
      icases (pqwire.HtlcSig.HtlcSig_access_load_Sig (GF := GF) s_ptr _
        DFrac.discard).access_strict $$ Hs with ⟨#Hf, -⟩
      try wp_auto
      have hx : (show _root_.PqChain.Wire.Sig521 from x).1.length = 132 := x.2
      have hlen : gs[(sint.Z iv).toNat].Sig'.arr.length < 2 ^ 63 := by
        rw [h2, ofU8, List.length_map]; simp only at hx ⊢; rw [hx]; norm_num
      wp_apply (wpAppendArray (GF := GF) bcur _ _ 132 _ hlen)
        $$ [Hsl Hcap] as %b1 ⟨Hsl, Hcap⟩
      · iframe; iexact Hf
      try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      rw [hnext, htk]
      simp only [List.flatMap_append, List.flatMap_singleton, ofU8_append]
      rw [show entryBytes ⟨_root_.PqChain.Wire.EntryKind.plain, x⟩ = x.1 from rfl, ← h2]
      isplitl [Hsl]
      · iexact Hsl
      ipureintro
      constructor <;> word
    | pre =>
      obtain ⟨h1, h2⟩ := hrep
      rw [h1, decide_eq_true rfl]
      try wp_auto
      icases (pqwire.HtlcSig.HtlcSig_access_load_Pre (GF := GF) s_ptr _
        DFrac.discard).access_strict $$ Hs with ⟨#Hf, -⟩
      wp_apply (wpPreSigEncodePtr _ _ _ h2) $$ [] as %out ⟨Hout, -⟩
      · iexact Hf
      try wp_auto
      wp_apply (wp_slice_append (V := w8) (t := go.byte) bcur _ out _ (DFrac.own 1))
        $$ [Hsl Hcap Hout] as %b1 ⟨Hsl, Hcap, -⟩
      · iframe
      try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      rw [hnext, htk]
      simp only [List.flatMap_append, List.flatMap_singleton, ofU8_append]
      rw [show entryBytes ⟨_root_.PqChain.Wire.EntryKind.pre, x⟩ =
        BtcLean.Serialize.Codec.encode (α := _root_.PqChain.Wire.PreSig) x from rfl]
      isplitl [Hsl]
      · iexact Hsl
      ipureintro
      constructor <;> word
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    have hall : (sint.Z iv).toNat = (_root_.PqGoose.Wire.Sigs.toList ks t).length := by omega
    rw [hall, List.take_length, show List.flatMap entryBytes (_root_.PqGoose.Wire.Sigs.toList ks t) =
      BtcLean.Serialize.Codec.encode t from (_root_.PqGoose.Wire.Sigs.encode_toList ks t).symm]
    iframe

/-- `decodePreSig` on an input the Lean decoder reads. -/
theorem wpDecodePreSigSome (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8)
    (p : _root_.PqChain.Wire.PreSig) (r : List UInt8)
    (hd : BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.PreSig) bs = some (p, r)) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodePreSig [])) (Val #s))
    {{ (pv : pqwire.PreSig) (rest : GoSlice) (err : GoInterface),
        RET (PairV (PairV #pv #rest) #err);
        ⌜err = interface.nil ∧ PreSigRep pv p⌝ ∗ rest ↦*□ ofU8 r }} := by
  have h := wpDecodePreSig (GF := GF) Errorf s bs
  simp only [PreSigOut, hd] at h
  exact h

/-- `decodePreSig` on an input the Lean decoder rejects. -/
theorem wpDecodePreSigNone (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8)
    (hd : BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.PreSig) bs = none) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodePreSig [])) (Val #s))
    {{ (pv : pqwire.PreSig) (rest : GoSlice) (err : GoInterface),
        RET (PairV (PairV #pv #rest) #err); ⌜err ≠ interface.nil⌝ }} := by
  have h := wpDecodePreSig (GF := GF) Errorf s bs
  simp only [PreSigOut, hd] at h
  exact h

/-- The byte Go stores for a kind. -/
def htlcKindByte : _root_.PqChain.Wire.EntryKind → w8
  | .plain => W8 0
  | .pre => W8 1

/-- What `decodeSigs` returns against the Lean decoder of a tuple of a
shape: on success the nil error and a slice of Go entries holding the
tuple's entries, and otherwise a non-nil error. -/
noncomputable def SigsOut (ks : List _root_.PqChain.Wire.EntryKind) (bs : List UInt8)
    (sigsl : GoSlice) (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.SigTuple ks) bs with
  | some t => iprop(⌜err = interface.nil⌝ ∗ ∃ gs, sigsl ↦*□ gs ∗
      ⌜List.Forall₂ HtlcRep gs (_root_.PqGoose.Wire.Sigs.toList ks t)⌝)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `decodeSigs` returns what the Lean decoder of the shape's tuple
returns, for a Go shape that holds the bytes of a Lean shape. -/
theorem wpDecodeSigs (Errorf : ErrorfContract GF) (s sh : GoSlice) (bs : List UInt8)
    (ks : List _root_.PqChain.Wire.EntryKind) (hks : ks.length < 2 ^ 16) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs ∗ sh ↦*□ ks.map htlcKindByte : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeSigs [])) (Val #s)) (Val #sh))
    {{ (sigsl : GoSlice) (err : GoInterface), RET (PairV #sigsl #err);
        SigsOut ks bs sigsl err }} := by
  wp_start as ⟨#Henv, #Hs, #Hsh⟩
  ihave %Hl := ownSlice_len $$ Hsh
  have hnl : sint.Z sh.len = ks.length := by
    have := Hl.1
    rw [List.length_map, show sint.nat sh.len = (sint.Z sh.len).toNat from rfl] at this
    have := Hl.2; omega
  wp_auto
  rw [decide_eq_false (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
  wp_auto
  wp_apply (wp_slice_make3 (V := pqwire.HtlcSig) (W64 0) sh.len ⟨by decide, by
    rw [hnl, show sint.Z (W64 0) = 0 from rfl]; omega⟩) as %sl0 ⟨Hsl, Hcap, -⟩
  try wp_auto
  ihave IH : iprop(∃ (iv : w64) (kv : w8) (vcur sigsl : GoSlice) (cur : List UInt8)
      (gs : List pqwire.HtlcSig) (acc : List _root_.PqGoose.Wire.Sigs.Entry),
      "i" ∷ i_ptr ↦ iv ∗ "k" ∷ k_ptr ↦ kv ∗ "v" ∷ v_ptr ↦ vcur ∗ "#Hv" ∷ vcur ↦*□ ofU8 cur ∗
      "sigs" ∷ sigs_ptr ↦ sigsl ∗ "Hns" ∷ sigsl ↦* gs ∗
      "Hcap" ∷ ownSliceCap pqwire.HtlcSig sigsl (DFrac.own 1) ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ ks.length ∧ List.Forall₂ HtlcRep gs acc ∧
        _root_.PqGoose.Wire.Sigs.decodeL ks bs =
          (_root_.PqGoose.Wire.Sigs.decodeL (ks.drop (sint.Z iv).toNat) cur).map
            (fun p => (acc ++ p.1, p.2))⌝) $$ [i k v sigs Hsl Hcap]
  · iexists W64 0, _, s, sl0, bs, [], []
    rw [List.replicate_zero]
    iframe
    isplitr
    · iexact Hs
    ipureintro
    refine ⟨le_refl 0, by simp, List.Forall₂.nil, ?_⟩
    simp
  wp_for IH
  ihave %Hlv := ownSlice_len $$ Hv
  ihave %Hwv := ownSlice_wf $$ Hv
  have hcl : (cur.length : Int) = sint.Z vcur.len := by
    have := Hlv.1
    rw [length_ofU8, show sint.nat vcur.len = (sint.Z vcur.len).toNat from rfl] at this
    omega
  by_cases live : sint.Z iv < sint.Z sh.len
  · simp only [decide_eq_true live, ↓reduceIte, _root_.decide_true]
    wp_auto
    rw [ite_eq_left ⟨Hinv.1, live⟩]
    have hj : (sint.Z iv).toNat < ks.length := by omega
    wp_apply wp_load_slice_index (t := pqwire.EntryKind.ty) sh (sint.Z iv) (ks.map htlcKindByte) DFrac.discard
      (htlcKindByte ks[(sint.Z iv).toNat]) Hinv.1 $$ [] as -
    · isplitr; iexact Hsh; ipureintro; simp [hj]
    try wp_auto
    have hdl := _root_.PqGoose.Wire.Sigs.decodeL_drop ks (sint.Z iv).toNat hj cur
    have hsucc : sint.Z (iv + W64 1) = sint.Z iv + 1 := by word
    have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by rw [hsucc]; omega
    have hbad : _root_.PqGoose.Wire.Sigs.decodeL
        (ks[(sint.Z iv).toNat] :: ks.drop ((sint.Z iv).toNat + 1)) cur = none →
        _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.SigTuple ks) bs = none := by
      intro hn
      apply _root_.PqGoose.Wire.Sigs.decodeExact_none
      rw [Hinv.2.2.2, hdl, hn]; rfl
    obtain ⟨k, hk⟩ : ∃ k, ks[(sint.Z iv).toNat] = k := ⟨_, rfl⟩
    rw [hk] at hdl hbad
    rw [hk]
    cases k with
    | pre =>
      rw [show htlcKindByte _root_.PqChain.Wire.EntryKind.pre = W8 1 from rfl, decide_eq_true rfl]
      try wp_auto
      cases hd : BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.PreSig) cur with
      | none =>
        wp_apply (wpDecodePreSigNone Errorf vcur cur hd) $$ [] as %pv %rest %err %Herr
        · isplitr; iexact Henv; iexact Hv
        try wp_auto
        cases err with
        | nil => exact absurd rfl Herr
        | ok ie =>
          wp_auto
          wp_for_post
          try wp_auto
          iapply HΦ
          have h0 := hbad (_root_.PqGoose.Wire.Sigs.decodeL_cons_none _ _ cur hd)
          simp only [SigsOut, h0]
          ipureintro; exact Herr
      | some pr =>
        obtain ⟨p, r⟩ := pr
        wp_apply (wpDecodePreSigSome Errorf vcur cur p r hd) $$ [] as %pv %rest %err ⟨%Herr, #Hr⟩
        · isplitr; iexact Henv; iexact Hv
        obtain ⟨rfl, hrep⟩ := Herr
        try wp_auto
        wp_apply wp_slice_literal (V := pqwire.HtlcSig)
        isplitr
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        try wp_auto
        wp_apply (wp_slice_append (V := pqwire.HtlcSig) (t := pqwire.HtlcSig.ty) sigsl gs _ _
          (DFrac.own 1)) $$ [Hns Hcap Hlit] as %sigsl' ⟨Hns, Hcap, -⟩
        · iframe
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _, _, r, _, acc ++ [⟨_root_.PqChain.Wire.EntryKind.pre, p⟩]
        iframe
        isplitr
        · iexact Hr
        ipureintro
        refine ⟨by rw [hsucc]; omega, by rw [hsucc]; omega, List.rel_append Hinv.2.2.1
          (List.Forall₂.cons ⟨rfl, hrep⟩ List.Forall₂.nil), ?_⟩
        rw [Hinv.2.2.2, hdl, _root_.PqGoose.Wire.Sigs.decodeL_cons_some _root_.PqChain.Wire.EntryKind.pre _ cur p r hd, hnext,
          Option.map_map]
        congr 1
        funext x
        simp
    | plain =>
      rw [show htlcKindByte _root_.PqChain.Wire.EntryKind.plain = W8 0 from rfl,
        decide_eq_false (by intro hh; have := congrArg (fun w : w8 => uint.Z w) hh; simp at this)]
      try wp_auto
      by_cases hshort : cur.length < 132
      · rw [decide_eq_true (by rw [show sint.Z (W64 132) = 132 from rfl]; omega)]
        try wp_auto
        wp_apply (wpBadLen Errorf) $$ [] as %e %He
        · iexact Henv
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ
        have h0 := hbad (_root_.PqGoose.Wire.Sigs.decodeL_cons_none _ _ cur
          (_root_.PqGoose.Wire.Sigs.bytes_decode_short 132 cur hshort))
        simp only [SigsOut, h0]
        ipureintro; exact He
      · rw [decide_eq_false (by rw [show sint.Z (W64 132) = 132 from rfl]; omega)]
        try wp_auto
        have hlong : 132 ≤ cur.length := by omega
        have hcap : 132 ≤ sint.Z vcur.cap := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
          rw [show sint.Z (W64 132) = 132 from rfl]; omega⟩)]
        icases (pqwire.HtlcSig.HtlcSig_access_store_Sig (GF := GF) s_ptr _
          (array.mk 132 (subslice 0 132 (ofU8 cur)))).access_strict $$ s with ⟨Hfld, Hclose⟩
        wp_apply (wpCopyArray (GF := GF) _ 132 (by norm_num) _ _ (subslice 0 132 (ofU8 cur))
          (by simp [subslice]; omega)) $$ [Hfld] as %k1 Hfld
        · iframe
          iapply (window_nat vcur (ofU8 cur) 0 132 (by norm_num) (by norm_num) (by simp; omega))
          iexact Hv
        ihave s := Hclose $$ Hfld
        try wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
          rw [show sint.Z (W64 132) = 132 from rfl]; omega, Hwv.2⟩)]
        try wp_auto
        wp_apply wp_slice_literal (V := pqwire.HtlcSig)
        isplitr
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        try wp_auto
        wp_apply (wp_slice_append (V := pqwire.HtlcSig) (t := pqwire.HtlcSig.ty) sigsl gs _ _
          (DFrac.own 1)) $$ [Hns Hcap Hlit] as %sigsl' ⟨Hns, Hcap, -⟩
        · iframe
        try wp_auto
        wp_for_post
        iframe
        ihave #Hv' := suffix_nat vcur (ofU8 cur) 132 (by norm_num) (by simp; omega) $$ Hv
        have hd := _root_.PqGoose.Wire.Sigs.bytes_decode_long 132 cur hlong
        iexists _, _, _, _, cur.drop 132, _,
          acc ++ [⟨_root_.PqChain.Wire.EntryKind.plain, ⟨cur.take 132, by simp; omega⟩⟩]
        iframe
        rw [← ofU8_drop]
        isplitr
        · iexact Hv'
        ipureintro
        refine ⟨by rw [hsucc]; omega, by rw [hsucc]; omega, List.rel_append Hinv.2.2.1
          (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil), ?_⟩
        · show subslice 0 132 (ofU8 cur) = ofU8 (cur.take 132)
          simp [subslice, ofU8_take]
        rw [Hinv.2.2.2, hdl, _root_.PqGoose.Wire.Sigs.decodeL_cons_some
          _root_.PqChain.Wire.EntryKind.plain _ cur _ _ hd, hnext, Option.map_map]
        congr 1
        funext x
        simp
  · simp only [decide_eq_false live, ↓reduceIte, _root_.decide_false, Bool.false_eq_true]
    have hall : (sint.Z iv).toNat = ks.length := by omega
    have hdl : _root_.PqGoose.Wire.Sigs.decodeL ks bs = some (acc, cur) := by
      rw [Hinv.2.2.2, hall, List.drop_length]
      simp [_root_.PqGoose.Wire.Sigs.decodeL]
    iunfold WireEnv at Henv
    icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, -, -, -, -, -, #HeB, -, -,
      #Hfmt, -, -⟩
    wp_auto
    by_cases hc : cur = []
    · subst hc
      have hv0 : sint.Z vcur.len = 0 := by simp at hcl; omega
      rw [show vcur.len = W64 0 from by word]
      rw [decide_eq_true rfl]
      simp only [Bool.not_true]
      imod ownSlice_persist $$ Hns with #Hns
      wp_auto
      obtain ⟨t, ht, htl⟩ := _root_.PqGoose.Wire.Sigs.decodeExact_of_decodeL ks bs acc hdl
      iapply HΦ
      simp only [SigsOut, ht]
      isplitr
      · ipureintro; trivial
      iexists gs
      isplitr
      · iexact Hns
      ipureintro
      rw [htl]; exact Hinv.2.2.1
    · have hv0 : sint.Z vcur.len ≠ 0 := by
        intro h0; apply hc; apply List.eq_nil_of_length_eq_zero; omega
      rw [decide_eq_false (by intro h0; apply hv0; rw [h0]; rfl)]
      simp only [Bool.not_false]
      wp_auto
      call_errorf
      iapply HΦ
      have h0 := _root_.PqGoose.Wire.Sigs.decodeExact_none_rest ks bs acc cur hc hdl
      simp only [SigsOut, h0]
      ipureintro; exact He0

/-- `checkShape` returns the nil error exactly when the entries' kinds are
the shape's kinds, in order. -/
theorem wpCheckShape (Errorf : ErrorfContract GF) (sl sh : GoSlice) (gs : List pqwire.HtlcSig)
    (ks : List _root_.PqChain.Wire.EntryKind) :
    {{ (WireEnv ∗ sl ↦*□ gs ∗ sh ↦*□ ks.map htlcKindByte : IProp GF) }}
      (App (App (Val #(functions pqwire.checkShape [])) (Val #sl)) (Val #sh))
    {{ (err : GoInterface), RET #err;
        ⌜err = interface.nil ↔ gs.map (·.Kind') = ks.map htlcKindByte⌝ }} := by
  wp_start as ⟨#Henv, #Hsl, #Hsh⟩
  ihave %Hl := ownSlice_len $$ Hsl
  ihave %Hk := ownSlice_len $$ Hsh
  have hgl : sint.Z sl.len = gs.length := by
    rw [Hl.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; have := Hl.2; omega
  have hkl : sint.Z sh.len = ks.length := by
    have := Hk.1
    rw [List.length_map, show sint.nat sh.len = (sint.Z sh.len).toNat from rfl] at this
    have := Hk.2; omega
  iunfold WireEnv at Henv
  icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, -, -, -, -, -, #HeB, -, -,
    #Hfmt, -, -⟩
  wp_auto
  by_cases hlen : gs.length = ks.length
  · rw [show sl.len = sh.len from by word]
    rw [decide_eq_true rfl]
    simp only [Bool.not_true]
    wp_auto
    rename_i gi_ptr
    irename : (gi_ptr ↦ (zero_val w64 : w64) : IProp GF) => Hgi
    ihave IH : iprop(∃ (iv gv : w64),
        "i" ∷ i_ptr ↦ iv ∗ "gi" ∷ gi_ptr ↦ gv ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ gs.length ∧
          (gs.take (sint.Z iv).toNat).map (·.Kind') =
            (ks.take (sint.Z iv).toNat).map htlcKindByte⌝) $$ [i Hgi]
    · iexists W64 0, _
      iframe
      ipureintro
      exact ⟨le_refl 0, by simp, by simp⟩
    wp_for IH
    by_cases live : sint.Z iv < sint.Z sl.len
    · simp only [decide_eq_true live, ↓reduceIte, _root_.decide_true]
      wp_auto
      rw [ite_eq_left ⟨Hi.1, live⟩]
      have hj : (sint.Z iv).toNat < gs.length := by omega
      have hj' : (sint.Z iv).toNat < ks.length := by omega
      wp_apply wp_load_slice_index sl (sint.Z iv) gs DFrac.discard gs[(sint.Z iv).toNat] Hi.1
        $$ [] as -
      · isplitr; iexact Hsl; ipureintro; exact List.getElem?_eq_getElem hj
      try wp_auto
      rw [ite_eq_left ⟨Hi.1, live⟩]
      icases ownSlice_elem_acc (sint.Z iv) gs[(sint.Z iv).toNat] sl DFrac.discard gs Hi.1
        (List.getElem?_eq_getElem hj) $$ Hsl with ⟨#Hel, -⟩
      icases (pqwire.HtlcSig.HtlcSig_access_load_Kind (GF := GF) _ _
        DFrac.discard).access_strict $$ Hel with ⟨#Hk, -⟩
      try wp_auto
      have live' : sint.Z iv < sint.Z sh.len := by omega
      rw [ite_eq_left ⟨Hi.1, live'⟩]
      wp_apply wp_load_slice_index (t := pqwire.EntryKind.ty) sh (sint.Z iv) (ks.map htlcKindByte)
        DFrac.discard (htlcKindByte ks[(sint.Z iv).toNat]) Hi.1 $$ [] as -
      · isplitr; iexact Hsh; ipureintro; simp [hj']
      try wp_auto
      have hsucc : sint.Z (iv + W64 1) = sint.Z iv + 1 := by word
      have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by rw [hsucc]; omega
      by_cases heq : gs[(sint.Z iv).toNat].Kind' = htlcKindByte ks[(sint.Z iv).toNat]
      · rw [decide_eq_true heq]
        simp only [Bool.not_true]
        try wp_auto
        wp_for_post
        iframe
        iexists _, _
        iframe
        ipureintro
        refine ⟨by rw [hsucc]; omega, by rw [hsucc]; omega, ?_⟩
        rw [hnext, List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem hj']
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        rw [Hi.2.2, heq]
      · rw [decide_eq_false heq]
        simp only [Bool.not_false]
        try wp_auto
        call_errorf
        wp_for_post
        try wp_auto
        iapply HΦ
        ipureintro
        constructor
        · intro h0; exact absurd h0 He0
        · intro hm
          exfalso; apply heq
          have := congrArg (fun l => l[(sint.Z iv).toNat]?) hm
          simp [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
          exact this
    · simp only [decide_eq_false live, ↓reduceIte, _root_.decide_false, Bool.false_eq_true]
      wp_auto
      iapply HΦ
      ipureintro
      have hall : (sint.Z iv).toNat = gs.length := by omega
      have h2 := Hi.2.2
      rw [hall, List.take_length, hlen, List.take_length] at h2
      exact ⟨fun _ => h2, fun _ => rfl⟩
  · rw [decide_eq_false (by intro h0; apply hlen; rw [h0] at hgl; omega)]
    simp only [Bool.not_false]
    wp_auto
    call_errorf
    iapply HΦ
    ipureintro
    constructor
    · intro h0; exact absurd h0 He0
    · intro hm
      exfalso; apply hlen
      have := congrArg List.length hm
      simpa using this

end

end PqGoose
end Perennial
