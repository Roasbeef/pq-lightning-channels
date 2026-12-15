import PqGoose.Wire.Lists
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

end

end PqGoose
end Perennial
