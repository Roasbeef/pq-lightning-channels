import PqGoose.Wire.Closing
/-!
  # The `closing_sig` TLV set

  `pqwire.ClosingSigTlvs` against `PqChain.Wire.ClosingSigTlvs`: its encoder
  returns the bytes of the Lean schema's encoding, and its strict and lenient
  decoders return what the Lean schema's decoders return. Six fields are
  optional (three 66-byte partial signatures and three hybrid closee sets)
  and two are fixed nonces.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqwire.Assumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- An optional 66-byte partial signature: a nil pointer for an absent
field, and otherwise read access to an array holding the Lean bytes. -/
noncomputable def OptPs {t : UInt64} (p : Loc)
    (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.PartialSig)) : IProp GF :=
  match o with
  | none => iprop(⌜p = Loc.null⌝)
  | some f => iprop(∃ a : GoArray w8 66, p ↦□ a ∗ ⌜a.arr = ofU8 f.val.1⌝)

instance OptPs_persistent {t : UInt64} (p : Loc)
    (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.PartialSig)) :
    Persistent (OptPs (GF := GF) p o) := by
  cases o <;> unfold OptPs <;> infer_instance

/-- `appendPartialSig` appends the optional field's record. -/
theorem wpAppendPs (sl : GoSlice) (L : List _root_.PqChain.Wire.TlvRecord) (t : UInt64)
    (p : Loc) (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.PartialSig)) :
    {{ (AccRep sl L ∗ OptPs p o : IProp GF) }}
      (App (App (App (Val #(functions pqwire.appendPartialSig [])) (Val #sl))
        (Val #t.toBitVec)) (Val #p))
    {{ (sl' : GoSlice), RET #sl'; AccRep sl' (L ++ _root_.PqChain.Wire.Field.recordOpt o) }} := by
  wp_start as ⟨HA, Ho⟩
  wp_auto
  cases o with
  | none =>
    simp only [OptPs]
    icases Ho with %hp
    subst hp
    try wp_auto
    iapply HΦ
    simp only [_root_.PqChain.Wire.Field.recordOpt, List.append_nil]
    iexact HA
  | some f =>
    simp only [OptPs]
    icases Ho with ⟨%a, #Hp, %ha⟩
    ihave %hp := typedPointsto_not_null (GF := GF) p a DFrac.discard $$ Hp
    rw [decide_eq_false hp]
    try wp_auto
    ihave #Hs := slice_array_dq (GF := GF) _ 66 a DFrac.discard
      (by rw [ha]; simp [f.val.2]) $$ Hp
    rw [slice_arrayIndexRef_zeroW]
    wp_apply wpRec
    try wp_auto
    wp_apply wp_slice_literal (V := pqwire.Record)
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    iunfold AccRep at HA
    icases HA with ⟨%rds, Hrs, Hcap, #Hrep⟩
    try wp_auto
    wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rds _ _
      (DFrac.own 1) $$ [Hrs Hcap Hsingle] as %grown ⟨Hgrown, Hcap2, -⟩
    · isplitl [Hrs]
      · iexact Hrs
      isplitl [Hcap]
      · iexact Hcap
      iexact Hsingle
    try wp_auto
    iapply HΦ
    iunfold AccRep
    iexists _
    isplitl [Hgrown]
    · iexact Hgrown
    isplitl [Hcap2]
    · iexact Hcap2
    simp only [_root_.PqChain.Wire.Field.recordOpt, _root_.PqChain.Wire.Field.toRecord]
    iapply (RecsRep_snoc rds L _ _ rfl)
    isplitr
    · iexact Hrep
    rw [show ofU8 (_root_.PqChain.Wire.WholeCodec.encode f.val) = a.arr from by
      rw [ha]; rfl]
    iexact Hs

/-- A Go `HybridCloseeSig` holds a Lean one: the array holds the partial
signature's bytes, and the SHRINCS signature's slice gives read access to
the Lean signature's bytes. -/
noncomputable def HceRep (g : pqwire.HybridCloseeSig) (p : _root_.PqChain.Wire.HybridCloseeSig) :
    IProp GF :=
  iprop(⌜g.PartialSig'.arr = ofU8 p.1.1⌝ ∗ g.Shrincs'.b' ↦*□ ofU8 p.2.1)

instance HceRep_persistent (g : pqwire.HybridCloseeSig) (p : _root_.PqChain.Wire.HybridCloseeSig) :
    Persistent (HceRep (GF := GF) g p) := by
  unfold HceRep; infer_instance

/-- `HybridCloseeSig.encode` returns the bytes of the Lean set's whole-value
encoding. -/
theorem wpHceEncode (g : pqwire.HybridCloseeSig) (p : _root_.PqChain.Wire.HybridCloseeSig) :
    {{ (HceRep g p : IProp GF) }}
      (App (Val #(methods pqwire.HybridCloseeSig.ty go!"encode" #g)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.WholeCodec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as #Hr
  iunfold HceRep at Hr
  icases Hr with ⟨%hp, #Hb⟩
  wp_auto
  imod (typedPointsto_dfractional h_ptr _).dfractional_persist (DFrac.own 1) $$ h with #Hh
  icases (pqwire.HybridCloseeSig.HybridCloseeSig_access_load_PartialSig (GF := GF) h_ptr g
    DFrac.discard).access_strict $$ Hh with ⟨#Hf0, -⟩
  icases (pqwire.HybridCloseeSig.HybridCloseeSig_access_load_Shrincs (GF := GF) h_ptr g
    DFrac.discard).access_strict $$ Hh with ⟨#Hf1, -⟩
  icases (pqwire.ShrincsSig.ShrincsSig_access_load_b (GF := GF) _ g.Shrincs'
    DFrac.discard).access_strict $$ Hf1 with ⟨#Hb1, -⟩
  ihave #Hs0 := slice_array_dq (GF := GF) _ 66 g.PartialSig' DFrac.discard
    (by rw [hp]; simp [p.1.2]) $$ Hf0
  wp_apply (wp_slice_literal (V := w8))
  isplitr
  · ipureintro; rfl
  iintro %e ⟨He, Hec⟩
  try wp_auto
  rw [slice_arrayIndexRef_zeroW]
  wp_apply (wp_slice_append_dfrac (V := w8) (t := go.byte) _ _ (DFrac.own 1) _ _ DFrac.discard)
    $$ [He Hec] as %s1 ⟨Hs1, Hcap1, -⟩
  · iframe
    isplitr
    · iexact Hs0
    ipureintro; exact DFrac.valid_own_one
  try wp_auto
  wp_apply (wp_slice_append_dfrac (V := w8) (t := go.byte) s1 _ (DFrac.own 1) _ _ DFrac.discard)
    $$ [Hs1 Hcap1] as %s3 ⟨Hs3, Hcap3, -⟩
  · iframe
    isplitr
    · iexact Hb
    ipureintro; exact DFrac.valid_own_one
  try wp_auto
  iapply HΦ
  rw [show ofU8 (_root_.PqChain.Wire.WholeCodec.encode p) =
    [] ++ g.PartialSig'.arr ++ ofU8 p.2.1 from by
      rw [hp]; simp [ofU8, _root_.PqChain.Wire.WholeCodec.encode]; rfl]
  iframe

/-- `HybridCloseeSig.encode`, called through a pointer, returns the bytes of
the Lean set's whole-value encoding. -/
theorem wpHceEncodePtr (h : Loc) (g : pqwire.HybridCloseeSig)
    (p : _root_.PqChain.Wire.HybridCloseeSig) :
    {{ (h ↦□ g ∗ HceRep g p : IProp GF) }}
      (App (Val #(methods pqwire.HybridCloseeSig.ty.PointerType go!"encode" #h)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.WholeCodec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as ⟨#Hh, #Hr⟩
  wp_auto
  wp_apply (wpHceEncode g p) $$ [] as %out ⟨Hout, Hcap⟩
  · iexact Hr
  iapply HΦ
  iframe

/-- An optional hybrid closee set: a nil pointer for an absent field, and
otherwise read access to a struct holding the Lean value. -/
noncomputable def OptHce {t : UInt64} (p : Loc)
    (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.HybridCloseeSig)) : IProp GF :=
  match o with
  | none => iprop(⌜p = Loc.null⌝)
  | some f => iprop(∃ v, p ↦□ v ∗ HceRep v f.val)

/-- `appendHybridCloseeSig` appends the optional field's record. -/
theorem wpAppendHce (sl : GoSlice) (L : List _root_.PqChain.Wire.TlvRecord) (t : UInt64)
    (p : Loc) (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.HybridCloseeSig)) :
    {{ (AccRep sl L ∗ OptHce p o : IProp GF) }}
      (App (App (App (Val #(functions pqwire.appendHybridCloseeSig [])) (Val #sl))
        (Val #t.toBitVec)) (Val #p))
    {{ (sl' : GoSlice), RET #sl'; AccRep sl' (L ++ _root_.PqChain.Wire.Field.recordOpt o) }} := by
  wp_start as ⟨HA, Ho⟩
  wp_auto
  cases o with
  | none =>
    simp only [OptHce]
    icases Ho with %hp
    subst hp
    try wp_auto
    iapply HΦ
    simp only [_root_.PqChain.Wire.Field.recordOpt, List.append_nil]
    iexact HA
  | some f =>
    simp only [OptHce]
    icases Ho with ⟨%v, #Hp, #hv⟩
    ihave %hp := typedPointsto_not_null (GF := GF) p v DFrac.discard $$ Hp
    rw [decide_eq_false hp]
    try wp_auto
    wp_apply (wpHceEncodePtr p v f.val) $$ [] as %o ⟨Ho, -⟩
    · isplitr; iexact Hp; iexact hv
    imod ownSlice_persist $$ Ho with #Ho
    try wp_auto
    wp_apply wpRec
    try wp_auto
    wp_apply wp_slice_literal (V := pqwire.Record)
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    iunfold AccRep at HA
    icases HA with ⟨%rds, Hrs, Hcap, #Hrep⟩
    try wp_auto
    wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rds _ _
      (DFrac.own 1) $$ [Hrs Hcap Hsingle] as %grown ⟨Hgrown, Hcap2, -⟩
    · isplitl [Hrs]
      · iexact Hrs
      isplitl [Hcap]
      · iexact Hcap
      iexact Hsingle
    try wp_auto
    iapply HΦ
    iunfold AccRep
    iexists _
    isplitl [Hgrown]
    · iexact Hgrown
    isplitl [Hcap2]
    · iexact Hcap2
    simp only [_root_.PqChain.Wire.Field.recordOpt, _root_.PqChain.Wire.Field.toRecord]
    iapply (RecsRep_snoc rds L _ _ rfl)
    isplitr
    · iexact Hrep
    iexact Ho

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
instance OptHce_persistent {t : UInt64} (p : Loc)
    (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.HybridCloseeSig)) :
    Persistent (OptHce (GF := GF) p o) := by
  cases o <;> unfold OptHce <;> infer_instance

/-- What `optPartialSig` returns, against `Field.lookupOpt`. -/
noncomputable def OptPsOut (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) (p : Loc)
    (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.Field.lookupOpt t _root_.PqChain.Wire.PartialSig rs with
  | some o => iprop(⌜err = interface.nil⌝ ∗ OptPs p o)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `optPartialSig` reads an optional field as `Field.lookupOpt` does. -/
theorem wpOptPs (Errorf : ErrorfContract GF) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) :
    {{ (WireEnv ∗ rsl ↦*□ rds ∗ RecsRep rds rs : IProp GF) }}
      (App (App (Val #(functions pqwire.optPartialSig [])) (Val #rsl)) (Val #t.toBitVec))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); |==> OptPsOut rs t p err }} := by
  wp_start as ⟨#Henv, #Hrs, #Hrep⟩
  wp_auto
  wp_apply (wpLookup rsl rds rs t) $$ [] as %rd %ok Hlk
  · isplitr; iexact Hrs; iexact Hrep
  cases hf : rs.find? (fun r => r.type == t) with
  | none =>
    simp only [LookupOut, hf]
    icases Hlk with %Hok
    subst Hok
    try wp_auto
    iapply HΦ
    simp only [OptPsOut, _root_.PqChain.Wire.Field.lookupOpt, hf, OptPs]
    imodintro
    isplitr <;> ipureintro <;> trivial
  | some q =>
    simp only [LookupOut, hf]
    icases Hlk with ⟨%Hok, #Hv⟩
    obtain ⟨Hok, -⟩ := Hok
    subst Hok
    ihave %Hl := ownSlice_len $$ Hv
    have hl : _root_.PqChain.Wire.Field.lookupOpt t _root_.PqChain.Wire.PartialSig rs =
        (if h : q.value.1.length = 66 then some (some ⟨⟨q.value.1, h⟩⟩) else none) := by
      simp only [_root_.PqChain.Wire.Field.lookupOpt, hf, _root_.PqChain.Wire.Field.ofRecord,
        find_type hf, ite_true]
      rw [_root_.PqGoose.Wire.decode_fixed 66 _root_.PqGoose.Wire.enc66]
      split <;> rfl
    have hz : sint.Z rd.Value'.len = (q.value.1.length : Int) := by
      have h1 := Hl.1
      have h2 := Hl.2
      simp only [length_ofU8] at h1
      have : (sint.Z rd.Value'.len).toNat = q.value.1.length := by rw [h1]
      omega
    try wp_auto
    by_cases h66 : q.value.1.length = 66
    · have hz' : rd.Value'.len = W64 66 := by
        have : sint.Z rd.Value'.len = 66 := by rw [hz, h66]; rfl
        word
      simp only [hz', decide_true, Bool.not_true]
      try wp_auto
      wp_apply (wpCopyArray (GF := GF) _ 66 (by norm_num) _ _ (ofU8 q.value.1)
        (by simp [length_ofU8, h66])) $$ [p] as %k Hp
      · isplitl [p]
        · iexact p
        iexact Hv
      try wp_auto
      iapply HΦ
      imod (typedPointsto_dfractional p_ptr _).dfractional_persist (DFrac.own 1) $$ Hp with #Hp
      imodintro
      simp only [OptPsOut, hl, dif_pos h66, OptPs]
      isplitr
      · ipureintro; trivial
      iexists _
      isplitr
      · iexact Hp
      ipureintro; rfl
    · have hne : rd.Value'.len ≠ W64 66 := by
        intro h; apply h66
        have : sint.Z rd.Value'.len = 66 := by rw [h]; rfl
        omega
      simp only [decide_eq_false hne, Bool.not_false]
      try wp_auto
      wp_apply (wpBadLen Errorf) $$ [] as %eb %Heb
      · iexact Henv
      try wp_auto
      iapply HΦ
      imodintro
      simp only [OptPsOut, hl, dif_neg h66]
      ipureintro; exact Heb

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- The Lean decoder of a closee's hybrid set: 66 bytes of partial
signature, then a SHRINCS signature to the end. -/
theorem hce_decode (bs : List UInt8) :
    _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.HybridCloseeSig) bs =
      if h : bs.length < 66 then none else
        (_root_.PqChain.Wire.ShrincsSig.decodeBare (bs.drop 66)).map
          (⟨bs.take 66, by simp; omega⟩, ·) := by
  show _root_.PqChain.Wire.decodeThen bs = _
  unfold _root_.PqChain.Wire.decodeThen
  split_ifs with h
  · rw [codec_decode_short 66 BtcLean.Serialize.Bytes.encode_length bs h]
  · rw [codec_decode_fixed 66 BtcLean.Serialize.Bytes.encode_length bs (by omega)]
    have e : _root_.PqChain.Wire.decodeExact (α := BtcLean.Bytes 66) (bs.take 66) =
        some ⟨bs.take 66, by simp; omega⟩ := by
      have := _root_.PqGoose.Wire.decode_fixed 66 _root_.PqGoose.Wire.enc66 (bs.take 66)
      rw [dif_pos (by simp; omega)] at this
      exact this
    rw [e]
    rfl

/-- What `optHybridCloseeSig` returns, against `Field.lookupOpt`. -/
noncomputable def OptHceOut (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) (p : Loc)
    (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.Field.lookupOpt t _root_.PqChain.Wire.HybridCloseeSig rs with
  | some o => iprop(⌜err = interface.nil⌝ ∗ OptHce p o)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `optHybridCloseeSig` reads an optional field as `Field.lookupOpt` does. -/
theorem wpOptHce (Errorf : ErrorfContract GF) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) :
    {{ (WireEnv ∗ rsl ↦*□ rds ∗ RecsRep rds rs : IProp GF) }}
      (App (App (Val #(functions pqwire.optHybridCloseeSig [])) (Val #rsl)) (Val #t.toBitVec))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); |==> OptHceOut rs t p err }} := by
  wp_start as ⟨#Henv, #Hrs, #Hrep⟩
  wp_auto
  wp_apply (wpLookup rsl rds rs t) $$ [] as %rd %ok Hlk
  · isplitr; iexact Hrs; iexact Hrep
  cases hf : rs.find? (fun r => r.type == t) with
  | none =>
    simp only [LookupOut, hf]
    icases Hlk with %Hok
    subst Hok
    try wp_auto
    iapply HΦ
    simp only [OptHceOut, _root_.PqChain.Wire.Field.lookupOpt, hf, OptHce]
    imodintro
    isplitr <;> ipureintro <;> trivial
  | some q =>
    simp only [LookupOut, hf]
    icases Hlk with ⟨%Hok, #Hv⟩
    obtain ⟨Hok, -⟩ := Hok
    subst Hok
    ihave %Hl := ownSlice_len $$ Hv
    have hl : _root_.PqChain.Wire.Field.lookupOpt t _root_.PqChain.Wire.HybridCloseeSig rs =
        (_root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.HybridCloseeSig)
          q.value.1).map (fun a => some ⟨a⟩) := by
      simp only [_root_.PqChain.Wire.Field.lookupOpt, hf, _root_.PqChain.Wire.Field.ofRecord,
        find_type hf, ite_true, Option.map_map]
      rfl
    try wp_auto
    have hz : sint.Z rd.Value'.len = (q.value.1.length : Int) := by
      have h1 := Hl.1
      have h2 := Hl.2
      simp only [length_ofU8] at h1
      have : (sint.Z rd.Value'.len).toNat = q.value.1.length := by rw [h1]
      omega
    have e66 : sint.Z (W64 66) = 66 := rfl
    by_cases hs : q.value.1.length < 66
    · rw [decide_eq_true (by rw [hz, e66]; omega)]
      try wp_auto
      wp_apply (wpBadLen Errorf) $$ [] as %eb %Heb
      · iexact Henv
      try wp_auto
      iapply HΦ
      imodintro
      simp only [OptHceOut, hl, hce_decode, dif_pos hs, Option.map_none]
      ipureintro; exact Heb
    · rw [decide_eq_false (by rw [hz, e66]; omega)]
      try wp_auto
      ihave %Hwf := ownSlice_wf $$ Hv
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [e66, hz]; omega, Hwf.2⟩)]
      ihave #Hsf := suffix_nat (GF := GF) rd.Value' _ 66 (by norm_num)
        (by simp only [length_ofU8]; omega) $$ Hv
      rw [show (ofU8 q.value.1).drop 66 = ofU8 (q.value.1.drop 66) from (ofU8_drop _ _).symm] at *
      wp_apply (wpNewShrincsSig Errorf _ (q.value.1.drop 66)) $$ [] as %sg %e2 %Hs2
      · isplitr; iexact Henv
        iexact Hsf
      cases hb : _root_.PqChain.Wire.ShrincsSig.decodeBare (q.value.1.drop 66) with
      | none =>
        simp only [hb] at Hs2
        cases e2 with
        | nil => exact absurd rfl Hs2
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        imodintro
        simp only [OptHceOut, hl, hce_decode, dif_neg hs, hb, Option.map_none]
        ipureintro; exact Hs2
      | some sgl =>
        simp only [hb] at Hs2
        obtain ⟨He2, Hsb⟩ := Hs2
        subst He2
        try wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
          rw [e66]; have := Hwf.2; omega⟩)]
        ihave #Hw := window_nat (GF := GF) rd.Value' _ 0 66 (by omega) (by norm_num)
          (by simp only [length_ofU8]; omega) $$ Hv
        rw [show subslice 0 66 (ofU8 q.value.1) = ofU8 (q.value.1.take 66) from by
          simp [subslice, ofU8_take]] at *
        icases (pqwire.HybridCloseeSig.HybridCloseeSig_access_store_PartialSig (GF := GF) «$r0_ptr» _
          (array.mk 66 (ofU8 (q.value.1.take 66)))).access_strict $$ «$r0» with ⟨Hfld, Hclose⟩
        icases array_len _ _ 66 (zeroValDef : GoArray w8 66).arr $$ Hfld with %Hal
        rw [slice_arrayIndexRef_zeroW]
        ihave Hsl := slice_array (GF := GF) _ 66 (zeroValDef : GoArray w8 66) (by omega) $$ Hfld
        wp_apply (wp_slice_copy (V := w8) _ _ _ (ofU8 (q.value.1.take 66)) DFrac.discard) $$ [Hsl]
          as %k ⟨-, Hsl, -⟩
        · isplitl [Hsl]; iexact Hsl
          rw [show ((0 : Nat) : Int) = 0 from rfl, show ((66 : Nat) : Int) = 66 from rfl]
          iexact Hw
        have ec : (ofU8 (q.value.1.take 66)).take (zeroValDef : GoArray w8 66).arr.length ++
            (zeroValDef : GoArray w8 66).arr.drop (ofU8 (q.value.1.take 66)).length =
            ofU8 (q.value.1.take 66) := by
          have : (ofU8 (q.value.1.take 66)).length = 66 := by simp [length_ofU8]; omega
          rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
        rw [ec]
        ihave Hfld := array_of_slice_n (GF := GF) _ 66 (by norm_num) (by norm_num) _ $$ Hsl
        ihave Hr0 := Hclose $$ [Hfld]
        · rw [show ((66 : Nat) : Int) = 66 from rfl]; iexact Hfld
        try wp_auto
        iapply HΦ
        imod (typedPointsto_dfractional «$r0_ptr» _).dfractional_persist (DFrac.own 1) $$ Hr0 with #Hp
        imodintro
        simp only [OptHceOut, hl, hce_decode, dif_neg hs, hb, Option.map_some, OptHce]
        isplitr
        · ipureintro; trivial
        iexists _
        isplitr
        · iexact Hp
        iunfold HceRep
        isplitr
        · ipureintro; rfl
        simp only
        rw [Hsb, decodeBare_val hb]
        iexact Hsf

/-- A Go `ClosingSigTlvs` holds a Lean one: each optional pointer is nil exactly when
the Lean field is absent and otherwise points to a value holding it, and
each nonce array holds the Lean bytes. -/
noncomputable def CsRep (v : pqwire.ClosingSigTlvs) (r : _root_.PqChain.Wire.ClosingSigTlvs) : IProp GF :=
  iprop(OptPs v.CloserNoClosee' r.closerNoClosee ∗
    OptPs v.NoCloserClosee' r.noCloserClosee ∗
    OptPs v.CloserAndClosee' r.closerAndClosee ∗
    ⌜v.NextCloseeNonce'.arr = ofU8 r.nextCloseeNonce.val.1⌝ ∗
    OptHce v.HybridCloserNoClosee' r.hybridCloserNoClosee ∗
    OptHce v.HybridNoCloserClosee' r.hybridNoCloserClosee ∗
    OptHce v.HybridCloserAndClosee' r.hybridCloserAndClosee ∗
    ⌜v.NextCloseeHybridNonce'.arr = ofU8 r.nextCloseeHybridNonce.val.1⌝)

instance CsRep_persistent (v : pqwire.ClosingSigTlvs) (r : _root_.PqChain.Wire.ClosingSigTlvs) : Persistent (CsRep (GF := GF) v r) := by
  unfold CsRep; infer_instance

/-- `(*ClosingSigTlvs).records` returns Go records holding the Lean schema's records
of the set the struct holds. -/
theorem wpCsRecords (m : Loc) (v : pqwire.ClosingSigTlvs) (r : _root_.PqChain.Wire.ClosingSigTlvs) :
    {{ (m ↦□ v ∗ CsRep v r : IProp GF) }}
      (App (Val #(methods pqwire.ClosingSigTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice), RET #rsl;
        ∃ rds, rsl ↦* rds ∗ RecsRep rds (_root_.PqChain.Wire.ClosingSigTlvs.schema.toStream r).1 }} := by
  wp_start as ⟨#Hm, #Hrep⟩
  iunfold CsRep at Hrep
  icases Hrep with ⟨#Ho0, #Ho1, #Ho2, %hx3, #Ho4, #Ho5, #Ho6, %hx7⟩
  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_load_CloserNoClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf0, -⟩
  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_load_NoCloserClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_load_CloserAndClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_load_NextCloseeNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf3, -⟩
  ihave #Hs3 := slice_array_dq (GF := GF) _ 134 v.NextCloseeNonce' DFrac.discard
    (by rw [hx3]; simp [r.nextCloseeNonce.val.2]) $$ Hf3
  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_load_HybridCloserNoClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf4, -⟩
  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_load_HybridNoCloserClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf5, -⟩
  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_load_HybridCloserAndClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf6, -⟩
  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_load_NextCloseeHybridNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf7, -⟩
  ihave #Hs7 := slice_array_dq (GF := GF) _ 134 v.NextCloseeHybridNonce' DFrac.discard
    (by rw [hx7]; simp [r.nextCloseeHybridNonce.val.2]) $$ Hf7
  ihave HA := accRep_nil (GF := GF)
  try wp_auto
  have ha0 := wpAppendPs (GF := GF) slice.nil ([]) 5 v.CloserNoClosee' r.closerNoClosee
  rw [show UInt64.toBitVec 5 = W64 5 from rfl] at ha0
  rw [show (slice.nil : GoSlice) = zero_val GoSlice from rfl] at ha0
  wp_apply ha0 $$ [HA] as %sl0 HA
  · isplitl [HA]; iexact HA; iexact Ho0
  try wp_auto
  have ha1 := wpAppendPs (GF := GF) sl0 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee) 6 v.NoCloserClosee' r.noCloserClosee
  rw [show UInt64.toBitVec 6 = W64 6 from rfl] at ha1
  wp_apply ha1 $$ [HA] as %sl1 HA
  · isplitl [HA]; iexact HA; iexact Ho1
  try wp_auto
  have ha2 := wpAppendPs (GF := GF) sl1 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee) 7 v.CloserAndClosee' r.closerAndClosee
  rw [show UInt64.toBitVec 7 = W64 7 from rfl] at ha2
  wp_apply ha2 $$ [HA] as %sl2 HA
  · isplitl [HA]; iexact HA; iexact Ho2
  try wp_auto
  rw [slice_arrayIndexRef_zeroW]
  wp_apply wpRec
  try wp_auto
  wp_apply wp_slice_literal (V := pqwire.Record)
  isplitr
  · ipureintro; rfl
  iintro %single3 ⟨Hsingle3, -⟩
  iunfold AccRep at HA
  icases HA with ⟨%rdsA3, HrsA3, HcapA3, #HrepA3⟩
  try wp_auto
  wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rdsA3 _ _
    (DFrac.own 1) $$ [HrsA3 HcapA3 Hsingle3] as %sl3 ⟨Hg3, Hc3, -⟩
  · isplitl [HrsA3]
    · iexact HrsA3
    isplitl [HcapA3]
    · iexact HcapA3
    iexact Hsingle3
  ihave HA : AccRep (GF := GF) sl3 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ [r.nextCloseeNonce.toRecord]) $$ [Hg3 Hc3]
  · iunfold AccRep
    iexists _
    isplitl [Hg3]
    · iexact Hg3
    isplitl [Hc3]
    · iexact Hc3
    iapply (RecsRep_snoc rdsA3 _ _ _ rfl)
    isplitr
    · iexact HrepA3
    simp only [_root_.PqChain.Wire.Field.toRecord, _root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextCloseeNonce.val) = v.NextCloseeNonce'.arr from by
      rw [hx3]; rfl]
    iexact Hs3
  try wp_auto
  have ha4 := wpAppendHce (GF := GF) sl3 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ [r.nextCloseeNonce.toRecord]) 45 v.HybridCloserNoClosee' r.hybridCloserNoClosee
  rw [show UInt64.toBitVec 45 = W64 45 from rfl] at ha4
  wp_apply ha4 $$ [HA] as %sl4 HA
  · isplitl [HA]; iexact HA; iexact Ho4
  try wp_auto
  have ha5 := wpAppendHce (GF := GF) sl4 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ [r.nextCloseeNonce.toRecord] ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserNoClosee) 46 v.HybridNoCloserClosee' r.hybridNoCloserClosee
  rw [show UInt64.toBitVec 46 = W64 46 from rfl] at ha5
  wp_apply ha5 $$ [HA] as %sl5 HA
  · isplitl [HA]; iexact HA; iexact Ho5
  try wp_auto
  have ha6 := wpAppendHce (GF := GF) sl5 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ [r.nextCloseeNonce.toRecord] ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridNoCloserClosee) 47 v.HybridCloserAndClosee' r.hybridCloserAndClosee
  rw [show UInt64.toBitVec 47 = W64 47 from rfl] at ha6
  wp_apply ha6 $$ [HA] as %sl6 HA
  · isplitl [HA]; iexact HA; iexact Ho6
  try wp_auto
  rw [slice_arrayIndexRef_zeroW]
  wp_apply wpRec
  try wp_auto
  wp_apply wp_slice_literal (V := pqwire.Record)
  isplitr
  · ipureintro; rfl
  iintro %single7 ⟨Hsingle7, -⟩
  iunfold AccRep at HA
  icases HA with ⟨%rdsA7, HrsA7, HcapA7, #HrepA7⟩
  try wp_auto
  wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rdsA7 _ _
    (DFrac.own 1) $$ [HrsA7 HcapA7 Hsingle7] as %sl7 ⟨Hg7, Hc7, -⟩
  · isplitl [HrsA7]
    · iexact HrsA7
    isplitl [HcapA7]
    · iexact HcapA7
    iexact Hsingle7
  ihave HA : AccRep (GF := GF) sl7 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ [r.nextCloseeNonce.toRecord] ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridNoCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserAndClosee ++ [r.nextCloseeHybridNonce.toRecord]) $$ [Hg7 Hc7]
  · iunfold AccRep
    iexists _
    isplitl [Hg7]
    · iexact Hg7
    isplitl [Hc7]
    · iexact Hc7
    iapply (RecsRep_snoc rdsA7 _ _ _ rfl)
    isplitr
    · iexact HrepA7
    simp only [_root_.PqChain.Wire.Field.toRecord, _root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextCloseeHybridNonce.val) = v.NextCloseeHybridNonce'.arr from by
      rw [hx7]; rfl]
    iexact Hs7
  iunfold AccRep at HA
  icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
  try wp_auto
  iapply HΦ
  iexists rds
  isplitl [Hrs]
  · iexact Hrs
  simp only [List.nil_append] at *
  rw [show (_root_.PqChain.Wire.ClosingSigTlvs.schema.toStream r).1 = _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ [r.nextCloseeNonce.toRecord] ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridNoCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserAndClosee ++ [r.nextCloseeHybridNonce.toRecord] from rfl]
  iexact Hrecs

/-- `(*ClosingSigTlvs).Encode` returns the bytes of `PqChain.Wire`'s encoding of the
set the struct holds. -/
theorem wpCsEncode (m : Loc) (v : pqwire.ClosingSigTlvs) (r : _root_.PqChain.Wire.ClosingSigTlvs) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v ∗ CsRep v r : IProp GF) }}
      (App (Val (m @!! pqwire.ClosingSigTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.ClosingSigTlvs.schema.encode r) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm, #Hrep⟩
  wp_auto
  wp_apply (wpCsRecords m v r) $$ [] as %rsl ⟨%rds, Hrs, #Hre⟩
  · isplitr; iexact Hm; iexact Hrep
  imod ownSlice_persist $$ Hrs with #Hrs
  try wp_auto
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hre
  try wp_auto
  iapply HΦ
  iframe

/-- What a decoded `ClosingSigTlvs` gives back: read access to a struct that holds
the Lean set. -/
noncomputable def CsQ (m : Loc) (r : _root_.PqChain.Wire.ClosingSigTlvs) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ CsRep v r)

/-- `(*ClosingSigTlvs).fromRecords` reads the set as `PqChain.Wire`'s schema reads it
from the same records, and returns the records of what it read. -/
theorem wpCsFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (m : Loc) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ ∃ v0 : pqwire.ClosingSigTlvs, m ↦ v0) ∗ rsl ↦*□ rds ∗ RecsRep rds rs :
        IProp GF) }}
      (App (Val #(methods pqwire.ClosingSigTlvs.ty.PointerType go!"fromRecords" #m)) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut _root_.PqChain.Wire.ClosingSigTlvs.schema (CsQ m) rs enc err }} := by
  wp_start as ⟨⟨#Henv, %v0, Hm⟩, #Hrs, #Hrep⟩
  try wp_auto
  have hx0 := wpOptPs Errorf rsl rds rs 5
  rw [show UInt64.toBitVec 5 = W64 5 from rfl] at hx0
  wp_apply hx0 $$ [] as %p0 %e0 Hx0
  · isplitr; iexact Henv
    isplitr; iexact Hrs; iexact Hrep
  imod Hx0 with Hx0
  cases hq0 : _root_.PqChain.Wire.Field.lookupOpt 5 _root_.PqChain.Wire.PartialSig rs with
  | none =>
    simp only [OptPsOut, hq0]
    icases Hx0 with %He0
    cases e0 with
    | nil => exact absurd rfl He0
    | ok ie => ?_
    try wp_auto
    iapply HΦ
    have hn : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0]
      try rfl
    simp only [ReadOut, hn]
    ipureintro; exact He0
  | some o0 =>
    simp only [OptPsOut, hq0]
    icases Hx0 with ⟨%He0, #Ho0⟩
    subst He0
    try wp_auto
    have hx1 := wpOptPs Errorf rsl rds rs 6
    rw [show UInt64.toBitVec 6 = W64 6 from rfl] at hx1
    wp_apply hx1 $$ [] as %p1 %e1 Hx1
    · isplitr; iexact Henv
      isplitr; iexact Hrs; iexact Hrep
    imod Hx1 with Hx1
    cases hq1 : _root_.PqChain.Wire.Field.lookupOpt 6 _root_.PqChain.Wire.PartialSig rs with
    | none =>
      simp only [OptPsOut, hq1]
      icases Hx1 with %He1
      cases e1 with
      | nil => exact absurd rfl He1
      | ok ie => ?_
      try wp_auto
      iapply HΦ
      have hn : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0, hq1]
        try rfl
      simp only [ReadOut, hn]
      ipureintro; exact He1
    | some o1 =>
      simp only [OptPsOut, hq1]
      icases Hx1 with ⟨%He1, #Ho1⟩
      subst He1
      try wp_auto
      have hx2 := wpOptPs Errorf rsl rds rs 7
      rw [show UInt64.toBitVec 7 = W64 7 from rfl] at hx2
      wp_apply hx2 $$ [] as %p2 %e2 Hx2
      · isplitr; iexact Henv
        isplitr; iexact Hrs; iexact Hrep
      imod Hx2 with Hx2
      cases hq2 : _root_.PqChain.Wire.Field.lookupOpt 7 _root_.PqChain.Wire.PartialSig rs with
      | none =>
        simp only [OptPsOut, hq2]
        icases Hx2 with %He2
        cases e2 with
        | nil => exact absurd rfl He2
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        have hn : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = none := by
          simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0, hq1, hq2]
          try rfl
        simp only [ReadOut, hn]
        ipureintro; exact He2
      | some o2 =>
        simp only [OptPsOut, hq2]
        icases Hx2 with ⟨%He2, #Ho2⟩
        subst He2
        try wp_auto
        have hrf3 := wpRequiredFixed Errorf Sprintf rsl rds rs 22 134 (by norm_num)
        rw [show UInt64.toBitVec 22 = W64 22 from rfl, show ((134 : Nat) : Int) = 134 from rfl] at hrf3
        wp_apply hrf3 $$ [] as %s3 %e3 Hfx3
        · isplitr; iexact Henv
          isplitr; iexact Hrs; iexact Hrep
        cases hl3 : _root_.PqGoose.Wire.fixedLookup rs 22 134 with
        | none =>
          simp only [FixedOut, hl3]
          icases Hfx3 with %He3
          cases e3 with
          | nil => exact absurd rfl He3
          | ok ie => ?_
          try wp_auto
          iapply HΦ
          have hq3 := _root_.PqGoose.Wire.lookup_fixed_none 22 134 _root_.PqGoose.Wire.enc134 rs hl3
          have hn : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = none := by
            simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0, hq1, hq2, hq3]
            try rfl
          simp only [ReadOut, hn]
          ipureintro; exact He3
        | some b3 =>
          simp only [FixedOut, hl3]
          icases Hfx3 with ⟨%He3, #Hv3⟩
          subst He3
          obtain ⟨hb3, hq3⟩ :=
            _root_.PqGoose.Wire.lookup_fixed_some 22 134 _root_.PqGoose.Wire.enc134 rs b3 hl3
          try wp_auto
          icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_store_NextCloseeNonce (GF := GF) m _
            (array.mk 134 (ofU8 b3))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
          icases array_len _ _ 134 v0.NextCloseeNonce'.arr $$ Hfld with %Hal3
          rw [slice_arrayIndexRef_zeroW]
          ihave Hsl := slice_array (GF := GF) _ 134 v0.NextCloseeNonce' (by omega) $$ Hfld
          wp_apply (wp_slice_copy (V := w8) _ _ s3 (ofU8 b3) DFrac.discard) $$ [Hsl] as %k3 ⟨-, Hsl, -⟩
          · isplitl [Hsl]; iexact Hsl; iexact Hv3
          have ec3 : (ofU8 b3).take v0.NextCloseeNonce'.arr.length ++
              v0.NextCloseeNonce'.arr.drop (ofU8 b3).length = ofU8 b3 := by
            have : (ofU8 b3).length = 134 := by simp [hb3]
            rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
          rw [ec3]
          ihave Hfld := array_of_slice_n (GF := GF) _ 134 (by norm_num) (by norm_num) _ $$ Hsl
          ihave Hm := Hclose $$ [Hfld]
          · rw [show ((134 : Nat) : Int) = 134 from rfl]; iexact Hfld
          try wp_auto
          have hx4 := wpOptHce Errorf rsl rds rs 45
          rw [show UInt64.toBitVec 45 = W64 45 from rfl] at hx4
          wp_apply hx4 $$ [] as %p4 %e4 Hx4
          · isplitr; iexact Henv
            isplitr; iexact Hrs; iexact Hrep
          imod Hx4 with Hx4
          cases hq4 : _root_.PqChain.Wire.Field.lookupOpt 45 _root_.PqChain.Wire.HybridCloseeSig rs with
          | none =>
            simp only [OptHceOut, hq4]
            icases Hx4 with %He4
            cases e4 with
            | nil => exact absurd rfl He4
            | ok ie => ?_
            try wp_auto
            iapply HΦ
            have hn : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = none := by
              simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0, hq1, hq2, hq3, hq4]
              try rfl
            simp only [ReadOut, hn]
            ipureintro; exact He4
          | some o4 =>
            simp only [OptHceOut, hq4]
            icases Hx4 with ⟨%He4, #Ho4⟩
            subst He4
            try wp_auto
            have hx5 := wpOptHce Errorf rsl rds rs 46
            rw [show UInt64.toBitVec 46 = W64 46 from rfl] at hx5
            wp_apply hx5 $$ [] as %p5 %e5 Hx5
            · isplitr; iexact Henv
              isplitr; iexact Hrs; iexact Hrep
            imod Hx5 with Hx5
            cases hq5 : _root_.PqChain.Wire.Field.lookupOpt 46 _root_.PqChain.Wire.HybridCloseeSig rs with
            | none =>
              simp only [OptHceOut, hq5]
              icases Hx5 with %He5
              cases e5 with
              | nil => exact absurd rfl He5
              | ok ie => ?_
              try wp_auto
              iapply HΦ
              have hn : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = none := by
                simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0, hq1, hq2, hq3, hq4, hq5]
                try rfl
              simp only [ReadOut, hn]
              ipureintro; exact He5
            | some o5 =>
              simp only [OptHceOut, hq5]
              icases Hx5 with ⟨%He5, #Ho5⟩
              subst He5
              try wp_auto
              have hx6 := wpOptHce Errorf rsl rds rs 47
              rw [show UInt64.toBitVec 47 = W64 47 from rfl] at hx6
              wp_apply hx6 $$ [] as %p6 %e6 Hx6
              · isplitr; iexact Henv
                isplitr; iexact Hrs; iexact Hrep
              imod Hx6 with Hx6
              cases hq6 : _root_.PqChain.Wire.Field.lookupOpt 47 _root_.PqChain.Wire.HybridCloseeSig rs with
              | none =>
                simp only [OptHceOut, hq6]
                icases Hx6 with %He6
                cases e6 with
                | nil => exact absurd rfl He6
                | ok ie => ?_
                try wp_auto
                iapply HΦ
                have hn : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = none := by
                  simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0, hq1, hq2, hq3, hq4, hq5, hq6]
                  try rfl
                simp only [ReadOut, hn]
                ipureintro; exact He6
              | some o6 =>
                simp only [OptHceOut, hq6]
                icases Hx6 with ⟨%He6, #Ho6⟩
                subst He6
                try wp_auto
                have hrf7 := wpRequiredFixed Errorf Sprintf rsl rds rs 62 134 (by norm_num)
                rw [show UInt64.toBitVec 62 = W64 62 from rfl, show ((134 : Nat) : Int) = 134 from rfl] at hrf7
                wp_apply hrf7 $$ [] as %s7 %e7 Hfx7
                · isplitr; iexact Henv
                  isplitr; iexact Hrs; iexact Hrep
                cases hl7 : _root_.PqGoose.Wire.fixedLookup rs 62 134 with
                | none =>
                  simp only [FixedOut, hl7]
                  icases Hfx7 with %He7
                  cases e7 with
                  | nil => exact absurd rfl He7
                  | ok ie => ?_
                  try wp_auto
                  iapply HΦ
                  have hq7 := _root_.PqGoose.Wire.lookup_fixed_none 62 134 _root_.PqGoose.Wire.enc134 rs hl7
                  have hn : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = none := by
                    simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]
                    try rfl
                  simp only [ReadOut, hn]
                  ipureintro; exact He7
                | some b7 =>
                  simp only [FixedOut, hl7]
                  icases Hfx7 with ⟨%He7, #Hv7⟩
                  subst He7
                  obtain ⟨hb7, hq7⟩ :=
                    _root_.PqGoose.Wire.lookup_fixed_some 62 134 _root_.PqGoose.Wire.enc134 rs b7 hl7
                  try wp_auto
                  icases (pqwire.ClosingSigTlvs.ClosingSigTlvs_access_store_NextCloseeHybridNonce (GF := GF) m _
                    (array.mk 134 (ofU8 b7))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
                  icases array_len _ _ 134 v0.NextCloseeHybridNonce'.arr $$ Hfld with %Hal7
                  rw [slice_arrayIndexRef_zeroW]
                  ihave Hsl := slice_array (GF := GF) _ 134 v0.NextCloseeHybridNonce' (by omega) $$ Hfld
                  wp_apply (wp_slice_copy (V := w8) _ _ s7 (ofU8 b7) DFrac.discard) $$ [Hsl] as %k7 ⟨-, Hsl, -⟩
                  · isplitl [Hsl]; iexact Hsl; iexact Hv7
                  have ec7 : (ofU8 b7).take v0.NextCloseeHybridNonce'.arr.length ++
                      v0.NextCloseeHybridNonce'.arr.drop (ofU8 b7).length = ofU8 b7 := by
                    have : (ofU8 b7).length = 134 := by simp [hb7]
                    rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
                  rw [ec7]
                  ihave Hfld := array_of_slice_n (GF := GF) _ 134 (by norm_num) (by norm_num) _ $$ Hsl
                  ihave Hm := Hclose $$ [Hfld]
                  · rw [show ((134 : Nat) : Int) = 134 from rfl]; iexact Hfld
                  try wp_auto
                  imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
                  try wp_auto
                  let r : _root_.PqChain.Wire.ClosingSigTlvs := ⟨o0, o1, o2, ⟨⟨b3, hb3⟩⟩, o4, o5, o6, ⟨⟨b7, hb7⟩⟩⟩
                  have hs : _root_.PqChain.Wire.ClosingSigTlvs.schema.ofRecords rs = some r := by
                    simp only [_root_.PqChain.Wire.ClosingSigTlvs.schema, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]
                    rfl
                  iapply wp_fupd
                  wp_apply (wpCsRecords m _ r) $$ [] as %enc ⟨%eds, Henc, #Herep⟩
                  · isplitr; iexact Hm
                    iunfold CsRep
                    isplitr; iexact Ho0
                    isplitr; iexact Ho1
                    isplitr; iexact Ho2
                    isplitr
                    · ipureintro; rfl
                    isplitr; iexact Ho4
                    isplitr; iexact Ho5
                    isplitr; iexact Ho6
                    ipureintro; rfl
                  try wp_auto
                  imod ownSlice_persist $$ Henc with #Henc
                  imodintro
                  iapply HΦ
                  simp only [ReadOut, hs]
                  isplitr
                  · ipureintro; trivial
                  isplitr
                  · iexists eds
                    isplitr; iexact Henc
                    rw [show _root_.PqChain.Wire.ClosingSigTlvs.records r = (_root_.PqChain.Wire.ClosingSigTlvs.schema.toStream r).1 from rfl]
                    iexact Herep
                  iunfold CsQ
                  iexists _
                  isplitr
                  · iexact Hm
                  iunfold CsRep
                  isplitr; iexact Ho0
                  isplitr; iexact Ho1
                  isplitr; iexact Ho2
                  isplitr
                  · ipureintro; rfl
                  isplitr; iexact Ho4
                  isplitr; iexact Ho5
                  isplitr; iexact Ho6
                  ipureintro; rfl

/-- The package variable `closingSigKnown` holds the schema's known types. -/
noncomputable def CsKnownVar : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.closingSigKnown ↦□ ksl ∗
    ksl ↦*□ _root_.PqChain.Wire.ClosingSigTlvs.schema.known.map UInt64.toBitVec)

instance CsKnownVar_persistent : Persistent (CsKnownVar (GF := GF)) := by
  unfold CsKnownVar; infer_instance

/-- `decodeClosingSigTlvs(b, lenient)` is `PqChain.Wire`'s strict or lenient decoder of the
set, as `lenient` says. -/
theorem wpCsDecodeBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ CsKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeClosingSigTlvs [])) (Val #b)) (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeOut _root_.PqChain.Wire.ClosingSigTlvs.schema lenient (CsQ mp) bs err }} := by
  wp_start as ⟨#Henv, Hknown, #Hb⟩
  iunfold CsKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  wp_auto
  wp_apply (wpDecodeWith Errorf _root_.PqChain.Wire.ClosingSigTlvs.schema
    iprop(WireEnv ∗ ∃ v0 : pqwire.ClosingSigTlvs, «$r0_ptr» ↦ v0) (CsQ «$r0_ptr»)
    b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      iapply (wpCsFromRecords Errorf Sprintf «$r0_ptr» rsl rds rs)
    isplitr; iexact Henv
    iexists _; iexact «$r0»
  unfold DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy _root_.PqChain.Wire.ClosingSigTlvs.schema lenient (toU8 bs) with
  | none =>
    simp only [hd]
    icases Hout with %He
    cases err with
    | nil => exact absurd rfl He
    | ok ie => ?_
    wp_auto
    iapply HΦ
    ipureintro; exact He
  | some r =>
    simp only [hd]
    icases Hout with ⟨%He, HQ⟩
    subst He
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; trivial
    iexact HQ

/-- `DecodeClosingSigTlvs(b)` is `PqChain.Wire`'s strict decoder of the set: it returns the
nil error and a struct holding the decoded set when `ClosingSigTlvs.schema.decode`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeClosingSigTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ CsKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeClosingSigTlvs [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (CsQ mp) (_root_.PqChain.Wire.ClosingSigTlvs.schema.decode (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpCsDecodeBy Errorf Sprintf b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeClosingSigTlvsLenient(b)` is `PqChain.Wire`'s lenient decoder of the set: it returns the
nil error and a struct holding the decoded set when `ClosingSigTlvs.schema.decodeLenient`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeClosingSigTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ CsKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeClosingSigTlvsLenient [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (CsQ mp) (_root_.PqChain.Wire.ClosingSigTlvs.schema.decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpCsDecodeBy Errorf Sprintf b bs true) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

end

end PqGoose
end Perennial
