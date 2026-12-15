import PqGoose.Wire.FundingCreated
import PqGoose.Wire.Lists
/-!
  # Optional records and the closing sets' value codecs

  The pieces `closing_complete` and `closing_sig` share: a record list being
  built (`AccRep`), the helpers that append an optional field's record, and
  the codecs of the hybrid closer and closee sets.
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

/-- Records extended by one record holding the next Lean record. -/
theorem RecsRep_snoc (rds : List pqwire.Record) (L : List _root_.PqChain.Wire.TlvRecord)
    (rd : pqwire.Record) (r : _root_.PqChain.Wire.TlvRecord) (ht : rd.Type' = r.type.toBitVec) :
    (RecsRep rds L ∗ rd.Value' ↦*□ ofU8 r.value.1 : IProp GF) ⊢ RecsRep (rds ++ [rd]) (L ++ [r]) := by
  iintro ⟨Hr, #Hv⟩
  iunfold RecsRep at Hr
  icases Hr with ⟨%Htys, #Hvals⟩
  iunfold RecsRep
  isplitr
  · ipureintro; simp [Htys, ht]
  have hlen : rds.length = L.length := by simpa using congrArg List.length Htys
  rw [List.zip_append hlen, List.zip_cons_cons, List.zip_nil_left]
  iapply BigSepL.bigSepL_snoc.2
  isplitr
  · iexact Hvals
  · iexact Hv

/-- A record list being built: owned Go records holding the Lean records `L`. -/
noncomputable def AccRep (sl : GoSlice) (L : List _root_.PqChain.Wire.TlvRecord) : IProp GF :=
  iprop(∃ rds, sl ↦* rds ∗ ownSliceCap pqwire.Record sl (DFrac.own 1) ∗ RecsRep rds L)

/-- The nil slice holds no records. -/
theorem accRep_nil : ⊢ (AccRep slice.nil [] : IProp GF) := by
  iunfold AccRep
  ihave Hnil := ownSlice_nil (V := pqwire.Record) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := pqwire.Record) (GF := GF)
  iexists []
  isplitl [Hnil]
  · iexact Hnil
  isplitl [Hcap]
  · iexact Hcap
  iunfold RecsRep
  isplitr
  · ipureintro; rfl
  simp only [List.zip_nil_left]
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- An optional partial signature with nonce: a nil pointer for an absent
field, and otherwise read access to a struct holding the Lean value. -/
noncomputable def OptPswn {t : UInt64} (p : Loc)
    (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.PartialSigWithNonce)) : IProp GF :=
  match o with
  | none => iprop(⌜p = Loc.null⌝)
  | some f => iprop(∃ v, p ↦□ v ∗ ⌜PswnRep v f.val⌝)

/-- `appendPartialSigWithNonce` appends the optional field's record. -/
theorem wpAppendPswn (sl : GoSlice) (L : List _root_.PqChain.Wire.TlvRecord) (t : UInt64)
    (p : Loc) (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.PartialSigWithNonce)) :
    {{ (AccRep sl L ∗ OptPswn p o : IProp GF) }}
      (App (App (App (Val #(functions pqwire.appendPartialSigWithNonce [])) (Val #sl))
        (Val #t.toBitVec)) (Val #p))
    {{ (sl' : GoSlice), RET #sl'; AccRep sl' (L ++ _root_.PqChain.Wire.Field.recordOpt o) }} := by
  wp_start as ⟨HA, Ho⟩
  wp_auto
  cases o with
  | none =>
    simp only [OptPswn]
    icases Ho with %hp
    subst hp
    try wp_auto
    iapply HΦ
    simp only [_root_.PqChain.Wire.Field.recordOpt, List.append_nil]
    iexact HA
  | some f =>
    simp only [OptPswn]
    icases Ho with ⟨%v, #Hp, %hv⟩
    ihave %hp := typedPointsto_not_null (GF := GF) p v DFrac.discard $$ Hp
    rw [decide_eq_false hp]
    try wp_auto
    wp_apply (wpPswnEncodePtr p v f.val hv) $$ [] as %o ⟨Ho, -⟩
    · iexact Hp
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

/-- A Go `HybridCloserSig` holds a Lean one: the partial signature with
nonce, and read access to the SHRINCS signature's bytes. -/
noncomputable def HcRep (g : pqwire.HybridCloserSig) (p : _root_.PqChain.Wire.HybridCloserSig) :
    IProp GF :=
  iprop(⌜PswnRep g.PartialSig' p.1⌝ ∗ g.Shrincs'.b' ↦*□ ofU8 p.2.1)

instance HcRep_persistent (g : pqwire.HybridCloserSig) (p : _root_.PqChain.Wire.HybridCloserSig) :
    Persistent (HcRep (GF := GF) g p) := by
  unfold HcRep; infer_instance

/-- `HybridCloserSig.encode` returns the bytes of the Lean set's whole-value
encoding. -/
theorem wpHcEncode (g : pqwire.HybridCloserSig) (p : _root_.PqChain.Wire.HybridCloserSig) :
    {{ (HcRep g p : IProp GF) }}
      (App (Val #(methods pqwire.HybridCloserSig.ty go!"encode" #g)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.WholeCodec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as #Hr
  iunfold HcRep at Hr
  icases Hr with ⟨%hp, #Hb⟩
  wp_auto
  imod (typedPointsto_dfractional h_ptr _).dfractional_persist (DFrac.own 1) $$ h with #Hh
  icases (pqwire.HybridCloserSig.HybridCloserSig_access_load_PartialSig (GF := GF) h_ptr g
    DFrac.discard).access_strict $$ Hh with ⟨#Hf0, -⟩
  icases (pqwire.HybridCloserSig.HybridCloserSig_access_load_Shrincs (GF := GF) h_ptr g
    DFrac.discard).access_strict $$ Hh with ⟨#Hf1, -⟩
  icases (pqwire.ShrincsSig.ShrincsSig_access_load_b (GF := GF) _ g.Shrincs'
    DFrac.discard).access_strict $$ Hf1 with ⟨#Hb1, -⟩
  wp_apply (wpPswnEncodePtr _ g.PartialSig' p.1 hp) $$ [] as %o ⟨Ho, Hoc⟩
  · iexact Hf0
  try wp_auto
  wp_apply (wp_slice_append_dfrac (V := w8) (t := go.byte) o _ (DFrac.own 1) _ _ DFrac.discard)
    $$ [Ho Hoc] as %s3 ⟨Hs3, Hcap3, -⟩
  · iframe
    isplitr
    · iexact Hb
    ipureintro; exact DFrac.valid_own_one
  try wp_auto
  iapply HΦ
  rw [show ofU8 (_root_.PqChain.Wire.WholeCodec.encode p) =
    ofU8 (BtcLean.Serialize.Codec.encode p.1) ++ ofU8 p.2.1 from by
      simp [ofU8, _root_.PqChain.Wire.WholeCodec.encode]]
  iframe

/-- `HybridCloserSig.encode`, called through a pointer, returns the bytes of
the Lean set's whole-value encoding. -/
theorem wpHcEncodePtr (h : Loc) (g : pqwire.HybridCloserSig)
    (p : _root_.PqChain.Wire.HybridCloserSig) :
    {{ (h ↦□ g ∗ HcRep g p : IProp GF) }}
      (App (Val #(methods pqwire.HybridCloserSig.ty.PointerType go!"encode" #h)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.WholeCodec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as ⟨#Hh, #Hr⟩
  wp_auto
  wp_apply (wpHcEncode g p) $$ [] as %out ⟨Hout, Hcap⟩
  · iexact Hr
  iapply HΦ
  iframe

/-- An optional hybrid closer set: a nil pointer for an absent field, and
otherwise read access to a struct holding the Lean value. -/
noncomputable def OptHc {t : UInt64} (p : Loc)
    (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.HybridCloserSig)) : IProp GF :=
  match o with
  | none => iprop(⌜p = Loc.null⌝)
  | some f => iprop(∃ v, p ↦□ v ∗ HcRep v f.val)

/-- `appendHybridCloserSig` appends the optional field's record. -/
theorem wpAppendHc (sl : GoSlice) (L : List _root_.PqChain.Wire.TlvRecord) (t : UInt64)
    (p : Loc) (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.HybridCloserSig)) :
    {{ (AccRep sl L ∗ OptHc p o : IProp GF) }}
      (App (App (App (Val #(functions pqwire.appendHybridCloserSig [])) (Val #sl))
        (Val #t.toBitVec)) (Val #p))
    {{ (sl' : GoSlice), RET #sl'; AccRep sl' (L ++ _root_.PqChain.Wire.Field.recordOpt o) }} := by
  wp_start as ⟨HA, Ho⟩
  wp_auto
  cases o with
  | none =>
    simp only [OptHc]
    icases Ho with %hp
    subst hp
    try wp_auto
    iapply HΦ
    simp only [_root_.PqChain.Wire.Field.recordOpt, List.append_nil]
    iexact HA
  | some f =>
    simp only [OptHc]
    icases Ho with ⟨%v, #Hp, #hv⟩
    ihave %hp := typedPointsto_not_null (GF := GF) p v DFrac.discard $$ Hp
    rw [decide_eq_false hp]
    try wp_auto
    wp_apply (wpHcEncodePtr p v f.val) $$ [] as %o ⟨Ho, -⟩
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
/-- The record `find?` returns has the type it looked for. -/
theorem find_type {rs : List _root_.PqChain.Wire.TlvRecord} {t : UInt64}
    {q : _root_.PqChain.Wire.TlvRecord} (h : rs.find? (fun r => r.type == t) = some q) :
    q.type = t := by
  have := List.find?_some h; simpa using this

/-- What `optPartialSigWithNonce` returns, against `Field.lookupOpt`. -/
noncomputable def OptPswnOut (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) (p : Loc)
    (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.Field.lookupOpt t _root_.PqChain.Wire.PartialSigWithNonce rs with
  | some o => iprop(⌜err = interface.nil⌝ ∗ OptPswn p o)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `optPartialSigWithNonce` reads an optional field as `Field.lookupOpt`
does. -/
theorem wpOptPswn (Errorf : ErrorfContract GF) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) :
    {{ (WireEnv ∗ rsl ↦*□ rds ∗ RecsRep rds rs : IProp GF) }}
      (App (App (Val #(functions pqwire.optPartialSigWithNonce [])) (Val #rsl)) (Val #t.toBitVec))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); |==> OptPswnOut rs t p err }} := by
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
    simp only [OptPswnOut, _root_.PqChain.Wire.Field.lookupOpt, hf, OptPswn]
    imodintro
    isplitr <;> ipureintro <;> trivial
  | some q =>
    simp only [LookupOut, hf]
    icases Hlk with ⟨%Hok, #Hv⟩
    obtain ⟨Hok, -⟩ := Hok
    subst Hok
    try wp_auto
    wp_apply (wpPswnDecodeU8 Errorf rd.Value' q.value.1) $$ [] as %pv %e %Hx
    · isplitr; iexact Henv; iexact Hv
    have hl : _root_.PqChain.Wire.Field.lookupOpt t _root_.PqChain.Wire.PartialSigWithNonce rs =
        (_root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.PartialSigWithNonce)
          q.value.1).map (fun a => some ⟨a⟩) := by
      simp only [_root_.PqChain.Wire.Field.lookupOpt, hf, _root_.PqChain.Wire.Field.ofRecord,
        find_type hf, ite_true, Option.map_map]
      rfl
    cases hd : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.PartialSigWithNonce)
        q.value.1 with
    | none =>
      simp only [ValOut, hd] at Hx
      cases e with
      | nil => exact absurd rfl Hx
      | ok ie => ?_
      try wp_auto
      iapply HΦ
      simp only [OptPswnOut, hl, hd, Option.map_none]
      imodintro
      ipureintro; exact Hx
    | some a =>
      simp only [ValOut, hd] at Hx
      obtain ⟨He, Hr⟩ := Hx
      subst He
      try wp_auto
      iapply HΦ
      imod (typedPointsto_dfractional p_ptr _).dfractional_persist (DFrac.own 1) $$ p with #Hp
      imodintro
      simp only [OptPswnOut, hl, hd, Option.map_some, OptPswn]
      isplitr
      · ipureintro; trivial
      iexists pv
      isplitr
      · iexact Hp
      ipureintro; exact Hr

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- A codec whose encodings all have length `n` reads the first `n` bytes. -/
theorem codec_decode_fixed {α : Type} [BtcLean.Serialize.Codec α] (n : Nat)
    (hlen : ∀ a : α, (BtcLean.Serialize.Codec.encode a).length = n) (bs : List UInt8)
    (h : n ≤ bs.length) :
    BtcLean.Serialize.Codec.decode (α := α) bs =
      (_root_.PqChain.Wire.decodeExact (α := α) (bs.take n)).map (·, bs.drop n) := by
  cases hd : BtcLean.Serialize.Codec.decode (α := α) bs with
  | some p =>
    obtain ⟨a, rest⟩ := p
    have hc := BtcLean.Serialize.Codec.decode_canonical bs a rest hd
    have ht : bs.take n = BtcLean.Serialize.Codec.encode a := by
      rw [hc, List.take_append_of_le_length (by rw [hlen]), List.take_of_length_le (by rw [hlen])]
    have hdr : bs.drop n = rest := by
      rw [hc, List.drop_append_of_le_length (by rw [hlen]),
        List.drop_of_length_le (by rw [hlen]), List.nil_append]
    rw [ht, hdr, _root_.PqChain.Wire.decodeExact_encode]
    rfl
  | none =>
    cases hx : _root_.PqChain.Wire.decodeExact (α := α) (bs.take n) with
    | none => rfl
    | some a =>
      exfalso
      unfold _root_.PqChain.Wire.decodeExact at hx
      rcases hb : BtcLean.Serialize.Codec.decode (α := α) (bs.take n) with _ | ⟨b, rest⟩
      · rw [hb] at hx; cases hx
      · rw [hb] at hx
        cases rest with
        | cons _ _ => cases hx
        | nil =>
          have hc := BtcLean.Serialize.Codec.decode_canonical _ _ _ hb
          rw [List.append_nil] at hc
          have : bs = BtcLean.Serialize.Codec.encode b ++ bs.drop n := by
            rw [← hc, List.take_append_drop]
          rw [this, BtcLean.Serialize.Codec.decode_encode] at hd
          cases hd

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- Such a codec rejects an input shorter than `n`. -/
theorem codec_decode_short {α : Type} [BtcLean.Serialize.Codec α] (n : Nat)
    (hlen : ∀ a : α, (BtcLean.Serialize.Codec.encode a).length = n) (bs : List UInt8)
    (h : bs.length < n) : BtcLean.Serialize.Codec.decode (α := α) bs = none := by
  cases hd : BtcLean.Serialize.Codec.decode (α := α) bs with
  | none => rfl
  | some p =>
    have hc := BtcLean.Serialize.Codec.decode_canonical bs p.1 p.2 hd
    have := congrArg List.length hc
    rw [List.length_append, hlen] at this
    omega

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- The Lean decoder of a closer's hybrid set: 200 bytes of partial signature
and nonce, then a SHRINCS signature to the end. -/
theorem hc_decode (bs : List UInt8) :
    _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.HybridCloserSig) bs =
      if bs.length < 200 then none else
        match _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.PartialSigWithNonce)
            (bs.take 200) with
        | none => none
        | some a => (_root_.PqChain.Wire.ShrincsSig.decodeBare (bs.drop 200)).map (a, ·) := by
  show _root_.PqChain.Wire.decodeThen bs = _
  unfold _root_.PqChain.Wire.decodeThen
  split_ifs with h
  · rw [codec_decode_short 200 _root_.PqChain.Wire.PartialSigWithNonce.encode_length bs h]
  · rw [codec_decode_fixed 200 _root_.PqChain.Wire.PartialSigWithNonce.encode_length bs (by omega)]
    have e : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.PartialSigWithNonce)
        (bs.take 200) = _root_.PqChain.Wire.decodeExact (bs.take 200) := rfl
    rw [e]
    cases _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.PartialSigWithNonce) (bs.take 200)
    · rfl
    · rfl

/-- What `optHybridCloserSig` returns, against `Field.lookupOpt`. -/
noncomputable def OptHcOut (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) (p : Loc)
    (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.Field.lookupOpt t _root_.PqChain.Wire.HybridCloserSig rs with
  | some o => iprop(⌜err = interface.nil⌝ ∗ OptHc p o)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `optHybridCloserSig` reads an optional field as `Field.lookupOpt` does. -/
theorem wpOptHc (Errorf : ErrorfContract GF) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) :
    {{ (WireEnv ∗ rsl ↦*□ rds ∗ RecsRep rds rs : IProp GF) }}
      (App (App (Val #(functions pqwire.optHybridCloserSig [])) (Val #rsl)) (Val #t.toBitVec))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); |==> OptHcOut rs t p err }} := by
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
    simp only [OptHcOut, _root_.PqChain.Wire.Field.lookupOpt, hf, OptHc]
    imodintro
    isplitr <;> ipureintro <;> trivial
  | some q =>
    simp only [LookupOut, hf]
    icases Hlk with ⟨%Hok, #Hv⟩
    obtain ⟨Hok, -⟩ := Hok
    subst Hok
    ihave %Hl := ownSlice_len $$ Hv
    have hl : _root_.PqChain.Wire.Field.lookupOpt t _root_.PqChain.Wire.HybridCloserSig rs =
        (_root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.HybridCloserSig)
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
    have e200 : sint.Z (W64 200) = 200 := rfl
    by_cases hs : q.value.1.length < 200
    · rw [decide_eq_true (by rw [hz, e200]; omega)]
      try wp_auto
      wp_apply (wpBadLen Errorf) $$ [] as %eb %Heb
      · iexact Henv
      try wp_auto
      iapply HΦ
      imodintro
      simp only [OptHcOut, hl, hc_decode, if_pos hs, Option.map_none]
      ipureintro; exact Heb
    · rw [decide_eq_false (by rw [hz, e200]; omega)]
      try wp_auto
      ihave %Hwf := ownSlice_wf $$ Hv
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
        rw [e200]; have := Hwf.1; omega⟩)]
      ihave #Hw := window_nat (GF := GF) rd.Value' _ 0 200 (by omega) (by norm_num)
        (by simp only [length_ofU8]; omega) $$ Hv
      rw [show subslice 0 200 (ofU8 q.value.1) = ofU8 (q.value.1.take 200) from by
        simp [subslice, ofU8_take]] at *
      wp_apply (wpPswnDecodeU8 Errorf _ (q.value.1.take 200)) $$ [] as %pv %e %Hx
      · isplitr; iexact Henv
        rw [show ((0 : Nat) : Int) = 0 from rfl, show ((200 : Nat) : Int) = 200 from rfl]
        iexact Hw
      have hdl : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.HybridCloserSig)
          q.value.1 = match _root_.PqChain.Wire.WholeCodec.decode
            (α := _root_.PqChain.Wire.PartialSigWithNonce) (q.value.1.take 200) with
          | none => none
          | some a => (_root_.PqChain.Wire.ShrincsSig.decodeBare (q.value.1.drop 200)).map (a, ·) := by
        rw [hc_decode, if_neg hs]
      cases hd : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.PartialSigWithNonce)
          (q.value.1.take 200) with
      | none =>
        simp only [ValOut, hd] at Hx
        cases e with
        | nil => exact absurd rfl Hx
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        imodintro
        simp only [OptHcOut, hl, hdl, hd, Option.map_none]
        ipureintro; exact Hx
      | some a =>
        simp only [ValOut, hd] at Hx
        obtain ⟨He, Hr⟩ := Hx
        subst He
        try wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [e200, hz]; omega, Hwf.2⟩)]
        ihave #Hsf := suffix_nat (GF := GF) rd.Value' _ 200 (by norm_num)
          (by simp only [length_ofU8]; omega) $$ Hv
        rw [show (ofU8 q.value.1).drop 200 = ofU8 (q.value.1.drop 200) from (ofU8_drop _ _).symm] at *
        wp_apply (wpNewShrincsSig Errorf _ (q.value.1.drop 200)) $$ [] as %sg %e2 %Hs2
        · isplitr; iexact Henv
          rw [show ((200 : Nat) : Int) = 200 from rfl]
          iexact Hsf
        cases hb : _root_.PqChain.Wire.ShrincsSig.decodeBare (q.value.1.drop 200) with
        | none =>
          simp only [hb] at Hs2
          cases e2 with
          | nil => exact absurd rfl Hs2
          | ok ie => ?_
          try wp_auto
          iapply HΦ
          imodintro
          simp only [OptHcOut, hl, hdl, hd, hb, Option.map_none]
          ipureintro; exact Hs2
        | some sgl =>
          simp only [hb] at Hs2
          obtain ⟨He2, Hsb⟩ := Hs2
          subst He2
          try wp_auto
          iapply HΦ
          imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ «$r0» with #Hp
          imodintro
          simp only [OptHcOut, hl, hdl, hd, hb, Option.map_some, OptHc]
          isplitr
          · ipureintro; trivial
          iexists _
          isplitr
          · iexact Hp
          iunfold HcRep
          isplitr
          · ipureintro; exact Hr
          simp only
          rw [Hsb, decodeBare_val hb]
          iexact Hsf

instance OptPswn_persistent {t : UInt64} (p : Loc)
    (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.PartialSigWithNonce)) :
    Persistent (OptPswn (GF := GF) p o) := by
  cases o <;> unfold OptPswn <;> infer_instance

instance OptHc_persistent {t : UInt64} (p : Loc)
    (o : Option (_root_.PqChain.Wire.Field t _root_.PqChain.Wire.HybridCloserSig)) :
    Persistent (OptHc (GF := GF) p o) := by
  cases o <;> unfold OptHc <;> infer_instance

end

end PqGoose
end Perennial
