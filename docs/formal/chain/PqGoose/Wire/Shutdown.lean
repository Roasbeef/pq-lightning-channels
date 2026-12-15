import PqGoose.Wire.Set
import PqChain.Wire.Messages
/-!
  # The `shutdown` TLV set

  `pqwire.ShutdownTlvs` against `PqChain.Wire.ShutdownTlvs`: its encoder
  returns the bytes of the Lean schema's encoding, and its strict and lenient
  decoders return what the Lean schema's decoders return.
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

/-- `slice_array` for any fraction: an array's points-to is a slice's over
the whole array. -/
theorem slice_array_dq (l : Loc) (n : Int) (a : GoArray w8 n) (dq : DFrac)
    (hlen : a.arr.length < 2 ^ 63) :
    (typedPointsto l a dq : IProp GF) ⊢ slice.mk l (W64 n) (W64 n) ↦*{dq} a.arr := by
  obtain ⟨arr⟩ := a
  iintro H
  icases array_len _ _ _ _ $$ H with %Hn
  rw [ownSlice_unseal]; unfold ownSliceDef
  iright
  have : sint.Z (W64 n) = n := by subst Hn; word
  simp only
  rw [this]
  iframe H
  ipureintro; omega

/-- `array_of_slice` for any positive length below `2 ^ 63`: an owned slice
over a whole array is the array's points-to. -/
theorem array_of_slice_n (l : Loc) (n : Nat) (h0 : 0 < n) (hn : n < 2 ^ 63) (vs : List w8) :
    (slice.mk l (W64 n) (W64 n) ↦* vs : IProp GF) ⊢
      typedPointsto (GF := GF) l (array.mk n vs : GoArray w8 n) (DFrac.own 1) := by
  have e : sint.Z (W64 (n : Int)) = (n : Int) := by word
  rw [ownSlice_unseal]; unfold ownSliceDef
  simp only
  rw [e]
  iintro (⟨%h, -⟩ | ⟨H, -⟩)
  · exfalso
    have := congrArg (fun s : GoSlice => s.len) h
    simp only [slice.nil] at this
    have h2 : sint.Z (W64 (n : Int)) = 0 := by rw [this]; rfl
    rw [e] at h2
    omega
  · iexact H

omit [GooseSemantics] [pqwire.Assumptions] in
/-- The slice `l[0:n]` of an `n`-byte array at `l`, as the translation writes
it. -/
theorem slice_arrayIndexRef_zero (l : Loc) (n : w64) :
    slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (n - W64 0) (n - W64 0) =
      slice.mk l n n := by
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
  simp

/-- A Go `ShutdownTlvs` holds a Lean one: each nonce array holds the bytes of
the Lean nonce. -/
def ShutdownRep (v : pqwire.ShutdownTlvs) (r : _root_.PqChain.Wire.ShutdownTlvs) : Prop :=
  v.ShutdownNonce'.arr = ofU8 r.shutdownNonce.val.1 ∧
    v.ShutdownHybridNonce'.arr = ofU8 r.shutdownHybridNonce.val.1

theorem wpShutdownRecords (m : Loc) (v : pqwire.ShutdownTlvs)
    (r : _root_.PqChain.Wire.ShutdownTlvs) (h : ShutdownRep v r) :
    {{ (m ↦□ v : IProp GF) }}
      (App (Val #(methods pqwire.ShutdownTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice), RET #rsl;
        ∃ rds, rsl ↦*□ rds ∗ RecsRep rds (_root_.PqChain.Wire.ShutdownTlvs.schema.toStream r).1 }} := by
  wp_start as #Hm
  try wp_auto
  obtain ⟨h1, h2⟩ := h
  icases (pqwire.ShutdownTlvs.ShutdownTlvs_access_load_ShutdownNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  icases (pqwire.ShutdownTlvs.ShutdownTlvs_access_load_ShutdownHybridNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  ihave #Hs1 := slice_array_dq (GF := GF) _ 134 v.ShutdownNonce' DFrac.discard
    (by rw [h1]; simp [r.shutdownNonce.val.2]) $$ Hf1
  ihave #Hs2 := slice_array_dq (GF := GF) _ 134 v.ShutdownHybridNonce' DFrac.discard
    (by rw [h2]; simp [r.shutdownHybridNonce.val.2]) $$ Hf2
  rw [slice_arrayIndexRef_zero]
  wp_apply wpRec
  try wp_auto
  rw [slice_arrayIndexRef_zero]
  wp_apply wpRec
  try wp_auto
  wp_apply wp_slice_literal (V := pqwire.Record)
  isplitr
  · ipureintro; rfl
  iintro %rsl ⟨Hrsl, -⟩
  imod ownSlice_persist $$ Hrsl with #Hrsl
  try wp_auto
  iapply HΦ
  iexists _
  isplitr
  · iexact Hrsl
  rw [show sint.nat (W64 (0 + 1)) = 1 from rfl]
  simp only [List.set_cons_succ, List.set_cons_zero]
  simp only [RecsRep, _root_.PqChain.Wire.ShutdownTlvs.schema,
    _root_.PqChain.Wire.ShutdownTlvs.records, _root_.PqChain.Wire.Field.toRecord]
  isplitr
  · ipureintro; rfl
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.shutdownNonce.val) = v.ShutdownNonce'.arr
      from by rw [h1]; rfl]
    iexact Hs1
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.shutdownHybridNonce.val) =
      v.ShutdownHybridNonce'.arr from by rw [h2]; rfl]
    iexact Hs2
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- `(*ShutdownTlvs).Encode` returns the bytes of `PqChain.Wire`'s encoding
of the set the struct holds. -/
theorem wpShutdownEncode (m : Loc) (v : pqwire.ShutdownTlvs)
    (r : _root_.PqChain.Wire.ShutdownTlvs) (h : ShutdownRep v r) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v : IProp GF) }}
      (App (Val (m @!! pqwire.ShutdownTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.ShutdownTlvs.schema.encode r) ∗
          ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm⟩
  wp_auto
  wp_apply (wpShutdownRecords m v r h) $$ Hm as %rsl ⟨%rds, #Hrs, #Hrep⟩
  try wp_auto
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hrep
  try wp_auto
  iapply HΦ
  iframe

/-- What a decoded `ShutdownTlvs` gives back: read access to a struct that
holds the Lean set. -/
noncomputable def ShutdownQ (m : Loc) (r : _root_.PqChain.Wire.ShutdownTlvs) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ ⌜ShutdownRep v r⌝)

/-- `(*ShutdownTlvs).fromRecords` reads the set as `PqChain.Wire`'s schema
reads it from the same records, and returns the records of what it read. -/
theorem wpShutdownFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (m : Loc) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ ∃ v0 : pqwire.ShutdownTlvs, m ↦ v0) ∗ rsl ↦*□ rds ∗ RecsRep rds rs :
        IProp GF) }}
      (App (Val #(methods pqwire.ShutdownTlvs.ty.PointerType go!"fromRecords" #m)) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut _root_.PqChain.Wire.ShutdownTlvs.schema (ShutdownQ m) rs enc err }} := by
  wp_start as ⟨⟨#Henv, %v0, Hm⟩, #Hrs, #Hrep⟩
  wp_auto
  have hrf := wpRequiredFixed Errorf Sprintf rsl rds rs 8 134 (by norm_num)
  rw [show UInt64.toBitVec 8 = W64 8 from rfl, show ((134 : Nat) : Int) = 134 from rfl] at hrf
  wp_apply hrf $$ [] as %s1 %e1 Hf1
  · isplitr; iexact Henv
    isplitr; iexact Hrs; iexact Hrep
  cases hl1 : _root_.PqGoose.Wire.fixedLookup rs 8 134 with
  | none =>
    simp only [FixedOut, hl1]
    icases Hf1 with %He1
    cases e1 with
    | nil => exact absurd rfl He1
    | ok ie => ?_
    wp_auto
    iapply HΦ
    have hn : _root_.PqChain.Wire.ShutdownTlvs.schema.ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.ShutdownTlvs.schema]
      rw [_root_.PqGoose.Wire.lookup_fixed_none 8 134 _root_.PqGoose.Wire.enc134 rs hl1]
      rfl
    simp only [ReadOut, hn]
    ipureintro; exact He1
  | some b1 =>
    simp only [FixedOut, hl1]
    icases Hf1 with ⟨%He1, #Hv1⟩
    subst He1
    obtain ⟨hb1, hlk1⟩ := _root_.PqGoose.Wire.lookup_fixed_some 8 134 _root_.PqGoose.Wire.enc134 rs b1 hl1
    wp_auto
    icases (pqwire.ShutdownTlvs.ShutdownTlvs_access_store_ShutdownNonce (GF := GF) m v0
      (array.mk 134 (ofU8 b1))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
    icases array_len _ _ 134 v0.ShutdownNonce'.arr $$ Hfld with %Hal
    rw [slice_arrayIndexRef_zero]
    ihave Hsl := slice_array (GF := GF) _ 134 v0.ShutdownNonce' (by omega) $$ Hfld
    wp_apply (wp_slice_copy (V := w8) _ _ s1 (ofU8 b1) DFrac.discard) $$ [Hsl] as %k ⟨-, Hsl, -⟩
    · isplitl [Hsl]; iexact Hsl; iexact Hv1
    have e1 : (ofU8 b1).take v0.ShutdownNonce'.arr.length ++
        v0.ShutdownNonce'.arr.drop (ofU8 b1).length = ofU8 b1 := by
      have : (ofU8 b1).length = 134 := by simp [hb1]
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
    rw [e1]
    ihave Hfld := array_of_slice_n (GF := GF) _ 134 (by norm_num) (by norm_num) _ $$ Hsl
    ihave Hm := Hclose $$ [Hfld]
    · rw [show ((134 : Nat) : Int) = 134 from rfl]; iexact Hfld
    wp_auto
    have hrf2 := wpRequiredFixed Errorf Sprintf rsl rds rs 48 134 (by norm_num)
    rw [show UInt64.toBitVec 48 = W64 48 from rfl, show ((134 : Nat) : Int) = 134 from rfl] at hrf2
    wp_apply hrf2 $$ [] as %s2 %e2 Hf2
    · isplitr; iexact Henv
      isplitr; iexact Hrs; iexact Hrep
    cases hl2 : _root_.PqGoose.Wire.fixedLookup rs 48 134 with
    | none =>
      simp only [FixedOut, hl2]
      icases Hf2 with %He2
      cases e2 with
      | nil => exact absurd rfl He2
      | ok ie => ?_
      wp_auto
      iapply HΦ
      have hn : _root_.PqChain.Wire.ShutdownTlvs.schema.ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.ShutdownTlvs.schema]
        rw [hlk1, _root_.PqGoose.Wire.lookup_fixed_none 48 134 _root_.PqGoose.Wire.enc134 rs hl2]
        rfl
      simp only [ReadOut, hn]
      ipureintro; exact He2
    | some b2 =>
      simp only [FixedOut, hl2]
      icases Hf2 with ⟨%He2, #Hv2⟩
      subst He2
      obtain ⟨hb2, hlk2⟩ :=
        _root_.PqGoose.Wire.lookup_fixed_some 48 134 _root_.PqGoose.Wire.enc134 rs b2 hl2
      wp_auto
      icases (pqwire.ShutdownTlvs.ShutdownTlvs_access_store_ShutdownHybridNonce (GF := GF) m _
        (array.mk 134 (ofU8 b2))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
      icases array_len _ _ 134 v0.ShutdownHybridNonce'.arr $$ Hfld with %Hal2
      rw [slice_arrayIndexRef_zero]
      ihave Hsl := slice_array (GF := GF) _ 134 v0.ShutdownHybridNonce' (by omega) $$ Hfld
      wp_apply (wp_slice_copy (V := w8) _ _ s2 (ofU8 b2) DFrac.discard) $$ [Hsl] as %k2 ⟨-, Hsl, -⟩
      · isplitl [Hsl]; iexact Hsl; iexact Hv2
      have e2 : (ofU8 b2).take v0.ShutdownHybridNonce'.arr.length ++
          v0.ShutdownHybridNonce'.arr.drop (ofU8 b2).length = ofU8 b2 := by
        have : (ofU8 b2).length = 134 := by simp [hb2]
        rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
      rw [e2]
      ihave Hfld := array_of_slice_n (GF := GF) _ 134 (by norm_num) (by norm_num) _ $$ Hsl
      ihave Hm := Hclose $$ [Hfld]
      · rw [show ((134 : Nat) : Int) = 134 from rfl]; iexact Hfld
      imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
      wp_auto
      let r : _root_.PqChain.Wire.ShutdownTlvs := ⟨⟨⟨b1, hb1⟩⟩, ⟨⟨b2, hb2⟩⟩⟩
      wp_apply (wpShutdownRecords m _ r ⟨rfl, rfl⟩) $$ Hm as %enc ⟨%eds, #Henc, #Herep⟩
      try wp_auto
      iapply HΦ
      have hs : _root_.PqChain.Wire.ShutdownTlvs.schema.ofRecords rs = some r := by
        simp only [_root_.PqChain.Wire.ShutdownTlvs.schema]
        rw [hlk1, hlk2]
        rfl
      simp only [ReadOut, hs]
      isplitr
      · ipureintro; trivial
      isplitr
      · iexists eds
        isplitr; iexact Henc
        first
          | iexact Herep
          | (rw [show _root_.PqChain.Wire.ShutdownTlvs.records r =
                (_root_.PqChain.Wire.ShutdownTlvs.schema.toStream r).1 from rfl]
             iexact Herep)
      iunfold ShutdownQ
      iexists _
      isplitr
      · iexact Hm
      ipureintro
      exact ⟨rfl, rfl⟩

/-- What a `shutdown` decoder returns, against `PqChain.Wire`'s strict or
lenient decoder: on success the nil error and a struct holding the decoded
set, and otherwise a non-nil error. -/
noncomputable def ShutdownDecodeOut (lenient : Bool) (bs : List w8) (mp : Loc)
    (err : GoInterface) : IProp GF :=
  DecodeOut _root_.PqChain.Wire.ShutdownTlvs.schema lenient (ShutdownQ mp) bs err

/-- The package variable `shutdownKnown` holds the schema's known types. -/
noncomputable def ShutdownKnownVar : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.shutdownKnown ↦□ ksl ∗
    ksl ↦*□ _root_.PqChain.Wire.ShutdownTlvs.schema.known.map UInt64.toBitVec)

instance ShutdownKnownVar_persistent : Persistent (ShutdownKnownVar (GF := GF)) := by
  unfold ShutdownKnownVar; infer_instance

theorem wpDecodeShutdownTlvsBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ ShutdownKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeShutdownTlvs [])) (Val #b)) (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        ShutdownDecodeOut lenient bs mp err }} := by
  wp_start as ⟨#Henv, Hknown, #Hb⟩
  iunfold ShutdownKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  wp_auto
  wp_apply (wpDecodeWith Errorf _root_.PqChain.Wire.ShutdownTlvs.schema
    iprop(WireEnv ∗ ∃ v0 : pqwire.ShutdownTlvs, «$r0_ptr» ↦ v0) (ShutdownQ «$r0_ptr»)
    b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      iapply (wpShutdownFromRecords Errorf Sprintf «$r0_ptr» rsl rds rs)
    isplitr; iexact Henv
    iexists _; iexact «$r0»
  unfold DecodeOut
  unfold ShutdownDecodeOut DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy _root_.PqChain.Wire.ShutdownTlvs.schema lenient (toU8 bs) with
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

/-- What a decoder returns against a Lean decoder's result. -/
noncomputable def DecodeResult {R : Type} (Q : R → IProp GF) (res : Option R)
    (err : GoInterface) : IProp GF :=
  match res with
  | some r => iprop(⌜err = interface.nil⌝ ∗ Q r)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `DecodeShutdownTlvs(b)` is `PqChain.Wire`'s strict decoder of the set: it
returns the nil error and a struct holding the decoded set when
`ShutdownTlvs.schema.decode` returns it, and a non-nil error when that
returns `none`. -/
theorem wpDecodeShutdownTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ ShutdownKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeShutdownTlvs [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (ShutdownQ mp) (_root_.PqChain.Wire.ShutdownTlvs.schema.decode (toU8 bs))
          err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpDecodeShutdownTlvsBy Errorf Sprintf b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [ShutdownDecodeOut, DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeShutdownTlvsLenient(b)` is `PqChain.Wire`'s lenient decoder of the
set, in the same sense. -/
theorem wpDecodeShutdownTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ ShutdownKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeShutdownTlvsLenient [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (ShutdownQ mp)
          (_root_.PqChain.Wire.ShutdownTlvs.schema.decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpDecodeShutdownTlvsBy Errorf Sprintf b bs true) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [ShutdownDecodeOut, DecodeOut, _root_.PqGoose.Wire.decodeBy, ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

end

end PqGoose
end Perennial
