import PqGoose.Wire.Sigs
import PqGoose.Wire.Closing
import PqChain.Wire.CommitmentSigned
/-!
  # The `commitment_signed` TLV set and message

  `pqwire.CommitmentSignedTlvs` against `PqChain.Wire.CommitmentSignedTlvs`
  for a receiver's commitment of a given shape: its encoder returns the bytes
  of the Lean schema's encoding and the nil error, and its strict and lenient
  decoders return what the Lean schema's decoders return. The two claim
  lists are left out when empty, as `Field.optRecord` leaves them out, and
  read as empty when absent, as `Field.lookupList` reads them.
-/

namespace PqGoose.Wire.Csig

open PqChain.Wire BtcLean BtcLean.Serialize

/-- An optional list's lookup is `List.find?` on the type, then the list's
decoder, with an absent record read as the empty list. -/
theorem lookupList_eq (t : UInt64) (β : Type) [TlvValue (BList β)] (rs : List TlvRecord) :
    Field.lookupList t β rs =
      match rs.find? (fun r => r.type == t) with
      | some r => (WholeCodec.decode (α := BList β) r.value.1).map fun a => ⟨a⟩
      | none => some ⟨⟨[], by simp⟩⟩ := by
  unfold Field.lookupList
  cases h : rs.find? (fun r => r.type == t) with
  | none => rfl
  | some r =>
    have ht : r.type = t := by simpa using List.find?_some h
    simp [Field.ofRecord, ht]


/-- A whole `commitment_signed` encodes as its type, its two fixed fields, a
zero `num_htlcs` and its stream. -/
theorem msg_encode {shape : Shape} (m : CommitmentSigned shape) :
    WholeCodec.encode m = Codec.encode (U16.ofNat 132) ++ m.channelId.1 ++ m.signature.1 ++
      Codec.encode (U16.ofNat 0) ++ WholeCodec.encode m.tlvs := by
  show Codec.encode (U16.ofNat 132) ++ (m.channelId.1 ++ (m.signature.1 ++
    Codec.encode (U16.ofNat 0))) ++ WholeCodec.encode m.tlvs = _
  simp only [List.append_assoc]

/-- An input shorter than the 100-byte header does not decode. -/
theorem msg_decode_short {shape : Shape} (bs : List UInt8) (h : bs.length < 100) :
    WholeCodec.decode (α := CommitmentSigned shape) bs = none := by
  cases hd : WholeCodec.decode (α := CommitmentSigned shape) bs with
  | none => rfl
  | some m =>
    have := congrArg List.length (WholeCodec.decode_canonical bs m hd)
    rw [msg_encode] at this
    simp [U16.encode_length] at this
    omega

/-- `U16.ofNat` is injective below 2^16. -/
theorem u16_ofNat_eq (x y : Nat) (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) :
    U16.ofNat x = U16.ofNat y ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun u : U16 => u.1.toNat) h
    simp [U16.ofNat] at this
    omega
  · rintro rfl; rfl

/-- A whole `commitment_signed` of at least 100 bytes decodes when its type is
132 and its `num_htlcs` is 0, to its two fixed fields and its decoded stream. -/
theorem msg_decode {shape : Shape} (a0 a1 n0 n1 : UInt8) (cid sig tl : List UInt8) (hc : cid.length = 32)
    (hs : sig.length = 64) :
    WholeCodec.decode (α := CommitmentSigned shape) (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl)) =
      if a0.toNat * 256 + a1.toNat = 132 ∧ n0.toNat * 256 + n1.toNat = 0 then
        (WholeCodec.decode (α := CommitmentSignedTlvs shape) tl).map
          (fun t => ⟨⟨cid, hc⟩, ⟨sig, hs⟩, t⟩)
      else none := by
  have hh : Codec.decode (α := CommitmentSigned.Header) (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl)) =
      some ((U16.ofNat (a0.toNat * 256 + a1.toNat), ⟨cid, hc⟩, ⟨sig, hs⟩,
        U16.ofNat (n0.toNat * 256 + n1.toNat)), tl) := by
    have := Codec.decode_encode (α := CommitmentSigned.Header)
      (U16.ofNat (a0.toNat * 256 + a1.toNat), ⟨cid, hc⟩, ⟨sig, hs⟩,
        U16.ofNat (n0.toNat * 256 + n1.toNat)) tl
    rw [← this]
    congr 1
    show a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl) =
      (Codec.encode (U16.ofNat (a0.toNat * 256 + a1.toNat)) ++ (cid ++ (sig ++
        Codec.encode (U16.ofNat (n0.toNat * 256 + n1.toNat))))) ++ tl
    rw [PqGoose.Wire.Sigs.u16_encode_bytes, PqGoose.Wire.Sigs.u16_encode_bytes]
    simp
  show ((decodeThen (α := CommitmentSigned.Header) (β := CommitmentSignedTlvs shape) _).bind
    CommitmentSigned.ofWire) = _
  unfold decodeThen
  rw [hh]
  dsimp only
  have ha := a0.toNat_lt; have hb := a1.toNat_lt; have hn0 := n0.toNat_lt; have hn1 := n1.toNat_lt
  have e1 : U16.ofNat (a0.toNat * 256 + a1.toNat) = CommitmentSigned.msgType ↔
      a0.toNat * 256 + a1.toNat = 132 := by
    rw [CommitmentSigned.msgType, u16_ofNat_eq _ _ (by omega) (by omega)]
  have e2 : U16.ofNat (n0.toNat * 256 + n1.toNat) = U16.ofNat 0 ↔
      n0.toNat * 256 + n1.toNat = 0 := u16_ofNat_eq _ _ (by omega) (by omega)
  cases hd : WholeCodec.decode (α := CommitmentSignedTlvs shape) tl with
  | none =>
    simp only [Option.map_none, Option.bind_none]
    split <;> rfl
  | some t =>
    simp only [Option.map_some, Option.bind_some, CommitmentSigned.ofWire, e1, e2]
    try split <;> rfl

/-- An input of at least 100 bytes splits into the header's fields and the
rest. -/
theorem split100 (bs : List UInt8) (h : 100 ≤ bs.length) :
    ∃ a0 a1 n0 n1 : UInt8, ∃ cid sig tl : List UInt8, cid.length = 32 ∧ sig.length = 64 ∧
      bs = a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl) := by
  match bs, h with
  | a0 :: a1 :: rest, h =>
    have hr : 98 ≤ rest.length := by simp at h; omega
    match hd : rest.drop 96, (show 2 ≤ (rest.drop 96).length by simp; omega) with
    | n0 :: n1 :: tl, _ =>
      refine ⟨a0, a1, n0, n1, rest.take 32, (rest.drop 32).take 64, tl, by simp; omega,
        by simp; omega, ?_⟩
      rw [← hd, show (96 : Nat) = 32 + 64 from rfl, ← List.drop_drop, List.append_assoc,
        List.take_append_drop, List.take_append_drop]

/-- Bytes 2 to 34 of such an input are the channel id. -/
theorem sub_cid (a0 a1 n0 n1 : UInt8) (cid sig tl : List UInt8) (hc : cid.length = 32)
    (hs : sig.length = 64) :
    _root_.Perennial.subslice 2 34 (_root_.Perennial.PqGoose.ofU8 (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl))) = _root_.Perennial.PqGoose.ofU8 cid := by
  simp [_root_.Perennial.subslice, _root_.Perennial.PqGoose.ofU8, List.take_append, List.drop_append, List.drop_eq_nil_of_le, List.take_of_length_le, hc, hs]

/-- Bytes 34 to 98 of such an input are the signature. -/
theorem sub_sig (a0 a1 n0 n1 : UInt8) (cid sig tl : List UInt8) (hc : cid.length = 32)
    (hs : sig.length = 64) :
    _root_.Perennial.subslice 34 98 (_root_.Perennial.PqGoose.ofU8 (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl))) = _root_.Perennial.PqGoose.ofU8 sig := by
  simp [_root_.Perennial.subslice, _root_.Perennial.PqGoose.ofU8, List.take_append, List.drop_append, List.drop_eq_nil_of_le, List.take_of_length_le, hc, hs]

/-- Bytes 98 to 100 of such an input are `num_htlcs`. -/
theorem sub_num (a0 a1 n0 n1 : UInt8) (cid sig tl : List UInt8) (hc : cid.length = 32)
    (hs : sig.length = 64) :
    _root_.Perennial.subslice 98 100 (_root_.Perennial.PqGoose.ofU8 (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl))) =
      [n0.toBitVec, n1.toBitVec] ++ [] := by
  simp [_root_.Perennial.subslice, _root_.Perennial.PqGoose.ofU8, List.take_append, List.drop_append, List.drop_eq_nil_of_le, List.take_of_length_le, hc, hs]

/-- The bytes after the first 100 of such an input are the stream. -/
theorem drop_tl (a0 a1 n0 n1 : UInt8) (cid sig tl : List UInt8) (hc : cid.length = 32)
    (hs : sig.length = 64) :
    (_root_.Perennial.PqGoose.ofU8 (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl))).drop 100 = _root_.Perennial.PqGoose.ofU8 tl := by
  simp [_root_.Perennial.PqGoose.ofU8, List.drop_append, List.drop_eq_nil_of_le, hc, hs]
end PqGoose.Wire.Csig

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqwire.Assumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- A Go `CommitmentSignedTlvs` holds a Lean one of a shape: the partial
signatures and the key hold the Lean bytes, each slice gives read access to
Go entries that hold the Lean entries, and the SHRINCS slices give read
access to the Lean signatures' bytes. -/
noncomputable def CsigRep (shape : _root_.PqChain.Wire.Shape) (v : pqwire.CommitmentSignedTlvs)
    (r : _root_.PqChain.Wire.CommitmentSignedTlvs shape) : IProp GF :=
  iprop(⌜PswnRep v.PartialSig' r.partialSig.val ∧ PswnRep v.HybridPartialSig' r.hybridPartialSig.val ∧
      v.PqHtlcKey'.arr = ofU8 r.pqHtlcKey.val.1⌝ ∗
    v.PqCommitmentSig'.b' ↦*□ ofU8 r.pqCommitmentSig.val.1 ∗
    (∃ gs, v.P521HtlcSigs' ↦*□ gs ∗
      ⌜List.Forall₂ HtlcRep gs (_root_.PqGoose.Wire.Sigs.toList shape.1 r.p521HtlcSigs.val)⌝) ∗
    (∃ gs, v.PqHtlcSigs' ↦*□ gs ∗ ShRep gs r.pqHtlcSigs.val.1) ∗
    (∃ gs, v.HybridP521HtlcSigs' ↦*□ gs ∗
      ⌜List.Forall₂ HtlcRep gs (_root_.PqGoose.Wire.Sigs.toList shape.1 r.hybridP521HtlcSigs.val)⌝) ∗
    (∃ gs, v.ClaimSigs' ↦*□ gs ∗ ⌜List.Forall₂ PreSigRep gs r.claimSigs.val.1⌝) ∗
    (∃ gs, v.HybridClaimSigs' ↦*□ gs ∗ ⌜List.Forall₂ PreSigRep gs r.hybridClaimSigs.val.1⌝))

instance CsigRep_persistent (shape : _root_.PqChain.Wire.Shape) (v : pqwire.CommitmentSignedTlvs)
    (r : _root_.PqChain.Wire.CommitmentSignedTlvs shape) :
    Persistent (CsigRep (GF := GF) shape v r) := by
  unfold CsigRep; infer_instance

/-- A slice literal of seven elements without keys has seven elements. -/
theorem csig_als7 (e1 e2 e3 e4 e5 e6 e7 : Element) :
    go.arrayLiteralSize [keyed_element.KeyedElement none e1, keyed_element.KeyedElement none e2,
      keyed_element.KeyedElement none e3, keyed_element.KeyedElement none e4,
      keyed_element.KeyedElement none e5, keyed_element.KeyedElement none e6,
      keyed_element.KeyedElement none e7] = 7 := by
  simp [go.arrayLiteralSize]

/-- Go entries holding a Lean tuple of a shape carry the shape's kind bytes. -/
theorem csig_kinds : (ks : List _root_.PqChain.Wire.EntryKind) →
    (t : _root_.PqChain.Wire.SigTuple ks) → (gs : List pqwire.HtlcSig) →
    List.Forall₂ HtlcRep gs (_root_.PqGoose.Wire.Sigs.toList ks t) →
    gs.map (·.Kind') = ks.map htlcKindByte
  | [], _, gs, h => by
    cases h; rfl
  | k :: ks, t, gs, h => by
    cases h with
    | cons hh ht =>
      rename_i g gs'
      simp only [List.map_cons]
      refine congrArg₂ _ ?_ (csig_kinds ks t.2 gs' ht)
      cases k
      · exact hh.1
      · exact hh.1

/-- `(*CommitmentSignedTlvs).records(shape)` returns the nil error and Go
records holding the Lean schema's records of the set the struct holds. -/
theorem wpCsigRecords (Errorf : ErrorfContract GF) (shape : _root_.PqChain.Wire.Shape)
    (sh : GoSlice) (m : Loc) (v : pqwire.CommitmentSignedTlvs)
    (r : _root_.PqChain.Wire.CommitmentSignedTlvs shape) :
    {{ (WireEnv ∗ sh ↦*□ shape.1.map htlcKindByte ∗ m ↦□ v ∗ CsigRep shape v r : IProp GF) }}
      (App (Val #(methods pqwire.CommitmentSignedTlvs.ty.PointerType go!"records" #m)) (Val #sh))
    {{ (rsl : GoSlice) (err : GoInterface), RET (PairV #rsl #err);
        ⌜err = interface.nil⌝ ∗
        ∃ rds, rsl ↦*□ rds ∗
          RecsRep rds ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 }} := by
  wp_start as ⟨#Henv, #Hsh, #Hm, #Hrep⟩
  iunfold CsigRep at Hrep
  icases Hrep with ⟨%h, #Hpc, ⟨%g54, #Hg54, %Hf54⟩, ⟨%g56, #Hg56, #Hr56⟩,
    ⟨%g64, #Hg64, %Hf64⟩, ⟨%g70, #Hg70, %Hf70⟩, ⟨%g72, #Hg72, %Hf72⟩⟩
  obtain ⟨h2, h58, h52⟩ := h
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_P521HtlcSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf54, -⟩
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_HybridP521HtlcSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf64, -⟩
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_PqHtlcSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf56, -⟩
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_ClaimSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf70, -⟩
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_HybridClaimSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf72, -⟩
  wp_auto
  wp_apply (wpCheckShape Errorf v.P521HtlcSigs' sh g54 shape.1) $$ [] as %e1 %He1
  · isplitr; iexact Henv; isplitr; iexact Hg54; iexact Hsh
  obtain rfl := He1.2 (csig_kinds shape.1 _ g54 Hf54)
  try wp_auto
  wp_apply (wpCheckShape Errorf v.HybridP521HtlcSigs' sh g64 shape.1) $$ [] as %e2 %He2
  · isplitr; iexact Henv; isplitr; iexact Hg64; iexact Hsh
  obtain rfl := He2.2 (csig_kinds shape.1 _ g64 Hf64)
  try wp_auto
  ihave #Henv2 : (WireEnv (GF := GF)) $$ []
  · iexact Henv
  iunfold WireEnv at Henv2
  icases Henv2 with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, -, -, -, -, -, -, -, -, -, -, -, #Hbin⟩
  wp_apply (wpEncodeShrincsSigs v.PqHtlcSigs' g56 r.pqHtlcSigs.val) $$ [] as %b56 %e56 ⟨%He56, Hb56, -⟩
  · isplitr; iexact Hg56; iexact Hr56
  subst He56
  imod ownSlice_persist $$ Hb56 with #Hb56
  try wp_auto
  wp_apply (wpEncodePreSigs v.ClaimSigs' g70 r.claimSigs.val Hf70) $$ [] as %b70 %e70 ⟨%He70, Hb70, -⟩
  · iexact Hg70
  subst He70
  imod ownSlice_persist $$ Hb70 with #Hb70
  try wp_auto
  wp_apply (wpEncodePreSigs v.HybridClaimSigs' g72 r.hybridClaimSigs.val Hf72) $$ [] as %b72 %e72 ⟨%He72, Hb72, -⟩
  · iexact Hg72
  subst He72
  imod ownSlice_persist $$ Hb72 with #Hb72
  try wp_auto
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_PartialSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  wp_apply (wpPswnEncodePtr _ v.PartialSig' r.partialSig.val h2) $$ [] as %o2 ⟨Ho2, -⟩
  · iexact Hf2
  imod ownSlice_persist $$ Ho2 with #Ho2
  try wp_auto
  wp_apply wpRec
  try wp_auto
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_PqCommitmentSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf50, -⟩
  icases (pqwire.ShrincsSig.ShrincsSig_access_load_b (GF := GF) _ v.PqCommitmentSig'
    DFrac.discard).access_strict $$ Hf50 with ⟨#Hb50, -⟩
  try wp_auto
  wp_apply wpRec
  try wp_auto
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_PqHtlcKey (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf52, -⟩
  ihave #Hs52 := slice_array_dq (GF := GF) _ 48 v.PqHtlcKey' DFrac.discard
    (by rw [h52]; simp [r.pqHtlcKey.val.2]) $$ Hf52
  rw [slice_arrayIndexRef_zeroW]
  wp_apply wpRec
  try wp_auto
  wp_apply (wpEncodeSigs v.P521HtlcSigs' g54 shape.1 r.p521HtlcSigs.val Hf54) $$ [] as %b54 ⟨Hb54, -⟩
  · iexact Hg54
  imod ownSlice_persist $$ Hb54 with #Hb54
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply wpRec
  try wp_auto
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_HybridPartialSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf58, -⟩
  wp_apply (wpPswnEncodePtr _ v.HybridPartialSig' r.hybridPartialSig.val h58) $$ [] as %o58 ⟨Ho58, -⟩
  · iexact Hf58
  imod ownSlice_persist $$ Ho58 with #Ho58
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply (wpEncodeSigs v.HybridP521HtlcSigs' g64 shape.1 r.hybridP521HtlcSigs.val Hf64) $$ []
    as %b64 ⟨Hb64, -⟩
  · iexact Hg64
  imod ownSlice_persist $$ Hb64 with #Hb64
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply wp_slice_literal (V := pqwire.Record)
  isplitr
  · ipureintro; rfl
  iintro %rsl0 ⟨Hrsl0, Hcap0⟩
  simp only [csig_als7]
  ihave HA : AccRep (GF := GF) (slice.mk rsl0 (W64 7) (W64 7))
      (_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r)
      $$ [Hrsl0 Hcap0]
  · iunfold AccRep
    iexists _
    isplitl [Hrsl0]
    · iexact Hrsl0
    isplitl [Hcap0]
    · iexact Hcap0
    rw [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1)) = 5 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1 + 1)) = 6 from rfl]
    simp only [List.set_cons_succ, List.set_cons_zero]
    simp only [RecsRep, _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords,
      _root_.PqChain.Wire.Field.toRecord]
    isplitr
    · ipureintro; rfl
    simp only [List.zip_cons_cons, List.zip_nil_left]
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Ho2
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Hpc
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · simp only [_root_.PqChain.Wire.WholeCodec.encode]
      rw [show ofU8 (BtcLean.Serialize.Codec.encode r.pqHtlcKey.val) =
        v.PqHtlcKey'.arr from by rw [h52]; rfl]
      iexact Hs52
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · simp only []
      rw [show _root_.PqChain.Wire.WholeCodec.encode r.p521HtlcSigs.val =
        BtcLean.Serialize.Codec.encode (α := _root_.PqChain.Wire.SigTuple shape.1) r.p521HtlcSigs.val from rfl]
      iexact Hb54
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Hb56
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Ho58
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · simp only []
      rw [show _root_.PqChain.Wire.WholeCodec.encode r.hybridP521HtlcSigs.val =
        BtcLean.Serialize.Codec.encode (α := _root_.PqChain.Wire.SigTuple shape.1) r.hybridP521HtlcSigs.val from rfl]
      iexact Hb64
    iapply BigSepL.bigSepL_nil.2
    iempintro
  try wp_auto
  try wp_auto
  ihave %Hl70 := ownSlice_len $$ Hg70
  have hl70 : sint.Z v.ClaimSigs'.len = r.claimSigs.val.1.length := by
    rw [← Hf70.length_eq, Hl70.1, show sint.nat v.ClaimSigs'.len = (sint.Z v.ClaimSigs'.len).toNat from rfl]
    have := Hl70.2; omega
  by_cases he70 : r.claimSigs.val.1 = []
  · rw [decide_eq_false (by rw [hl70, he70]; simp)]
    ihave HA : AccRep (GF := GF) _ (_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) $$ [HA]
    · rw [show _root_.PqChain.Wire.Field.optRecord r.claimSigs = [] from by
        simp [_root_.PqChain.Wire.Field.optRecord, he70], List.append_nil]
      iexact HA
    try wp_auto
    ihave %Hl72 := ownSlice_len $$ Hg72
    have hl72 : sint.Z v.HybridClaimSigs'.len = r.hybridClaimSigs.val.1.length := by
      rw [← Hf72.length_eq, Hl72.1, show sint.nat v.HybridClaimSigs'.len = (sint.Z v.HybridClaimSigs'.len).toNat from rfl]
      have := Hl72.2; omega
    by_cases he72 : r.hybridClaimSigs.val.1 = []
    · rw [decide_eq_false (by rw [hl72, he72]; simp)]
      ihave HA : AccRep (GF := GF) _ ((_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) ++ _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs) $$ [HA]
      · rw [show _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs = [] from by
          simp [_root_.PqChain.Wire.Field.optRecord, he72], List.append_nil]
        iexact HA
      iunfold AccRep at HA
      icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
      imod ownSlice_persist $$ Hrs with #Hrs
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr
      · iexact Hrs
      rw [show ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 =
        _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++
          _root_.PqChain.Wire.Field.optRecord r.claimSigs ++
          _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs from rfl]
      iexact Hrecs
    · rw [decide_eq_true (by
        rw [hl72, show sint.Z (W64 0) = 0 from rfl]
        have : r.hybridClaimSigs.val.1.length ≠ 0 := by simpa using he72
        omega)]
      try wp_auto
      wp_apply wpRec
      try wp_auto
      wp_apply wp_slice_literal (V := pqwire.Record)
      isplitr
      · ipureintro; rfl
      iintro %single72 ⟨Hsingle72, -⟩
      iunfold AccRep at HA
      icases HA with ⟨%rdsA72, HrsA72, HcapA72, #HrepA72⟩
      try wp_auto
      wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rdsA72 _ _
        (DFrac.own 1) $$ [HrsA72 HcapA72 Hsingle72] as %sl72 ⟨Hg72, Hc72, -⟩
      · isplitl [HrsA72]
        · iexact HrsA72
        isplitl [HcapA72]
        · iexact HcapA72
        iexact Hsingle72
      ihave HA : AccRep (GF := GF) sl72 ((_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) ++ _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs)
          $$ [Hg72 Hc72]
      · rw [show _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs = [r.hybridClaimSigs.toRecord] from by
          simp [_root_.PqChain.Wire.Field.optRecord, he72]]
        iunfold AccRep
        iexists _
        isplitl [Hg72]
        · iexact Hg72
        isplitl [Hc72]
        · iexact Hc72
        iapply (RecsRep_snoc rdsA72 _ _ _ rfl)
        isplitr
        · iexact HrepA72
        rw [show (_root_.PqChain.Wire.Field.toRecord r.hybridClaimSigs).value.1 =
          _root_.PqChain.Wire.encodeMany r.hybridClaimSigs.val.1 from rfl]
        iexact Hb72
      iunfold AccRep at HA
      icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
      imod ownSlice_persist $$ Hrs with #Hrs
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr
      · iexact Hrs
      rw [show ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 =
        _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++
          _root_.PqChain.Wire.Field.optRecord r.claimSigs ++
          _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs from rfl]
      iexact Hrecs
  · rw [decide_eq_true (by
      rw [hl70, show sint.Z (W64 0) = 0 from rfl]
      have : r.claimSigs.val.1.length ≠ 0 := by simpa using he70
      omega)]
    try wp_auto
    wp_apply wpRec
    try wp_auto
    wp_apply wp_slice_literal (V := pqwire.Record)
    isplitr
    · ipureintro; rfl
    iintro %single70 ⟨Hsingle70, -⟩
    iunfold AccRep at HA
    icases HA with ⟨%rdsA70, HrsA70, HcapA70, #HrepA70⟩
    try wp_auto
    wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rdsA70 _ _
      (DFrac.own 1) $$ [HrsA70 HcapA70 Hsingle70] as %sl70 ⟨Hg70, Hc70, -⟩
    · isplitl [HrsA70]
      · iexact HrsA70
      isplitl [HcapA70]
      · iexact HcapA70
      iexact Hsingle70
    ihave HA : AccRep (GF := GF) sl70 (_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs)
        $$ [Hg70 Hc70]
    · rw [show _root_.PqChain.Wire.Field.optRecord r.claimSigs = [r.claimSigs.toRecord] from by
        simp [_root_.PqChain.Wire.Field.optRecord, he70]]
      iunfold AccRep
      iexists _
      isplitl [Hg70]
      · iexact Hg70
      isplitl [Hc70]
      · iexact Hc70
      iapply (RecsRep_snoc rdsA70 _ _ _ rfl)
      isplitr
      · iexact HrepA70
      rw [show (_root_.PqChain.Wire.Field.toRecord r.claimSigs).value.1 =
        _root_.PqChain.Wire.encodeMany r.claimSigs.val.1 from rfl]
      iexact Hb70
    try wp_auto
    ihave %Hl72 := ownSlice_len $$ Hg72
    have hl72 : sint.Z v.HybridClaimSigs'.len = r.hybridClaimSigs.val.1.length := by
      rw [← Hf72.length_eq, Hl72.1, show sint.nat v.HybridClaimSigs'.len = (sint.Z v.HybridClaimSigs'.len).toNat from rfl]
      have := Hl72.2; omega
    by_cases he72 : r.hybridClaimSigs.val.1 = []
    · rw [decide_eq_false (by rw [hl72, he72]; simp)]
      ihave HA : AccRep (GF := GF) _ ((_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) ++ _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs) $$ [HA]
      · rw [show _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs = [] from by
          simp [_root_.PqChain.Wire.Field.optRecord, he72], List.append_nil]
        iexact HA
      iunfold AccRep at HA
      icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
      imod ownSlice_persist $$ Hrs with #Hrs
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr
      · iexact Hrs
      rw [show ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 =
        _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++
          _root_.PqChain.Wire.Field.optRecord r.claimSigs ++
          _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs from rfl]
      iexact Hrecs
    · rw [decide_eq_true (by
        rw [hl72, show sint.Z (W64 0) = 0 from rfl]
        have : r.hybridClaimSigs.val.1.length ≠ 0 := by simpa using he72
        omega)]
      try wp_auto
      wp_apply wpRec
      try wp_auto
      wp_apply wp_slice_literal (V := pqwire.Record)
      isplitr
      · ipureintro; rfl
      iintro %single72 ⟨Hsingle72, -⟩
      iunfold AccRep at HA
      icases HA with ⟨%rdsA72, HrsA72, HcapA72, #HrepA72⟩
      try wp_auto
      wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rdsA72 _ _
        (DFrac.own 1) $$ [HrsA72 HcapA72 Hsingle72] as %sl72 ⟨Hg72, Hc72, -⟩
      · isplitl [HrsA72]
        · iexact HrsA72
        isplitl [HcapA72]
        · iexact HcapA72
        iexact Hsingle72
      ihave HA : AccRep (GF := GF) sl72 ((_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) ++ _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs)
          $$ [Hg72 Hc72]
      · rw [show _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs = [r.hybridClaimSigs.toRecord] from by
          simp [_root_.PqChain.Wire.Field.optRecord, he72]]
        iunfold AccRep
        iexists _
        isplitl [Hg72]
        · iexact Hg72
        isplitl [Hc72]
        · iexact Hc72
        iapply (RecsRep_snoc rdsA72 _ _ _ rfl)
        isplitr
        · iexact HrepA72
        rw [show (_root_.PqChain.Wire.Field.toRecord r.hybridClaimSigs).value.1 =
          _root_.PqChain.Wire.encodeMany r.hybridClaimSigs.val.1 from rfl]
        iexact Hb72
      iunfold AccRep at HA
      icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
      imod ownSlice_persist $$ Hrs with #Hrs
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr
      · iexact Hrs
      rw [show ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 =
        _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++
          _root_.PqChain.Wire.Field.optRecord r.claimSigs ++
          _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs from rfl]
      iexact Hrecs

/-- `(*CommitmentSignedTlvs).Encode(shape)` returns the bytes of
`PqChain.Wire`'s encoding of the set the struct holds, and the nil error. -/
theorem wpCsigEncode (Errorf : ErrorfContract GF) (shape : _root_.PqChain.Wire.Shape)
    (sh : GoSlice) (m : Loc) (v : pqwire.CommitmentSignedTlvs)
    (r : _root_.PqChain.Wire.CommitmentSignedTlvs shape) :
    {{ (WireEnv ∗ sh ↦*□ shape.1.map htlcKindByte ∗ m ↦□ v ∗ CsigRep shape v r : IProp GF) }}
      (App (Val (m @!! pqwire.CommitmentSignedTlvs.ty.PointerType @!! go!"Encode")) (Val #sh))
    {{ (out : GoSlice) (err : GoInterface), RET (PairV #out #err);
        ⌜err = interface.nil⌝ ∗
        out ↦* ofU8 ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).encode r) ∗
          ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as ⟨#Henv, #Hsh, #Hm, #Hrep⟩
  wp_auto
  wp_apply (wpCsigRecords Errorf shape sh m v r) $$ [] as %rsl %e ⟨%He, %rds, #Hrs, #Hrecs⟩
  · isplitr; iexact Henv; isplitr; iexact Hsh; isplitr; iexact Hm; iexact Hrep
  subst He
  try wp_auto
  ihave #Henv2 : (WireEnv (GF := GF)) $$ []
  · iexact Henv
  iunfold WireEnv at Henv2
  icases Henv2 with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, -, -, -, -, -, -, -, -, -, -, -, #Hbin⟩
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hrecs
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro; trivial
  iframe

/-- What a decoded `CommitmentSignedTlvs` gives back: read access to a struct
that holds the Lean set. -/
noncomputable def CsigQ (shape : _root_.PqChain.Wire.Shape) (m : Loc)
    (r : _root_.PqChain.Wire.CommitmentSignedTlvs shape) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ CsigRep shape v r)

/-- `(*CommitmentSignedTlvs).fromRecords(rs, shape)`, on a fresh struct, reads
the set as `PqChain.Wire`'s schema for the shape reads it from the same
records, and returns the records of what it read. -/
theorem wpCsigFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (shape : _root_.PqChain.Wire.Shape) (sh : GoSlice) (m : Loc) (rsl : GoSlice)
    (rds : List pqwire.Record) (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ sh ↦*□ shape.1.map htlcKindByte ∗ m ↦ zero_val pqwire.CommitmentSignedTlvs) ∗
        rsl ↦*□ rds ∗ RecsRep rds rs : IProp GF) }}
      (App (App (Val #(methods pqwire.CommitmentSignedTlvs.ty.PointerType go!"fromRecords" #m))
        (Val #rsl)) (Val #sh))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape) (CsigQ shape m) rs enc err }} := by
  wp_start as ⟨⟨#Henv, #Hsh, Hm⟩, #Hrs, #Hrep⟩
  try wp_auto
  have hr2 := wpRequired Errorf rsl rds rs 2
  rw [show UInt64.toBitVec 2 = W64 2 from rfl] at hr2
  wp_apply hr2 $$ [] as %s2 %e2 Hr2
  · isplitr; iexact Henv
    isplitr; iexact Hrs; iexact Hrep
  cases hf2 : rs.find? (fun r => r.type == 2) with
  | none =>
    simp only [RequiredOut, hf2]
    icases Hr2 with %He2
    cases e2 with
    | nil => exact absurd rfl He2
    | ok ie => ?_
    try wp_auto
    iapply HΦ

    have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
      rw [_root_.PqGoose.Wire.lookup_eq 2 _ rs, hf2]
      try rfl

    simp only [ReadOut, hn]
    ipureintro; exact He2
  | some q2 =>
    simp only [RequiredOut, hf2]
    icases Hr2 with ⟨%He2, #Hv2⟩
    subst He2
    try wp_auto
    wp_apply (wpPswnDecodeU8 Errorf s2 q2.value.1) $$ [] as %x2 %f2 %Hx2
    · isplitr; iexact Henv; iexact Hv2
    cases hd2 : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.PartialSigWithNonce) q2.value.1 with
    | none =>
      simp only [ValOut, hd2] at Hx2
      cases f2 with
      | nil => exact absurd rfl Hx2
      | ok ie => ?_
      try wp_auto
      iapply HΦ

      have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
        rw [_root_.PqGoose.Wire.lookup_eq 2 _ rs, hf2]
        simp only [hd2, Option.map_none]
        try rfl

      simp only [ReadOut, hn]
      ipureintro; exact Hx2
    | some a2 =>
      simp only [ValOut, hd2] at Hx2
      obtain ⟨Hf2, Hrep2⟩ := Hx2
      subst Hf2
      have hlk2 : _root_.PqChain.Wire.Field.lookup 2 (_root_.PqChain.Wire.PartialSigWithNonce) rs = some ⟨a2⟩ := by
        rw [_root_.PqGoose.Wire.lookup_eq 2 _ rs, hf2]
        simp only [hd2, Option.map_some]
        try rfl
      try wp_auto
      have hr50 := wpRequired Errorf rsl rds rs 50
      rw [show UInt64.toBitVec 50 = W64 50 from rfl] at hr50
      wp_apply hr50 $$ [] as %s50 %e50 Hr50
      · isplitr; iexact Henv
        isplitr; iexact Hrs; iexact Hrep
      cases hf50 : rs.find? (fun r => r.type == 50) with
      | none =>
        simp only [RequiredOut, hf50]
        icases Hr50 with %He50
        cases e50 with
        | nil => exact absurd rfl He50
        | ok ie => ?_
        try wp_auto
        iapply HΦ

        have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
          simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
          rw [hlk2, _root_.PqGoose.Wire.lookup_eq 50 _ rs, hf50]
          try rfl

        simp only [ReadOut, hn]
        ipureintro; exact He50
      | some q50 =>
        simp only [RequiredOut, hf50]
        icases Hr50 with ⟨%He50, #Hv50⟩
        subst He50
        try wp_auto
        wp_apply (wpNewShrincsSig Errorf s50 q50.value.1) $$ [] as %x50 %f50 %Hx50
        · isplitr; iexact Henv; iexact Hv50
        cases hd50 : _root_.PqChain.Wire.ShrincsSig.decodeBare q50.value.1 with
        | none =>
          simp only [hd50] at Hx50
          cases f50 with
          | nil => exact absurd rfl Hx50
          | ok ie => ?_
          try wp_auto
          iapply HΦ

          have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
            simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
            rw [hlk2, _root_.PqGoose.Wire.lookup_eq 50 _ rs, hf50]
            simp only [show _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.ShrincsSig) q50.value.1 = _root_.PqChain.Wire.ShrincsSig.decodeBare q50.value.1 from rfl, hd50, Option.map_none]
            try rfl

          simp only [ReadOut, hn]
          ipureintro; exact Hx50
        | some a50 =>
          simp only [hd50] at Hx50
          obtain ⟨Hf50, Hrep50⟩ := Hx50
          subst Hf50
          have hlk50 : _root_.PqChain.Wire.Field.lookup 50 (_root_.PqChain.Wire.ShrincsSig) rs = some ⟨a50⟩ := by
            rw [_root_.PqGoose.Wire.lookup_eq 50 _ rs, hf50]
            simp only [show _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.ShrincsSig) q50.value.1 = _root_.PqChain.Wire.ShrincsSig.decodeBare q50.value.1 from rfl, hd50, Option.map_some]
            try rfl
          try wp_auto
          have hrf52 := wpRequiredFixed Errorf Sprintf rsl rds rs 52 48 (by norm_num)
          rw [show UInt64.toBitVec 52 = W64 52 from rfl, show ((48 : Nat) : Int) = 48 from rfl] at hrf52
          wp_apply hrf52 $$ [] as %s52 %e52 Hfx52
          · isplitr; iexact Henv
            isplitr; iexact Hrs; iexact Hrep
          cases hl52 : _root_.PqGoose.Wire.fixedLookup rs 52 48 with
          | none =>
            simp only [FixedOut, hl52]
            icases Hfx52 with %He52
            cases e52 with
            | nil => exact absurd rfl He52
            | ok ie => ?_
            try wp_auto
            iapply HΦ

            have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
              simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
              rw [hlk2, hlk50, _root_.PqGoose.Wire.lookup_fixed_none 52 48 _root_.PqGoose.Wire.enc48 rs hl52]
              try rfl

            simp only [ReadOut, hn]
            ipureintro; exact He52
          | some b52 =>
            simp only [FixedOut, hl52]
            icases Hfx52 with ⟨%He52, #Hv52⟩
            subst He52
            obtain ⟨hb52, hlk52⟩ :=
              _root_.PqGoose.Wire.lookup_fixed_some 52 48 _root_.PqGoose.Wire.enc48 rs b52 hl52
            try wp_auto
            icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_store_PqHtlcKey (GF := GF) m _
              (array.mk 48 (ofU8 b52))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
            icases array_len _ _ 48 (zero_val pqwire.CommitmentSignedTlvs).PqHtlcKey'.arr $$ Hfld with %Hal52
            have hz52 : (zero_val pqwire.CommitmentSignedTlvs).PqHtlcKey'.arr.length = 48 := by
              first | rfl | exact_mod_cast Hal52.symm
            rw [slice_arrayIndexRef_zeroW]
            ihave Hsl := slice_array (GF := GF) _ 48 (zero_val pqwire.CommitmentSignedTlvs).PqHtlcKey'
              (by omega) $$ Hfld
            wp_apply (wp_slice_copy (V := w8) _ _ s52 (ofU8 b52) DFrac.discard) $$ [Hsl] as %k52 ⟨-, Hsl, -⟩
            · isplitl [Hsl]; iexact Hsl; iexact Hv52
            rw [List.drop_eq_nil_of_le (by simp [hb52, hz52]), List.append_nil,
              List.take_of_length_le (by simp [hb52, hz52])]
            ihave Hfld := array_of_slice_n (GF := GF) _ 48 (by norm_num) (by norm_num) _ $$ Hsl
            ihave Hm := Hclose $$ [Hfld]
            · rw [show ((48 : Nat) : Int) = 48 from rfl]; iexact Hfld
            try wp_auto
            have hr54 := wpRequired Errorf rsl rds rs 54
            rw [show UInt64.toBitVec 54 = W64 54 from rfl] at hr54
            wp_apply hr54 $$ [] as %s54 %e54 Hr54
            · isplitr; iexact Henv
              isplitr; iexact Hrs; iexact Hrep
            cases hf54 : rs.find? (fun r => r.type == 54) with
            | none =>
              simp only [RequiredOut, hf54]
              icases Hr54 with %He54
              cases e54 with
              | nil => exact absurd rfl He54
              | ok ie => ?_
              try wp_auto
              iapply HΦ

              have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                rw [hlk2, hlk50, hlk52, _root_.PqGoose.Wire.lookup_eq 54 _ rs, hf54]
                try rfl

              simp only [ReadOut, hn]
              ipureintro; exact He54
            | some q54 =>
              simp only [RequiredOut, hf54]
              icases Hr54 with ⟨%He54, #Hv54⟩
              subst He54
              try wp_auto
              wp_apply (wpDecodeSigs Errorf s54 sh q54.value.1 shape.1 shape.2) $$ [] as %x54 %f54 Hx54
              · isplitr; iexact Henv; isplitr; iexact Hv54; iexact Hsh
              cases hd54 : _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.SigTuple shape.1) q54.value.1 with
              | none =>
                simp only [SigsOut, hd54]
                icases Hx54 with %Hf54
                cases f54 with
                | nil => exact absurd rfl Hf54
                | ok ie => ?_
                try wp_auto
                iapply HΦ

                have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                  simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                  rw [hlk2, hlk50, hlk52, _root_.PqGoose.Wire.lookup_eq 54 _ rs, hf54]
                  simp only [show _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.Sigs shape) q54.value.1 = _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.SigTuple shape.1) q54.value.1 from rfl, hd54, Option.map_none]
                  try rfl

                simp only [ReadOut, hn]
                ipureintro; exact Hf54
              | some a54 =>
                simp only [SigsOut, hd54]
                icases Hx54 with ⟨%Hf54, %g54, #Hg54, %Hfa54⟩
                subst Hf54
                have hlk54 : _root_.PqChain.Wire.Field.lookup 54 (_root_.PqChain.Wire.Sigs shape) rs = some ⟨a54⟩ := by
                  rw [_root_.PqGoose.Wire.lookup_eq 54 _ rs, hf54]
                  simp only [show _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.Sigs shape) q54.value.1 = _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.SigTuple shape.1) q54.value.1 from rfl, hd54, Option.map_some]
                  try rfl
                try wp_auto
                have hr56 := wpRequired Errorf rsl rds rs 56
                rw [show UInt64.toBitVec 56 = W64 56 from rfl] at hr56
                wp_apply hr56 $$ [] as %s56 %e56 Hr56
                · isplitr; iexact Henv
                  isplitr; iexact Hrs; iexact Hrep
                cases hf56 : rs.find? (fun r => r.type == 56) with
                | none =>
                  simp only [RequiredOut, hf56]
                  icases Hr56 with %He56
                  cases e56 with
                  | nil => exact absurd rfl He56
                  | ok ie => ?_
                  try wp_auto
                  iapply HΦ

                  have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                    simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                    rw [hlk2, hlk50, hlk52, hlk54, _root_.PqGoose.Wire.lookup_eq 56 _ rs, hf56]
                    try rfl

                  simp only [ReadOut, hn]
                  ipureintro; exact He56
                | some q56 =>
                  simp only [RequiredOut, hf56]
                  icases Hr56 with ⟨%He56, #Hv56⟩
                  subst He56
                  try wp_auto
                  wp_apply (wpDecodeShrincsSigs Errorf s56 q56.value.1) $$ [] as %x56 %f56 Hx56
                  · isplitr; iexact Henv; iexact Hv56
                  cases hd56 : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.ShrincsSig) q56.value.1 with
                  | none =>
                    simp only [ShsOut, hd56]
                    icases Hx56 with %Hf56
                    cases f56 with
                    | nil => exact absurd rfl Hf56
                    | ok ie => ?_
                    try wp_auto
                    iapply HΦ

                    have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                      simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                      rw [hlk2, hlk50, hlk52, hlk54, _root_.PqGoose.Wire.lookup_eq 56 _ rs, hf56]
                      simp only [hd56, Option.map_none]
                      try rfl

                    simp only [ReadOut, hn]
                    ipureintro; exact Hf56
                  | some a56 =>
                    simp only [ShsOut, hd56]
                    icases Hx56 with ⟨%Hf56, %g56, #Hg56, #Hr56⟩
                    subst Hf56
                    have hlk56 : _root_.PqChain.Wire.Field.lookup 56 (_root_.PqChain.Wire.BList _root_.PqChain.Wire.ShrincsSig) rs = some ⟨a56⟩ := by
                      rw [_root_.PqGoose.Wire.lookup_eq 56 _ rs, hf56]
                      simp only [hd56, Option.map_some]
                      try rfl
                    try wp_auto
                    have hr58 := wpRequired Errorf rsl rds rs 58
                    rw [show UInt64.toBitVec 58 = W64 58 from rfl] at hr58
                    wp_apply hr58 $$ [] as %s58 %e58 Hr58
                    · isplitr; iexact Henv
                      isplitr; iexact Hrs; iexact Hrep
                    cases hf58 : rs.find? (fun r => r.type == 58) with
                    | none =>
                      simp only [RequiredOut, hf58]
                      icases Hr58 with %He58
                      cases e58 with
                      | nil => exact absurd rfl He58
                      | ok ie => ?_
                      try wp_auto
                      iapply HΦ

                      have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                        simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                        rw [hlk2, hlk50, hlk52, hlk54, hlk56, _root_.PqGoose.Wire.lookup_eq 58 _ rs, hf58]
                        try rfl

                      simp only [ReadOut, hn]
                      ipureintro; exact He58
                    | some q58 =>
                      simp only [RequiredOut, hf58]
                      icases Hr58 with ⟨%He58, #Hv58⟩
                      subst He58
                      try wp_auto
                      wp_apply (wpPswnDecodeU8 Errorf s58 q58.value.1) $$ [] as %x58 %f58 %Hx58
                      · isplitr; iexact Henv; iexact Hv58
                      cases hd58 : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.PartialSigWithNonce) q58.value.1 with
                      | none =>
                        simp only [ValOut, hd58] at Hx58
                        cases f58 with
                        | nil => exact absurd rfl Hx58
                        | ok ie => ?_
                        try wp_auto
                        iapply HΦ

                        have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                          simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                          rw [hlk2, hlk50, hlk52, hlk54, hlk56, _root_.PqGoose.Wire.lookup_eq 58 _ rs, hf58]
                          simp only [hd58, Option.map_none]
                          try rfl

                        simp only [ReadOut, hn]
                        ipureintro; exact Hx58
                      | some a58 =>
                        simp only [ValOut, hd58] at Hx58
                        obtain ⟨Hf58, Hrep58⟩ := Hx58
                        subst Hf58
                        have hlk58 : _root_.PqChain.Wire.Field.lookup 58 (_root_.PqChain.Wire.PartialSigWithNonce) rs = some ⟨a58⟩ := by
                          rw [_root_.PqGoose.Wire.lookup_eq 58 _ rs, hf58]
                          simp only [hd58, Option.map_some]
                          try rfl
                        try wp_auto
                        have hr64 := wpRequired Errorf rsl rds rs 64
                        rw [show UInt64.toBitVec 64 = W64 64 from rfl] at hr64
                        wp_apply hr64 $$ [] as %s64 %e64 Hr64
                        · isplitr; iexact Henv
                          isplitr; iexact Hrs; iexact Hrep
                        cases hf64 : rs.find? (fun r => r.type == 64) with
                        | none =>
                          simp only [RequiredOut, hf64]
                          icases Hr64 with %He64
                          cases e64 with
                          | nil => exact absurd rfl He64
                          | ok ie => ?_
                          try wp_auto
                          iapply HΦ

                          have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                            simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                            rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, _root_.PqGoose.Wire.lookup_eq 64 _ rs, hf64]
                            try rfl

                          simp only [ReadOut, hn]
                          ipureintro; exact He64
                        | some q64 =>
                          simp only [RequiredOut, hf64]
                          icases Hr64 with ⟨%He64, #Hv64⟩
                          subst He64
                          try wp_auto
                          wp_apply (wpDecodeSigs Errorf s64 sh q64.value.1 shape.1 shape.2) $$ [] as %x64 %f64 Hx64
                          · isplitr; iexact Henv; isplitr; iexact Hv64; iexact Hsh
                          cases hd64 : _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.SigTuple shape.1) q64.value.1 with
                          | none =>
                            simp only [SigsOut, hd64]
                            icases Hx64 with %Hf64
                            cases f64 with
                            | nil => exact absurd rfl Hf64
                            | ok ie => ?_
                            try wp_auto
                            iapply HΦ

                            have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                              simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                              rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, _root_.PqGoose.Wire.lookup_eq 64 _ rs, hf64]
                              simp only [show _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.Sigs shape) q64.value.1 = _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.SigTuple shape.1) q64.value.1 from rfl, hd64, Option.map_none]
                              try rfl

                            simp only [ReadOut, hn]
                            ipureintro; exact Hf64
                          | some a64 =>
                            simp only [SigsOut, hd64]
                            icases Hx64 with ⟨%Hf64, %g64, #Hg64, %Hfa64⟩
                            subst Hf64
                            have hlk64 : _root_.PqChain.Wire.Field.lookup 64 (_root_.PqChain.Wire.Sigs shape) rs = some ⟨a64⟩ := by
                              rw [_root_.PqGoose.Wire.lookup_eq 64 _ rs, hf64]
                              simp only [show _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.Sigs shape) q64.value.1 = _root_.PqChain.Wire.decodeExact (α := _root_.PqChain.Wire.SigTuple shape.1) q64.value.1 from rfl, hd64, Option.map_some]
                              try rfl
                            try wp_auto
                            have hlu70 := wpLookup (GF := GF) rsl rds rs 70
                            rw [show UInt64.toBitVec 70 = W64 70 from rfl] at hlu70
                            wp_apply hlu70 $$ [] as %rd70 %ok70 Hlu70
                            · isplitr; iexact Hrs; iexact Hrep
                            cases hf70 : rs.find? (fun r => r.type == 70) with
                            | none =>
                              simp only [LookupOut, hf70]
                              icases Hlu70 with %Hok70
                              subst Hok70
                              try wp_auto
                              have hlk70 : _root_.PqChain.Wire.Field.lookupList 70 _root_.PqChain.Wire.PreSig rs = some ⟨⟨[], by simp⟩⟩ := by
                                rw [_root_.PqGoose.Wire.Csig.lookupList_eq 70 _ rs, hf70]
                              ihave #Hg70 := ownSlice_nil (V := pqwire.PreSig) (GF := GF) DFrac.discard
                              have hlu72 := wpLookup (GF := GF) rsl rds rs 72
                              rw [show UInt64.toBitVec 72 = W64 72 from rfl] at hlu72
                              wp_apply hlu72 $$ [] as %rd72 %ok72 Hlu72
                              · isplitr; iexact Hrs; iexact Hrep
                              cases hf72 : rs.find? (fun r => r.type == 72) with
                              | none =>
                                simp only [LookupOut, hf72]
                                icases Hlu72 with %Hok72
                                subst Hok72
                                try wp_auto
                                have hlk72 : _root_.PqChain.Wire.Field.lookupList 72 _root_.PqChain.Wire.PreSig rs = some ⟨⟨[], by simp⟩⟩ := by
                                  rw [_root_.PqGoose.Wire.Csig.lookupList_eq 72 _ rs, hf72]
                                ihave #Hg72 := ownSlice_nil (V := pqwire.PreSig) (GF := GF) DFrac.discard
                                have Hfa70 : List.Forall₂ PreSigRep ([] : List pqwire.PreSig) ([] : List _root_.PqChain.Wire.PreSig) := List.Forall₂.nil
                                have Hfa72 : List.Forall₂ PreSigRep ([] : List pqwire.PreSig) ([] : List _root_.PqChain.Wire.PreSig) := List.Forall₂.nil
                                imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
                                try wp_auto
                                let r : _root_.PqChain.Wire.CommitmentSignedTlvs shape :=
                                  ⟨⟨a2⟩, ⟨a50⟩, ⟨⟨b52, hb52⟩⟩, ⟨a54⟩, ⟨a56⟩, ⟨a58⟩, ⟨a64⟩, ⟨⟨[], by simp⟩⟩, ⟨⟨[], by simp⟩⟩⟩
                                have hs : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = some r := by
                                  simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                                  rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, hlk64, hlk70, hlk72]
                                  rfl
                                wp_apply (wpCsigRecords Errorf shape sh m _ r) $$ [] as %enc %ee ⟨%Hee, %eds, #Henc, #Herep⟩
                                · isplitr; iexact Henv
                                  isplitr; iexact Hsh
                                  isplitr; iexact Hm
                                  iunfold CsigRep
                                  isplitr
                                  · ipureintro; exact ⟨Hrep2, Hrep58, rfl⟩
                                  isplitr
                                  · rw [Hrep50, _root_.Perennial.PqGoose.decodeBare_val hd50]; iexact Hv50
                                  isplitr
                                  · iexists g54; isplitr; iexact Hg54; ipureintro; exact Hfa54
                                  isplitr
                                  · iexists g56; isplitr; iexact Hg56; iexact Hr56
                                  isplitr
                                  · iexists g64; isplitr; iexact Hg64; ipureintro; exact Hfa64
                                  isplitr
                                  · iexists []; isplitr; iexact Hg70; ipureintro; exact Hfa70
                                  iexists []; isplitr; iexact Hg72; ipureintro; exact Hfa72
                                subst Hee
                                try wp_auto
                                iapply HΦ
                                simp only [ReadOut, hs]
                                isplitr
                                · ipureintro; trivial
                                isplitr
                                · iexists eds
                                  isplitr; iexact Henc
                                  rw [show _root_.PqChain.Wire.CommitmentSignedTlvs.records r =
                                    ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 from rfl]
                                  iexact Herep
                                iunfold CsigQ
                                iexists _
                                isplitr
                                · iexact Hm
                                iunfold CsigRep
                                isplitr
                                · ipureintro; exact ⟨Hrep2, Hrep58, rfl⟩
                                isplitr
                                · rw [Hrep50, _root_.Perennial.PqGoose.decodeBare_val hd50]; iexact Hv50
                                isplitr
                                · iexists g54; isplitr; iexact Hg54; ipureintro; exact Hfa54
                                isplitr
                                · iexists g56; isplitr; iexact Hg56; iexact Hr56
                                isplitr
                                · iexists g64; isplitr; iexact Hg64; ipureintro; exact Hfa64
                                isplitr
                                · iexists []; isplitr; iexact Hg70; ipureintro; exact Hfa70
                                iexists []; isplitr; iexact Hg72; ipureintro; exact Hfa72
                              | some q72 =>
                                simp only [LookupOut, hf72]
                                icases Hlu72 with ⟨⟨%Hok72, %Hty72⟩, #Hv72⟩
                                subst Hok72
                                try wp_auto
                                wp_apply (wpDecodePreSigs Errorf rd72.Value' q72.value.1) $$ [] as %x72 %f72 Hx72
                                · isplitr; iexact Henv; iexact Hv72
                                cases hd72 : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.PreSig) q72.value.1 with
                                | none =>
                                  simp only [PreSigsOut, hd72]
                                  icases Hx72 with %Hf72
                                  cases f72 with
                                  | nil => exact absurd rfl Hf72
                                  | ok ie => ?_
                                  try wp_auto
                                  iapply HΦ

                                  have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                                    simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                                    rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, hlk64, hlk70, _root_.PqGoose.Wire.Csig.lookupList_eq 72 _ rs, hf72]
                                    simp only [hd72, Option.map_none]
                                    try rfl
                                  simp only [ReadOut, hn]
                                  ipureintro; exact Hf72
                                | some l72 =>
                                  simp only [PreSigsOut, hd72]
                                  icases Hx72 with ⟨%Hf72, %g72, #Hg72, %Hfa72⟩
                                  subst Hf72
                                  have hlk72 : _root_.PqChain.Wire.Field.lookupList 72 _root_.PqChain.Wire.PreSig rs = some ⟨l72⟩ := by
                                    rw [_root_.PqGoose.Wire.Csig.lookupList_eq 72 _ rs, hf72]
                                    simp only [hd72, Option.map_some]
                                    try rfl
                                  try wp_auto
                                  have Hfa70 : List.Forall₂ PreSigRep ([] : List pqwire.PreSig) ([] : List _root_.PqChain.Wire.PreSig) := List.Forall₂.nil
                                  imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
                                  try wp_auto
                                  let r : _root_.PqChain.Wire.CommitmentSignedTlvs shape :=
                                    ⟨⟨a2⟩, ⟨a50⟩, ⟨⟨b52, hb52⟩⟩, ⟨a54⟩, ⟨a56⟩, ⟨a58⟩, ⟨a64⟩, ⟨⟨[], by simp⟩⟩, ⟨l72⟩⟩
                                  have hs : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = some r := by
                                    simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                                    rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, hlk64, hlk70, hlk72]
                                    rfl
                                  wp_apply (wpCsigRecords Errorf shape sh m _ r) $$ [] as %enc %ee ⟨%Hee, %eds, #Henc, #Herep⟩
                                  · isplitr; iexact Henv
                                    isplitr; iexact Hsh
                                    isplitr; iexact Hm
                                    iunfold CsigRep
                                    isplitr
                                    · ipureintro; exact ⟨Hrep2, Hrep58, rfl⟩
                                    isplitr
                                    · rw [Hrep50, _root_.Perennial.PqGoose.decodeBare_val hd50]; iexact Hv50
                                    isplitr
                                    · iexists g54; isplitr; iexact Hg54; ipureintro; exact Hfa54
                                    isplitr
                                    · iexists g56; isplitr; iexact Hg56; iexact Hr56
                                    isplitr
                                    · iexists g64; isplitr; iexact Hg64; ipureintro; exact Hfa64
                                    isplitr
                                    · iexists []; isplitr; iexact Hg70; ipureintro; exact Hfa70
                                    iexists g72; isplitr; iexact Hg72; ipureintro; exact Hfa72
                                  subst Hee
                                  try wp_auto
                                  iapply HΦ
                                  simp only [ReadOut, hs]
                                  isplitr
                                  · ipureintro; trivial
                                  isplitr
                                  · iexists eds
                                    isplitr; iexact Henc
                                    rw [show _root_.PqChain.Wire.CommitmentSignedTlvs.records r =
                                      ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 from rfl]
                                    iexact Herep
                                  iunfold CsigQ
                                  iexists _
                                  isplitr
                                  · iexact Hm
                                  iunfold CsigRep
                                  isplitr
                                  · ipureintro; exact ⟨Hrep2, Hrep58, rfl⟩
                                  isplitr
                                  · rw [Hrep50, _root_.Perennial.PqGoose.decodeBare_val hd50]; iexact Hv50
                                  isplitr
                                  · iexists g54; isplitr; iexact Hg54; ipureintro; exact Hfa54
                                  isplitr
                                  · iexists g56; isplitr; iexact Hg56; iexact Hr56
                                  isplitr
                                  · iexists g64; isplitr; iexact Hg64; ipureintro; exact Hfa64
                                  isplitr
                                  · iexists []; isplitr; iexact Hg70; ipureintro; exact Hfa70
                                  iexists g72; isplitr; iexact Hg72; ipureintro; exact Hfa72
                            | some q70 =>
                              simp only [LookupOut, hf70]
                              icases Hlu70 with ⟨⟨%Hok70, %Hty70⟩, #Hv70⟩
                              subst Hok70
                              try wp_auto
                              wp_apply (wpDecodePreSigs Errorf rd70.Value' q70.value.1) $$ [] as %x70 %f70 Hx70
                              · isplitr; iexact Henv; iexact Hv70
                              cases hd70 : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.PreSig) q70.value.1 with
                              | none =>
                                simp only [PreSigsOut, hd70]
                                icases Hx70 with %Hf70
                                cases f70 with
                                | nil => exact absurd rfl Hf70
                                | ok ie => ?_
                                try wp_auto
                                iapply HΦ

                                have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                                  simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                                  rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, hlk64, _root_.PqGoose.Wire.Csig.lookupList_eq 70 _ rs, hf70]
                                  simp only [hd70, Option.map_none]
                                  try rfl
                                simp only [ReadOut, hn]
                                ipureintro; exact Hf70
                              | some l70 =>
                                simp only [PreSigsOut, hd70]
                                icases Hx70 with ⟨%Hf70, %g70, #Hg70, %Hfa70⟩
                                subst Hf70
                                have hlk70 : _root_.PqChain.Wire.Field.lookupList 70 _root_.PqChain.Wire.PreSig rs = some ⟨l70⟩ := by
                                  rw [_root_.PqGoose.Wire.Csig.lookupList_eq 70 _ rs, hf70]
                                  simp only [hd70, Option.map_some]
                                  try rfl
                                try wp_auto
                                have hlu72 := wpLookup (GF := GF) rsl rds rs 72
                                rw [show UInt64.toBitVec 72 = W64 72 from rfl] at hlu72
                                wp_apply hlu72 $$ [] as %rd72 %ok72 Hlu72
                                · isplitr; iexact Hrs; iexact Hrep
                                cases hf72 : rs.find? (fun r => r.type == 72) with
                                | none =>
                                  simp only [LookupOut, hf72]
                                  icases Hlu72 with %Hok72
                                  subst Hok72
                                  try wp_auto
                                  have hlk72 : _root_.PqChain.Wire.Field.lookupList 72 _root_.PqChain.Wire.PreSig rs = some ⟨⟨[], by simp⟩⟩ := by
                                    rw [_root_.PqGoose.Wire.Csig.lookupList_eq 72 _ rs, hf72]
                                  ihave #Hg72 := ownSlice_nil (V := pqwire.PreSig) (GF := GF) DFrac.discard
                                  have Hfa72 : List.Forall₂ PreSigRep ([] : List pqwire.PreSig) ([] : List _root_.PqChain.Wire.PreSig) := List.Forall₂.nil
                                  imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
                                  try wp_auto
                                  let r : _root_.PqChain.Wire.CommitmentSignedTlvs shape :=
                                    ⟨⟨a2⟩, ⟨a50⟩, ⟨⟨b52, hb52⟩⟩, ⟨a54⟩, ⟨a56⟩, ⟨a58⟩, ⟨a64⟩, ⟨l70⟩, ⟨⟨[], by simp⟩⟩⟩
                                  have hs : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = some r := by
                                    simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                                    rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, hlk64, hlk70, hlk72]
                                    rfl
                                  wp_apply (wpCsigRecords Errorf shape sh m _ r) $$ [] as %enc %ee ⟨%Hee, %eds, #Henc, #Herep⟩
                                  · isplitr; iexact Henv
                                    isplitr; iexact Hsh
                                    isplitr; iexact Hm
                                    iunfold CsigRep
                                    isplitr
                                    · ipureintro; exact ⟨Hrep2, Hrep58, rfl⟩
                                    isplitr
                                    · rw [Hrep50, _root_.Perennial.PqGoose.decodeBare_val hd50]; iexact Hv50
                                    isplitr
                                    · iexists g54; isplitr; iexact Hg54; ipureintro; exact Hfa54
                                    isplitr
                                    · iexists g56; isplitr; iexact Hg56; iexact Hr56
                                    isplitr
                                    · iexists g64; isplitr; iexact Hg64; ipureintro; exact Hfa64
                                    isplitr
                                    · iexists g70; isplitr; iexact Hg70; ipureintro; exact Hfa70
                                    iexists []; isplitr; iexact Hg72; ipureintro; exact Hfa72
                                  subst Hee
                                  try wp_auto
                                  iapply HΦ
                                  simp only [ReadOut, hs]
                                  isplitr
                                  · ipureintro; trivial
                                  isplitr
                                  · iexists eds
                                    isplitr; iexact Henc
                                    rw [show _root_.PqChain.Wire.CommitmentSignedTlvs.records r =
                                      ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 from rfl]
                                    iexact Herep
                                  iunfold CsigQ
                                  iexists _
                                  isplitr
                                  · iexact Hm
                                  iunfold CsigRep
                                  isplitr
                                  · ipureintro; exact ⟨Hrep2, Hrep58, rfl⟩
                                  isplitr
                                  · rw [Hrep50, _root_.Perennial.PqGoose.decodeBare_val hd50]; iexact Hv50
                                  isplitr
                                  · iexists g54; isplitr; iexact Hg54; ipureintro; exact Hfa54
                                  isplitr
                                  · iexists g56; isplitr; iexact Hg56; iexact Hr56
                                  isplitr
                                  · iexists g64; isplitr; iexact Hg64; ipureintro; exact Hfa64
                                  isplitr
                                  · iexists g70; isplitr; iexact Hg70; ipureintro; exact Hfa70
                                  iexists []; isplitr; iexact Hg72; ipureintro; exact Hfa72
                                | some q72 =>
                                  simp only [LookupOut, hf72]
                                  icases Hlu72 with ⟨⟨%Hok72, %Hty72⟩, #Hv72⟩
                                  subst Hok72
                                  try wp_auto
                                  wp_apply (wpDecodePreSigs Errorf rd72.Value' q72.value.1) $$ [] as %x72 %f72 Hx72
                                  · isplitr; iexact Henv; iexact Hv72
                                  cases hd72 : _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.PreSig) q72.value.1 with
                                  | none =>
                                    simp only [PreSigsOut, hd72]
                                    icases Hx72 with %Hf72
                                    cases f72 with
                                    | nil => exact absurd rfl Hf72
                                    | ok ie => ?_
                                    try wp_auto
                                    iapply HΦ

                                    have hn : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = none := by
                                      simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                                      rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, hlk64, hlk70, _root_.PqGoose.Wire.Csig.lookupList_eq 72 _ rs, hf72]
                                      simp only [hd72, Option.map_none]
                                      try rfl
                                    simp only [ReadOut, hn]
                                    ipureintro; exact Hf72
                                  | some l72 =>
                                    simp only [PreSigsOut, hd72]
                                    icases Hx72 with ⟨%Hf72, %g72, #Hg72, %Hfa72⟩
                                    subst Hf72
                                    have hlk72 : _root_.PqChain.Wire.Field.lookupList 72 _root_.PqChain.Wire.PreSig rs = some ⟨l72⟩ := by
                                      rw [_root_.PqGoose.Wire.Csig.lookupList_eq 72 _ rs, hf72]
                                      simp only [hd72, Option.map_some]
                                      try rfl
                                    try wp_auto
                                    imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
                                    try wp_auto
                                    let r : _root_.PqChain.Wire.CommitmentSignedTlvs shape :=
                                      ⟨⟨a2⟩, ⟨a50⟩, ⟨⟨b52, hb52⟩⟩, ⟨a54⟩, ⟨a56⟩, ⟨a58⟩, ⟨a64⟩, ⟨l70⟩, ⟨l72⟩⟩
                                    have hs : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).ofRecords rs = some r := by
                                      simp only [_root_.PqChain.Wire.CommitmentSignedTlvs.schema]
                                      rw [hlk2, hlk50, hlk52, hlk54, hlk56, hlk58, hlk64, hlk70, hlk72]
                                      rfl
                                    wp_apply (wpCsigRecords Errorf shape sh m _ r) $$ [] as %enc %ee ⟨%Hee, %eds, #Henc, #Herep⟩
                                    · isplitr; iexact Henv
                                      isplitr; iexact Hsh
                                      isplitr; iexact Hm
                                      iunfold CsigRep
                                      isplitr
                                      · ipureintro; exact ⟨Hrep2, Hrep58, rfl⟩
                                      isplitr
                                      · rw [Hrep50, _root_.Perennial.PqGoose.decodeBare_val hd50]; iexact Hv50
                                      isplitr
                                      · iexists g54; isplitr; iexact Hg54; ipureintro; exact Hfa54
                                      isplitr
                                      · iexists g56; isplitr; iexact Hg56; iexact Hr56
                                      isplitr
                                      · iexists g64; isplitr; iexact Hg64; ipureintro; exact Hfa64
                                      isplitr
                                      · iexists g70; isplitr; iexact Hg70; ipureintro; exact Hfa70
                                      iexists g72; isplitr; iexact Hg72; ipureintro; exact Hfa72
                                    subst Hee
                                    try wp_auto
                                    iapply HΦ
                                    simp only [ReadOut, hs]
                                    isplitr
                                    · ipureintro; trivial
                                    isplitr
                                    · iexists eds
                                      isplitr; iexact Henc
                                      rw [show _root_.PqChain.Wire.CommitmentSignedTlvs.records r =
                                        ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 from rfl]
                                      iexact Herep
                                    iunfold CsigQ
                                    iexists _
                                    isplitr
                                    · iexact Hm
                                    iunfold CsigRep
                                    isplitr
                                    · ipureintro; exact ⟨Hrep2, Hrep58, rfl⟩
                                    isplitr
                                    · rw [Hrep50, _root_.Perennial.PqGoose.decodeBare_val hd50]; iexact Hv50
                                    isplitr
                                    · iexists g54; isplitr; iexact Hg54; ipureintro; exact Hfa54
                                    isplitr
                                    · iexists g56; isplitr; iexact Hg56; iexact Hr56
                                    isplitr
                                    · iexists g64; isplitr; iexact Hg64; ipureintro; exact Hfa64
                                    isplitr
                                    · iexists g70; isplitr; iexact Hg70; ipureintro; exact Hfa70
                                    iexists g72; isplitr; iexact Hg72; ipureintro; exact Hfa72


/-- The package variable `commitmentSignedKnown` holds the schema's known
types. -/
noncomputable def CsigKnownVar (shape : _root_.PqChain.Wire.Shape) : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.commitmentSignedKnown ↦□ ksl ∗
    ksl ↦*□ (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).known.map UInt64.toBitVec)

instance CsigKnownVar_persistent (shape : _root_.PqChain.Wire.Shape) :
    Persistent (CsigKnownVar (GF := GF) shape) := by
  unfold CsigKnownVar; infer_instance

/-- `decodeCommitmentSignedTlvs(b, shape, lenient)` is `PqChain.Wire`'s
strict or lenient decoder of the set for the shape, as `lenient` says. -/
theorem wpCsigDecodeBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (shape : _root_.PqChain.Wire.Shape) (sh : GoSlice)
    (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ CsigKnownVar shape ∗ sh ↦*□ shape.1.map htlcKindByte ∗ b ↦*□ bs : IProp GF) }}
      (App (App (App (Val #(functions pqwire.decodeCommitmentSignedTlvs [])) (Val #b)) (Val #sh))
        (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeOut (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape) lenient
          (CsigQ shape mp) bs err }} := by
  wp_start as ⟨#Henv, Hknown, #Hsh, #Hb⟩
  iunfold CsigKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  wp_auto
  imod (typedPointsto_dfractional shape_ptr _).dfractional_persist (DFrac.own 1) $$ shape with #Hshp
  imod (typedPointsto_dfractional m_ptr _).dfractional_persist (DFrac.own 1) $$ m with #Hmp
  wp_apply (wpDecodeWith Errorf (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape)
    iprop(WireEnv ∗ sh ↦*□ shape.1.map htlcKindByte ∗ «$r0_ptr» ↦ zero_val pqwire.CommitmentSignedTlvs)
    (CsigQ shape «$r0_ptr») b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      imodintro
      iintro %Φ' ⟨HP, #Hrs, #Hrep⟩ HΦ'
      wp_auto
      wp_apply (wpCsigFromRecords Errorf Sprintf shape sh «$r0_ptr» rsl rds rs) $$ [HP]
        as %enc %e Hro
      · isplitl [HP]; iexact HP; isplitr; iexact Hrs; iexact Hrep
      try wp_auto
      iapply HΦ'
      iexact Hro
    isplitr; iexact Henv
    isplitr; iexact Hsh
    iexact «$r0»
  unfold DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape)
      lenient (toU8 bs) with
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

/-- `DecodeCommitmentSignedTlvs(b, shape)` is `PqChain.Wire`'s strict
decoder of the set for the shape. -/
theorem wpDecodeCommitmentSignedTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (shape : _root_.PqChain.Wire.Shape) (sh : GoSlice)
    (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ CsigKnownVar shape ∗ sh ↦*□ shape.1.map htlcKindByte ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.DecodeCommitmentSignedTlvs [])) (Val #b)) (Val #sh))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (CsigQ shape mp)
          ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).decode (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hsh, #Hb⟩
  wp_auto
  wp_apply (wpCsigDecodeBy Errorf Sprintf shape sh b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; isplitr; iexact Hsh; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeCommitmentSignedTlvsLenient(b, shape)` is `PqChain.Wire`'s lenient
decoder of the set for the shape. -/
theorem wpDecodeCommitmentSignedTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (shape : _root_.PqChain.Wire.Shape) (sh : GoSlice)
    (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ CsigKnownVar shape ∗ sh ↦*□ shape.1.map htlcKindByte ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.DecodeCommitmentSignedTlvsLenient [])) (Val #b)) (Val #sh))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (CsigQ shape mp)
          ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hsh, #Hb⟩
  wp_auto
  wp_apply (wpCsigDecodeBy Errorf Sprintf shape sh b bs true) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; isplitr; iexact Hsh; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- A Go `CommitmentSigned` holds a Lean one of a shape: the two arrays hold
the Lean bytes and the TLV struct holds the Lean set. -/
noncomputable def CsMsgRep (shape : _root_.PqChain.Wire.Shape) (v : pqwire.CommitmentSigned)
    (msg : _root_.PqChain.Wire.CommitmentSigned shape) : IProp GF :=
  iprop(⌜v.ChannelID'.arr = ofU8 msg.channelId.1 ∧ v.Signature'.arr = ofU8 msg.signature.1⌝ ∗
    CsigRep shape v.TLVs' msg.tlvs)

instance CsMsgRep_persistent (shape : _root_.PqChain.Wire.Shape) (v : pqwire.CommitmentSigned)
    (msg : _root_.PqChain.Wire.CommitmentSigned shape) :
    Persistent (CsMsgRep (GF := GF) shape v msg) := by
  unfold CsMsgRep; infer_instance

/-- `(*CommitmentSigned).Encode(shape)` returns the bytes of the Lean
whole-message encoding, `toWire` then the header and stream codecs, and the
nil error. -/
theorem wpCsMsgEncode (Errorf : ErrorfContract GF) (shape : _root_.PqChain.Wire.Shape)
    (sh : GoSlice) (m : Loc) (v : pqwire.CommitmentSigned)
    (msg : _root_.PqChain.Wire.CommitmentSigned shape)
    (hlen : (_root_.PqChain.Wire.WholeCodec.encode msg).length < 2 ^ 63) :
    {{ (WireEnv ∗ sh ↦*□ shape.1.map htlcKindByte ∗ m ↦□ v ∗ CsMsgRep shape v msg : IProp GF) }}
      (App (Val (m @!! pqwire.CommitmentSigned.ty.PointerType @!! go!"Encode")) (Val #sh))
    {{ (out : GoSlice) (err : GoInterface), RET (PairV #out #err);
        ⌜err = interface.nil⌝ ∗ out ↦* ofU8 (_root_.PqChain.Wire.WholeCodec.encode msg) ∗
          ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as ⟨#Henv, #Hsh, #Hm, #Hrep⟩
  iunfold CsMsgRep at Hrep
  icases Hrep with ⟨%h, #Htl⟩
  obtain ⟨hc, hs⟩ := h
  icases (pqwire.CommitmentSigned.CommitmentSigned_access_load_TLVs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hft, -⟩
  wp_auto
  wp_apply (wpCsigEncode Errorf shape sh _ v.TLVs' msg.tlvs) $$ [] as %tl %e ⟨%He, Htlb, Htlc⟩
  · isplitr; iexact Henv; isplitr; iexact Hsh; isplitr; iexact Hft; iexact Htl
  subst He
  try wp_auto
  ihave %Htll := ownSlice_len $$ Htlb
  rw [_root_.PqGoose.Wire.Csig.msg_encode, show _root_.PqChain.Wire.WholeCodec.encode msg.tlvs =
    (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).encode msg.tlvs from rfl] at hlen
  simp only [List.length_append, length_ofU8] at Htll hlen
  have htl : sint.Z tl.len + 100 < 2 ^ 63 := by
    have := msg.channelId.2; have := msg.signature.2
    simp [_root_.PqChain.Wire.U16.encode_length] at hlen
    rw [show sint.nat tl.len = (sint.Z tl.len).toNat from rfl] at Htll
    omega
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 100 + tl.len) (by
    constructor
    · decide
    · rw [show sint.Z (W64 100 + tl.len) = 100 + sint.Z tl.len by word]; word)) as %sl0 ⟨Hsl, Hcap, -⟩
  try wp_auto
  iunfold WireEnv at Henv
  icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, -, -, -, -, -, -, -, -, -, -, -, #Hbin⟩
  wp_apply (wpBigEndianAppendUint16 sl0 _ (W16 132)) $$ [Hsl Hcap] as %b1 ⟨Hsl, Hcap⟩
  · iframe
  try wp_auto
  icases (pqwire.CommitmentSigned.CommitmentSigned_access_load_ChannelID (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf0, -⟩
  wp_apply (wpAppendArray (GF := GF) b1 _ _ 32 _ (by rw [hc]; simp [msg.channelId.2]))
    $$ [Hsl Hcap] as %b2 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf0
  try wp_auto
  icases (pqwire.CommitmentSigned.CommitmentSigned_access_load_Signature (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  wp_apply (wpAppendArray (GF := GF) b2 _ _ 64 _ (by rw [hs]; simp [msg.signature.2]))
    $$ [Hsl Hcap] as %b3 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf1
  try wp_auto
  wp_apply (wpBigEndianAppendUint16 b3 _ (W16 0)) $$ [Hsl Hcap] as %b4 ⟨Hsl, Hcap⟩
  · iframe
  try wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) b4 _ _ _ (DFrac.own 1))
    $$ [Hsl Hcap Htlb] as %b5 ⟨Hsl, Hcap, -⟩
  · iframe
  try wp_auto
  iapply HΦ
  have e132 := sigs_u16_enc 132 (by norm_num) (by norm_num)
  have e0 := sigs_u16_enc 0 (by norm_num) (by norm_num)
  rw [_root_.PqGoose.Wire.Csig.msg_encode, show _root_.PqChain.Wire.WholeCodec.encode msg.tlvs =
    (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).encode msg.tlvs from rfl]
  simp only [ofU8_append, e132, e0, ← hc, ← hs, List.replicate_zero, List.nil_append]
  iframe

/-- What a decoded `CommitmentSigned` gives back: ownership of a fresh struct
that holds the Lean message. -/
noncomputable def CsMsgQ (shape : _root_.PqChain.Wire.Shape) (mp : Loc)
    (msg : _root_.PqChain.Wire.CommitmentSigned shape) : IProp GF :=
  iprop(∃ v, mp ↦ v ∗ CsMsgRep shape v msg)

/-- `DecodeCommitmentSigned(b, shape)` returns what the Lean whole-message
decoder returns: the header codec, `ofWire`'s checks of the type and
`num_htlcs`, and the strict stream decoder for the shape. -/
theorem wpDecodeCommitmentSigned [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (shape : _root_.PqChain.Wire.Shape) (sh : GoSlice)
    (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ CsigKnownVar shape ∗ sh ↦*□ shape.1.map htlcKindByte ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.DecodeCommitmentSigned [])) (Val #b)) (Val #sh))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (CsMsgQ shape mp)
          (_root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.CommitmentSigned shape)
            (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hsh, #Hb⟩
  ihave %Hl := ownSlice_len $$ Hb
  ihave %Hwf := ownSlice_wf $$ Hb
  ihave #Henv2 : (WireEnv (GF := GF)) $$ []
  · iexact Henv
  iunfold WireEnv at Henv2
  icases Henv2 with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, #HeS, -, -, -, -, #HeB, -, -, #Hfmt, -, #Hbin⟩
  wp_auto
  have hbl : (bs.length : Int) = sint.Z b.len := by
    rw [Hl.1, show sint.nat b.len = (sint.Z b.len).toNat from rfl]; omega
  by_cases hshort : bs.length < 100
  · rw [decide_eq_true (by rw [← hbl, show sint.Z (W64 100) = 100 from rfl]; omega)]
    try wp_auto
    call_errorf
    iapply HΦ
    simp only [DecodeResult, _root_.PqGoose.Wire.Csig.msg_decode_short (shape := shape) (toU8 bs)
      (by simpa using hshort)]
    ipureintro; exact He0
  rw [decide_eq_false (by rw [← hbl, show sint.Z (W64 100) = 100 from rfl]; omega)]
  try wp_auto
  obtain ⟨a0, a1, n0, n1, cid, sig, tl, hc, hs, hu⟩ :=
    _root_.PqGoose.Wire.Csig.split100 (toU8 bs) (by simp; omega)
  have hbs : bs = ofU8 (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl)) := by rw [← hu, ofU8_toU8]
  subst hbs
  rw [toU8_ofU8, _root_.PqGoose.Wire.Csig.msg_decode a0 a1 n0 n1 cid sig tl hc hs]
  wp_apply (wp_sigs_BigEndian_Uint16 b a0.toBitVec a1.toBitVec (ofU8 (cid ++ sig ++ n0 :: n1 :: tl))
    DFrac.discard) $$ [] as %r ⟨%Hr, -⟩
  · rw [show ofU8 (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl)) =
      [a0.toBitVec, a1.toBitVec] ++ ofU8 (cid ++ sig ++ n0 :: n1 :: tl) from rfl]
    iexact Hb
  have hrz : uint.Z r = (a0.toNat * 256 + a1.toNat : Nat) := by
    rw [Hr]; simp [uint.Z]
  try wp_auto
  by_cases ht : a0.toNat * 256 + a1.toNat = 132
  · rw [decide_eq_true (show r = W16 132 by
      apply BitVec.eq_of_toNat_eq
      have : (uint.Z r) = 132 := by rw [hrz, ht]; rfl
      simp [uint.Z] at this; simp; omega)]
    try wp_auto
    have hlen : (ofU8 (a0 :: a1 :: (cid ++ sig ++ n0 :: n1 :: tl))).length = tl.length + 100 := by
      simp [hc, hs]; omega
    have hbl2 : sint.Z b.len = tl.length + 100 := by
      have := hbl; rw [hlen] at this; push_cast at this; omega
    have Hb1 : 0 ≤ sint.Z (W64 98) ∧ sint.Z (W64 98) ≤ sint.Z (W64 100) ∧
        sint.Z (W64 100) ≤ sint.Z b.cap := by
      refine ⟨by decide, by decide, ?_⟩
      rw [show sint.Z (W64 100) = 100 from rfl]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true Hb1)]
    have hw := window_nat (GF := GF) b _ 98 100 (by norm_num) (by norm_num) (by rw [hlen]; omega)
    rw [_root_.PqGoose.Wire.Csig.sub_num a0 a1 n0 n1 cid sig tl hc hs] at hw
    ihave #Hw := hw $$ Hb
    wp_apply (wp_sigs_BigEndian_Uint16 _ n0.toBitVec n1.toBitVec [] DFrac.discard) $$ [] as %r2 ⟨%Hr2, -⟩
    · iexact Hw
    have hrz2 : uint.Z r2 = (n0.toNat * 256 + n1.toNat : Nat) := by
      rw [Hr2]; simp [uint.Z]
    try wp_auto
    by_cases hn : n0.toNat * 256 + n1.toNat = 0
    · rw [decide_eq_true (show r2 = W16 0 by
        apply BitVec.eq_of_toNat_eq
        have : (uint.Z r2) = 0 := by rw [hrz2, hn]; rfl
        simp [uint.Z] at this; simp; omega)]
      try wp_auto
      have Hb2 : 0 ≤ sint.Z (W64 100) ∧ sint.Z (W64 100) ≤ sint.Z b.len ∧
          sint.Z b.len ≤ sint.Z b.cap := by
        refine ⟨by decide, ?_, Hwf.2⟩
        rw [show sint.Z (W64 100) = 100 from rfl]; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true Hb2)]
      have hsuf := suffix_nat (GF := GF) b _ 100 (by norm_num) (by rw [hlen]; omega)
      rw [_root_.PqGoose.Wire.Csig.drop_tl a0 a1 n0 n1 cid sig tl hc hs] at hsuf
      ihave #Hsuf := hsuf $$ Hb
      try wp_auto
      wp_apply (wpDecodeCommitmentSignedTlvs Errorf Sprintf shape sh _ (ofU8 tl)) $$ []
        as %mp %err Hres
      · isplitr; iexact Henv
        isplitr; iexact Hknown; isplitr; iexact Hsh; iexact Hsuf
      rw [if_pos ⟨ht, hn⟩, show _root_.PqChain.Wire.WholeCodec.decode
        (α := _root_.PqChain.Wire.CommitmentSignedTlvs shape) tl =
        (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).decode tl from rfl]
      cases hd : (_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).decode tl with
      | none =>
        simp only [DecodeResult, toU8_ofU8, hd]
        icases Hres with %He
        cases err with
        | nil => exact absurd rfl He
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        simp only [Option.map_none]
        ipureintro; exact He
      | some tv =>
        simp only [DecodeResult, toU8_ofU8, hd]
        icases Hres with ⟨%He, HQ⟩
        subst He
        iunfold CsigQ at HQ
        icases HQ with ⟨%v, #Hmp, #Hrep⟩
        try wp_auto
        have Hb3 : 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) ≤ sint.Z (W64 34) ∧
            sint.Z (W64 34) ≤ sint.Z b.cap := by
          refine ⟨by decide, by decide, ?_⟩
          rw [show sint.Z (W64 34) = 34 from rfl]; omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true Hb3)]
        have hw3 := window_nat (GF := GF) b _ 2 34 (by norm_num) (by norm_num) (by rw [hlen]; omega)
        rw [_root_.PqGoose.Wire.Csig.sub_cid a0 a1 n0 n1 cid sig tl hc hs] at hw3
        ihave #Hw3 := hw3 $$ Hb
        icases (pqwire.CommitmentSigned.CommitmentSigned_access_store_ChannelID (GF := GF) «$r0_ptr» _
          (array.mk 32 (ofU8 cid))).access_strict $$ «$r0» with ⟨Hfld, Hclose⟩
        wp_apply (wpCopyArray (GF := GF) _ 32 (by norm_num) _ _ (ofU8 cid) (by simp [hc, hs]))
          $$ [Hfld] as %k3 Hfld
        · iframe; iexact Hw3
        ihave «$r0» := Hclose $$ Hfld
        try wp_auto
        have Hb4 : 0 ≤ sint.Z (W64 34) ∧ sint.Z (W64 34) ≤ sint.Z (W64 98) ∧
            sint.Z (W64 98) ≤ sint.Z b.cap := by
          refine ⟨by decide, by decide, ?_⟩
          rw [show sint.Z (W64 98) = 98 from rfl]; omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true Hb4)]
        have hw4 := window_nat (GF := GF) b _ 34 98 (by norm_num) (by norm_num) (by rw [hlen]; omega)
        rw [_root_.PqGoose.Wire.Csig.sub_sig a0 a1 n0 n1 cid sig tl hc hs] at hw4
        ihave #Hw4 := hw4 $$ Hb
        icases (pqwire.CommitmentSigned.CommitmentSigned_access_store_Signature (GF := GF) «$r0_ptr» _
          (array.mk 64 (ofU8 sig))).access_strict $$ «$r0» with ⟨Hfld, Hclose⟩
        wp_apply (wpCopyArray (GF := GF) _ 64 (by norm_num) _ _ (ofU8 sig) (by simp [hc, hs]))
          $$ [Hfld] as %k4 Hfld
        · iframe; iexact Hw4
        ihave Hm := Hclose $$ Hfld
        try wp_auto
        iapply HΦ
        simp only [DecodeResult, Option.map_some]
        isplitr
        · ipureintro; trivial
        iunfold CsMsgQ
        iexists _
        isplitl [Hm]
        · iexact Hm
        iunfold CsMsgRep
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        iexact Hrep
    · rw [decide_eq_false (show ¬ r2 = W16 0 by
        intro h0; apply hn
        have h00 : uint.Z r2 = 0 := by
          rw [h0]; exact (show uint.Z (W16 0) = 0 from by word)
        have h01 := hrz2.symm.trans h00
        exact_mod_cast h01)]
      try wp_auto
      call_errorf
      iapply HΦ
      rw [if_neg (fun h => hn h.2)]
      simp only [DecodeResult]
      ipureintro; exact He0
  · rw [decide_eq_false (show ¬ r = W16 132 by
      intro h0; apply ht; rw [h0] at hrz; simp [uint.Z] at hrz; omega)]
    try wp_auto
    call_errorf
    iapply HΦ
    rw [if_neg (fun h => ht h.1)]
    simp only [DecodeResult]
    ipureintro; exact He0

end

end PqGoose
end Perennial
