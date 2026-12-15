import PqGoose.Wire.Set
import PqChain.Wire.Messages
/-!
  # The `channel_ready` TLV set

  `pqwire.ChannelReadyTlvs` against `PqChain.Wire.ChannelReadyTlvs`: its
  encoder returns the bytes of the Lean schema's encoding. The decoders are
  not covered: `fromRecords` copies the fields in a loop over a slice of
  `(type, destination)` pairs whose destinations alias the struct's arrays,
  and no loop invariant for that aliasing is proved yet.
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

/-- A Go `ChannelReadyTlvs` holds a Lean one: each array holds the bytes of the Lean
field. -/
def ChannelReadyRep (v : pqwire.ChannelReadyTlvs) (r : _root_.PqChain.Wire.ChannelReadyTlvs) : Prop :=
  v.NextLocalNonce'.arr = ofU8 r.nextLocalNonce.val.1 ∧
    v.PerCommitmentHash'.arr = ofU8 r.perCommitmentHash.val.1 ∧
    v.NextPqHtlcKey'.arr = ofU8 r.nextPqHtlcKey.val.1 ∧
    v.NextPerCommitmentPoint'.arr = ofU8 r.nextPerCommitmentPoint.val.1 ∧
    v.NextHybridNonce'.arr = ofU8 r.nextHybridNonce.val.1

/-- `(*ChannelReadyTlvs).records` returns Go records holding the Lean schema's records
of the set the struct holds. -/
theorem wpChannelReadyRecords (m : Loc) (v : pqwire.ChannelReadyTlvs) (r : _root_.PqChain.Wire.ChannelReadyTlvs) (h : ChannelReadyRep v r) :
    {{ (m ↦□ v : IProp GF) }}
      (App (Val #(methods pqwire.ChannelReadyTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice), RET #rsl;
        ∃ rds, rsl ↦*□ rds ∗ RecsRep rds (_root_.PqChain.Wire.ChannelReadyTlvs.schema.toStream r).1 }} := by
  wp_start as #Hm
  wp_auto
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_NextLocalNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf0, -⟩
  ihave #Hs0 := slice_array_dq (GF := GF) _ 134 v.NextLocalNonce' DFrac.discard
    (by rw [h0]; simp [r.nextLocalNonce.val.2]) $$ Hf0
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_PerCommitmentHash (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  ihave #Hs1 := slice_array_dq (GF := GF) _ 32 v.PerCommitmentHash' DFrac.discard
    (by rw [h1]; simp [r.perCommitmentHash.val.2]) $$ Hf1
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_NextPqHtlcKey (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  ihave #Hs2 := slice_array_dq (GF := GF) _ 48 v.NextPqHtlcKey' DFrac.discard
    (by rw [h2]; simp [r.nextPqHtlcKey.val.2]) $$ Hf2
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_NextPerCommitmentPoint (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf3, -⟩
  ihave #Hs3 := slice_array_dq (GF := GF) _ 67 v.NextPerCommitmentPoint' DFrac.discard
    (by rw [h3]; simp [r.nextPerCommitmentPoint.val.2]) $$ Hf3
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_NextHybridNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf4, -⟩
  ihave #Hs4 := slice_array_dq (GF := GF) _ 134 v.NextHybridNonce' DFrac.discard
    (by rw [h4]; simp [r.nextHybridNonce.val.2]) $$ Hf4
  rw [slice_arrayIndexRef_zero]
  wp_apply wpRec
  try wp_auto
  rw [slice_arrayIndexRef_zero]
  wp_apply wpRec
  try wp_auto
  rw [slice_arrayIndexRef_zero]
  wp_apply wpRec
  try wp_auto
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
  rw [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl, show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl]
  simp only [List.set_cons_succ, List.set_cons_zero]
  simp only [RecsRep, _root_.PqChain.Wire.ChannelReadyTlvs.schema,
    _root_.PqChain.Wire.ChannelReadyTlvs.records, _root_.PqChain.Wire.Field.toRecord]
  isplitr
  · ipureintro; rfl
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextLocalNonce.val) = v.NextLocalNonce'.arr
      from by rw [h0]; rfl]
    iexact Hs0
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.perCommitmentHash.val) = v.PerCommitmentHash'.arr
      from by rw [h1]; rfl]
    iexact Hs1
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextPqHtlcKey.val) = v.NextPqHtlcKey'.arr
      from by rw [h2]; rfl]
    iexact Hs2
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextPerCommitmentPoint.val) = v.NextPerCommitmentPoint'.arr
      from by rw [h3]; rfl]
    iexact Hs3
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextHybridNonce.val) = v.NextHybridNonce'.arr
      from by rw [h4]; rfl]
    iexact Hs4
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- `(*ChannelReadyTlvs).Encode` returns the bytes of `PqChain.Wire`'s encoding of the
set the struct holds. -/
theorem wpChannelReadyEncode (m : Loc) (v : pqwire.ChannelReadyTlvs) (r : _root_.PqChain.Wire.ChannelReadyTlvs) (h : ChannelReadyRep v r) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v : IProp GF) }}
      (App (Val (m @!! pqwire.ChannelReadyTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.ChannelReadyTlvs.schema.encode r) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm⟩
  wp_auto
  wp_apply (wpChannelReadyRecords m v r h) $$ Hm as %rsl ⟨%rds, #Hrs, #Hrep⟩
  try wp_auto
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hrep
  try wp_auto
  iapply HΦ
  iframe


end

end PqGoose
end Perennial
