import PqChain.Wire.Fields
/-!
  # The TLV sets of the channel's messages

  Sections 10.3 to 10.8 and 19.7 of `docs/spec/channel.md` say which of the
  TLVs each message carries. Each set here is a record with one field per
  TLV, in type order, a `Schema` and the whole codec it gives. A field the
  spec requires is a field of the record, so a stream without it does not
  decode (rules MO7, MF5, MR2, MC9, MV4 and ME2, as far as they are about the
  bytes). The sets are written for ECC leaves enabled, as the spec's
  requirements are; with ECC leaves disabled the ECC-leaf fields would be
  absent, and that state is not modelled.

  Choices where the spec is silent:

  * `open_channel` and `accept_channel` carry the same set, and so do
    `funding_created` and `funding_signed`; one record serves each pair.
  * The two lists of PTLC claim pre-signatures, types 70 and 72, are left out
    when they are empty and must not be empty when present. The spec says
    which PTLCs they cover (rule PT18) but not whether an empty list is sent.
    Leaving them out keeps a `commitment_signed` without PTLCs the size the
    spec computes for HTLCs alone.
  * The HTLC signature lists, types 54, 56 and 64, are present even when
    empty, since rule MC9 fails a message when a field is absent.
  * `channel_reestablish`'s `turn_unfinished` (turn protocol, rule E2) has no
    type number and no stated value in the spec, so it is not modelled.
  * BOLT 2's own TLVs of these messages, such as `channel_type` and
    `upfront_shutdown_script`, are not modelled. The strict decoders reject
    them, and the lenient decoders drop the odd ones and reject the even
    ones.

  Checked claims:

  * one `Schema` for each of `open_channel`/`accept_channel`,
    `funding_created`/`funding_signed`, `channel_ready`,
    `commitment_signed`, `revoke_and_ack` and `channel_reestablish`, each
    giving a whole codec with both laws, and each with its lenient decoder.
-/

namespace PqChain.Wire

open BtcLean BtcLean.Serialize

/-! ## Lookup lemmas -/

variable {t t' : UInt64} {α β : Type}

/-- The type of a field's record is the field's type. -/
@[simp] theorem Field.toRecord_type [TlvValue α] (f : Field t α) : f.toRecord.type = t := rfl

/-- Looking a type up in a list that starts with that type's field returns
the field. -/
@[simp] theorem Field.lookup_cons_self [TlvValue α] (f : Field t α) (rs : List TlvRecord) :
    Field.lookup t α (f.toRecord :: rs) = some f := by
  simp [Field.lookup, Field.ofRecord_toRecord]

/-- Looking a type up skips a record of another type. -/
theorem Field.lookup_cons_ne [TlvValue α] (r : TlvRecord) (rs : List TlvRecord)
    (h : r.type ≠ t) : Field.lookup t α (r :: rs) = Field.lookup t α rs := by
  simp [Field.lookup, h]

/-- Looking a type up in an empty list finds nothing. -/
@[simp] theorem Field.lookup_nil [TlvValue α] : Field.lookup t α [] = none := rfl

/-- Looking a type up skips the record of a field of another type. -/
@[simp] theorem Field.lookup_toRecord_ne [TlvValue α] [TlvValue β] (g : Field t' β)
    (rs : List TlvRecord) (h : t' ≠ t) :
    Field.lookup t α (g.toRecord :: rs) = Field.lookup t α rs :=
  Field.lookup_cons_ne _ rs h

/-- Look an optional list up: absent is the empty list. -/
def Field.lookupList (t : UInt64) (β : Type) [TlvValue (BList β)] (rs : List TlvRecord) :
    Option (Field t (BList β)) :=
  match rs.find? (fun r => r.type == t) with
  | some r => Field.ofRecord r
  | none => some ⟨⟨[], by simp⟩⟩

/-- The record of an optional list: none when the list is empty. -/
def Field.optRecord [TlvValue (BList β)] (f : Field t (BList β)) : List TlvRecord :=
  if f.val.1 = [] then [] else [f.toRecord]

/-- Looking an optional list up in a list that starts with its record returns
it. -/
@[simp] theorem Field.lookupList_cons_self [TlvValue (BList β)] (f : Field t (BList β))
    (rs : List TlvRecord) : Field.lookupList t β (f.toRecord :: rs) = some f := by
  simp [Field.lookupList, Field.ofRecord_toRecord]

/-- Looking an optional list up skips a record of another type. -/
theorem Field.lookupList_cons_ne [TlvValue (BList β)] (r : TlvRecord) (rs : List TlvRecord)
    (h : r.type ≠ t) : Field.lookupList t β (r :: rs) = Field.lookupList t β rs := by
  simp [Field.lookupList, h]

/-- Looking an optional list up skips the record of a field of another type. -/
@[simp] theorem Field.lookupList_toRecord_ne [TlvValue (BList β)] [TlvValue α] (g : Field t' α)
    (rs : List TlvRecord) (h : t' ≠ t) :
    Field.lookupList t β (g.toRecord :: rs) = Field.lookupList t β rs :=
  Field.lookupList_cons_ne _ rs h

/-- Looking an optional list up in an empty list returns the empty list. -/
@[simp] theorem Field.lookupList_nil [TlvValue (BList β)] :
    Field.lookupList t β [] = some ⟨⟨[], by simp⟩⟩ := rfl

/-! ## `open_channel` and `accept_channel` -/

/-- The TLVs of `open_channel` and `accept_channel` (section 10.3). -/
structure OpenChannelTlvs where
  /-- Type 4. -/
  nextLocalNonce : NextLocalNonce
  /-- Type 40. -/
  p521ChannelKeys : P521ChannelKeysTlv
  /-- Type 42. -/
  pqChannelKeys : PqChannelKeysTlv
  /-- Type 44. -/
  perCommitmentHash : PerCommitmentHash
  /-- Type 60. -/
  nextHybridNonce : NextHybridNonce
  deriving DecidableEq

namespace OpenChannelTlvs

/-- The records, in type order. -/
def records (m : OpenChannelTlvs) : List TlvRecord :=
  [m.nextLocalNonce.toRecord, m.p521ChannelKeys.toRecord, m.pqChannelKeys.toRecord,
    m.perCommitmentHash.toRecord, m.nextHybridNonce.toRecord]

/-- The schema of the set. -/
def schema : Schema OpenChannelTlvs where
  toStream m := ⟨records m, by simp [records, Increasing]⟩
  ofRecords rs := do
    let a ← Field.lookup 4 PubNonce rs
    let b ← Field.lookup 40 P521ChannelKeys rs
    let c ← Field.lookup 42 PqChannelKeys rs
    let d ← Field.lookup 44 Hash32 rs
    let e ← Field.lookup 60 PubNonce rs
    pure ⟨a, b, c, d, e⟩
  ofRecords_toStream m := by
    simp +decide [records]
  known := [4, 40, 42, 44, 60]
  toStream_known m := by simp [records]

/-- The codec of the set. -/
instance instWholeCodecOpenChannelTlvs : WholeCodec OpenChannelTlvs := schema.codec

end OpenChannelTlvs

/-- `accept_channel` carries the same TLVs as `open_channel`. -/
abbrev AcceptChannelTlvs := OpenChannelTlvs

/-! ## `funding_created` and `funding_signed` -/

/-- The TLVs of `funding_created` and `funding_signed` (section 10.4). -/
structure FundingCreatedTlvs where
  /-- Type 2. -/
  partialSig : PartialSignatureWithNonce
  /-- Type 50. -/
  pqCommitmentSig : PqCommitmentSignature
  /-- Type 58. -/
  hybridPartialSig : HybridPartialSignatureWithNonce
  deriving DecidableEq

namespace FundingCreatedTlvs

/-- The records, in type order. -/
def records (m : FundingCreatedTlvs) : List TlvRecord :=
  [m.partialSig.toRecord, m.pqCommitmentSig.toRecord, m.hybridPartialSig.toRecord]

/-- The schema of the set. -/
def schema : Schema FundingCreatedTlvs where
  toStream m := ⟨records m, by simp [records, Increasing]⟩
  ofRecords rs := do
    let a ← Field.lookup 2 PartialSigWithNonce rs
    let b ← Field.lookup 50 ShrincsSig rs
    let c ← Field.lookup 58 PartialSigWithNonce rs
    pure ⟨a, b, c⟩
  ofRecords_toStream m := by
    simp +decide [records]
  known := [2, 50, 58]
  toStream_known m := by simp [records]

/-- The codec of the set. -/
instance instWholeCodecFundingCreatedTlvs : WholeCodec FundingCreatedTlvs := schema.codec

end FundingCreatedTlvs

/-- `funding_signed` carries the same TLVs as `funding_created`. -/
abbrev FundingSignedTlvs := FundingCreatedTlvs

/-! ## `channel_ready` -/

/-- The TLVs of `channel_ready` (section 10.5), all for the sender's
commitment 1. -/
structure ChannelReadyTlvs where
  /-- Type 4. -/
  nextLocalNonce : NextLocalNonce
  /-- Type 44. -/
  perCommitmentHash : PerCommitmentHash
  /-- Type 46. -/
  nextPqHtlcKey : NextPqHtlcKey
  /-- Type 48. -/
  nextPerCommitmentPoint : NextPerCommitmentPoint521
  /-- Type 60. -/
  nextHybridNonce : NextHybridNonce
  deriving DecidableEq

namespace ChannelReadyTlvs

/-- The records, in type order. -/
def records (m : ChannelReadyTlvs) : List TlvRecord :=
  [m.nextLocalNonce.toRecord, m.perCommitmentHash.toRecord, m.nextPqHtlcKey.toRecord,
    m.nextPerCommitmentPoint.toRecord, m.nextHybridNonce.toRecord]

/-- The schema of the set. -/
def schema : Schema ChannelReadyTlvs where
  toStream m := ⟨records m, by simp [records, Increasing]⟩
  ofRecords rs := do
    let a ← Field.lookup 4 PubNonce rs
    let b ← Field.lookup 44 Hash32 rs
    let c ← Field.lookup 46 ShrincsKey rs
    let d ← Field.lookup 48 Point521 rs
    let e ← Field.lookup 60 PubNonce rs
    pure ⟨a, b, c, d, e⟩
  ofRecords_toStream m := by
    simp +decide [records]
  known := [4, 44, 46, 48, 60]
  toStream_known m := by simp [records]

/-- The codec of the set. -/
instance instWholeCodecChannelReadyTlvs : WholeCodec ChannelReadyTlvs := schema.codec

end ChannelReadyTlvs

/-! ## `revoke_and_ack` -/

/-- The TLVs of `revoke_and_ack` (section 10.7), for the sender's next
commitment that the peer has no values for. BOLT 2's fixed
`per_commitment_secret` is not a TLV and is not here. -/
structure RevokeAndAckTlvs where
  /-- Type 22. -/
  nextLocalNonces : NextLocalNonces
  /-- Type 44. -/
  perCommitmentHash : PerCommitmentHash
  /-- Type 46. -/
  nextPqHtlcKey : NextPqHtlcKey
  /-- Type 48. -/
  nextPerCommitmentPoint : NextPerCommitmentPoint521
  /-- Type 62. -/
  nextHybridNonces : NextHybridNonces
  deriving DecidableEq

namespace RevokeAndAckTlvs

/-- The records, in type order. -/
def records (m : RevokeAndAckTlvs) : List TlvRecord :=
  [m.nextLocalNonces.toRecord, m.perCommitmentHash.toRecord, m.nextPqHtlcKey.toRecord,
    m.nextPerCommitmentPoint.toRecord, m.nextHybridNonces.toRecord]

/-- The schema of the set. -/
def schema : Schema RevokeAndAckTlvs where
  toStream m := ⟨records m, by simp [records, Increasing]⟩
  ofRecords rs := do
    let a ← Field.lookup 22 (BList FundingNonce) rs
    let b ← Field.lookup 44 Hash32 rs
    let c ← Field.lookup 46 ShrincsKey rs
    let d ← Field.lookup 48 Point521 rs
    let e ← Field.lookup 62 (BList FundingNonce) rs
    pure ⟨a, b, c, d, e⟩
  ofRecords_toStream m := by
    simp +decide [records]
  known := [22, 44, 46, 48, 62]
  toStream_known m := by simp [records]

/-- The codec of the set. -/
instance instWholeCodecRevokeAndAckTlvs : WholeCodec RevokeAndAckTlvs := schema.codec

end RevokeAndAckTlvs

/-! ## `channel_reestablish` -/

/-- The TLVs of `channel_reestablish` (section 10.8) that have type numbers.
`turn_unfinished` has none in the spec. -/
structure ChannelReestablishTlvs where
  /-- Type 22. -/
  nextLocalNonces : NextLocalNonces
  /-- Type 62. -/
  nextHybridNonces : NextHybridNonces
  deriving DecidableEq

namespace ChannelReestablishTlvs

/-- The records, in type order. -/
def records (m : ChannelReestablishTlvs) : List TlvRecord :=
  [m.nextLocalNonces.toRecord, m.nextHybridNonces.toRecord]

/-- The schema of the set. -/
def schema : Schema ChannelReestablishTlvs where
  toStream m := ⟨records m, by simp [records, Increasing]⟩
  ofRecords rs := do
    let a ← Field.lookup 22 (BList FundingNonce) rs
    let b ← Field.lookup 62 (BList FundingNonce) rs
    pure ⟨a, b⟩
  ofRecords_toStream m := by
    simp +decide [records]
  known := [22, 62]
  toStream_known m := by simp [records]

/-- The codec of the set. -/
instance instWholeCodecChannelReestablishTlvs : WholeCodec ChannelReestablishTlvs :=
  schema.codec

end ChannelReestablishTlvs

/-! ## `commitment_signed` -/

/-- The TLVs of `commitment_signed` (sections 10.6 and 19.7) for a receiver's
commitment of the given shape. -/
structure CommitmentSignedTlvs (shape : Shape) where
  /-- Type 2. -/
  partialSig : PartialSignatureWithNonce
  /-- Type 50. -/
  pqCommitmentSig : PqCommitmentSignature
  /-- Type 52. -/
  pqHtlcKey : PqHtlcKey
  /-- Type 54. -/
  p521HtlcSigs : P521HtlcSignatures shape
  /-- Type 56. -/
  pqHtlcSigs : PqHtlcSignatures
  /-- Type 58. -/
  hybridPartialSig : HybridPartialSignatureWithNonce
  /-- Type 64. -/
  hybridP521HtlcSigs : HybridP521HtlcSignatures shape
  /-- Type 70, left out when empty. -/
  claimSigs : P521PtlcClaimSignatures
  /-- Type 72, left out when empty. -/
  hybridClaimSigs : HybridP521PtlcClaimSignatures
  deriving DecidableEq

namespace CommitmentSignedTlvs

variable {shape : Shape}

/-- The records that are always present, in type order. -/
def baseRecords (m : CommitmentSignedTlvs shape) : List TlvRecord :=
  [m.partialSig.toRecord, m.pqCommitmentSig.toRecord, m.pqHtlcKey.toRecord,
    m.p521HtlcSigs.toRecord, m.pqHtlcSigs.toRecord, m.hybridPartialSig.toRecord,
    m.hybridP521HtlcSigs.toRecord]

/-- The records, in type order. -/
def records (m : CommitmentSignedTlvs shape) : List TlvRecord :=
  baseRecords m ++ m.claimSigs.optRecord ++ m.hybridClaimSigs.optRecord

/-- The types of the records strictly increase. -/
theorem records_increasing (m : CommitmentSignedTlvs shape) : Increasing (records m) := by
  unfold records baseRecords Field.optRecord Increasing
  split_ifs <;> simp

/-- The schema of the set. -/
def schema (shape : Shape) : Schema (CommitmentSignedTlvs shape) where
  toStream m := ⟨records m, records_increasing m⟩
  ofRecords rs := do
    let a ← Field.lookup 2 PartialSigWithNonce rs
    let b ← Field.lookup 50 ShrincsSig rs
    let c ← Field.lookup 52 ShrincsKey rs
    let d ← Field.lookup 54 (Sigs shape) rs
    let e ← Field.lookup 56 (BList ShrincsSig) rs
    let f ← Field.lookup 58 PartialSigWithNonce rs
    let g ← Field.lookup 64 (Sigs shape) rs
    let h ← Field.lookupList 70 PreSig rs
    let i ← Field.lookupList 72 PreSig rs
    pure ⟨a, b, c, d, e, f, g, h, i⟩
  ofRecords_toStream m := by
    obtain ⟨a, b, c, d, e, f, g, ⟨⟨h, hh⟩⟩, ⟨⟨i, hi⟩⟩⟩ := m
    unfold records baseRecords Field.optRecord
    cases h <;> cases i <;>
      simp +decide
  known := [2, 50, 52, 54, 56, 58, 64, 70, 72]
  toStream_known m := by
    unfold records baseRecords Field.optRecord
    split_ifs <;> simp

/-- The codec of the set. -/
instance instWholeCodecCommitmentSignedTlvs (shape : Shape) :
    WholeCodec (CommitmentSignedTlvs shape) :=
  (schema shape).codec

end CommitmentSignedTlvs

end PqChain.Wire
