import PqChain.Wire.Fields
/-!
  # The TLV sets of the channel's messages

  Sections 4 to 9 of `docs/spec/02-funding-and-messages.md` and section 4 of
  `docs/spec/04-ptlcs.md` say which of the TLVs each message carries. Each set
  here is a record with one field per TLV, in type order, a `Schema` and the
  whole codec it gives. A field the spec requires is a field of the record, so
  a stream without it does not decode (rules MO7, MF5, MR2, MC9, MV4 and ME2,
  as far as they are about the bytes). The sets are written for ECC leaves
  enabled, as the spec's requirements are; with ECC leaves disabled the
  ECC-leaf fields would be absent, and that state is not modelled.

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
  * In `closing_complete` and `closing_sig` each of the six signature fields
    is optional on its own. Which of the three closing transactions a node
    signs depends on the outputs, and that a transaction's ECC-leaf signature
    and its hybrid set come together (rule CL2) is a check of the receiver
    against the transaction, not of the bytes.
  * BOLT 2's own TLVs of these messages, such as `channel_type` and
    `upfront_shutdown_script`, are not modelled. The strict decoders reject
    them, and the lenient decoders drop the odd ones and reject the even
    ones.

  Checked claims:

  * one `Schema` for each of `open_channel`/`accept_channel`,
    `funding_created`/`funding_signed`, `channel_ready`,
    `commitment_signed`, `revoke_and_ack`, `channel_reestablish`, `shutdown`,
    `closing_complete` and `closing_sig`, each giving a whole codec with both
    laws, and each with its lenient decoder.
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

/-- Look an optional field up: absent is `none`, and a record of the type
that does not decode fails. -/
def Field.lookupOpt (t : UInt64) (α : Type) [TlvValue α] (rs : List TlvRecord) :
    Option (Option (Field t α)) :=
  match rs.find? (fun r => r.type == t) with
  | some r => (Field.ofRecord r).map some
  | none => some none

/-- The record of an optional field: none when the field is absent. -/
def Field.recordOpt [TlvValue α] : Option (Field t α) → List TlvRecord
  | none => []
  | some f => [f.toRecord]

/-- Looking an optional field up in a list that starts with its record
returns it. -/
@[simp] theorem Field.lookupOpt_cons_self [TlvValue α] (f : Field t α) (rs : List TlvRecord) :
    Field.lookupOpt t α (f.toRecord :: rs) = some (some f) := by
  simp [Field.lookupOpt, Field.ofRecord_toRecord]

/-- Looking an optional field up skips a record of another type. -/
theorem Field.lookupOpt_cons_ne [TlvValue α] (r : TlvRecord) (rs : List TlvRecord)
    (h : r.type ≠ t) : Field.lookupOpt t α (r :: rs) = Field.lookupOpt t α rs := by
  simp [Field.lookupOpt, h]

/-- Looking an optional field up skips the record of a field of another
type. -/
@[simp] theorem Field.lookupOpt_toRecord_ne [TlvValue α] [TlvValue β] (g : Field t' β)
    (rs : List TlvRecord) (h : t' ≠ t) :
    Field.lookupOpt t α (g.toRecord :: rs) = Field.lookupOpt t α rs :=
  Field.lookupOpt_cons_ne _ rs h

/-- Looking an optional field up in an empty list finds none. -/
@[simp] theorem Field.lookupOpt_nil [TlvValue α] : Field.lookupOpt t α [] = some none := rfl

/-! ## `open_channel` and `accept_channel` -/

/-- The TLVs of `open_channel` and `accept_channel` (section 5.1). -/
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

/-- The TLVs of `funding_created` and `funding_signed` (section 5.2). -/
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

/-- The TLVs of `channel_ready` (section 5.3), all for the sender's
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

/-- The TLVs of `revoke_and_ack` (section 7), for the sender's next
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

/-- The TLVs of `channel_reestablish` (section 8): the two nonce lists, and
the flag `turn_unfinished` of the turn protocol's rule E2, which is present
exactly when it is set. -/
structure ChannelReestablishTlvs where
  /-- Type 22. -/
  nextLocalNonces : NextLocalNonces
  /-- Type 62. -/
  nextHybridNonces : NextHybridNonces
  /-- Type 74, present when the sender's turn is unfinished. -/
  turnUnfinished : Option TurnUnfinished
  deriving DecidableEq

namespace ChannelReestablishTlvs

/-- The records, in type order. -/
def records (m : ChannelReestablishTlvs) : List TlvRecord :=
  [m.nextLocalNonces.toRecord, m.nextHybridNonces.toRecord] ++ Field.recordOpt m.turnUnfinished

/-- The types of the records strictly increase. -/
theorem records_increasing (m : ChannelReestablishTlvs) : Increasing (records m) := by
  obtain ⟨a, b, c⟩ := m
  cases c <;> simp [records, Field.recordOpt, Increasing]

/-- The schema of the set. -/
def schema : Schema ChannelReestablishTlvs where
  toStream m := ⟨records m, records_increasing m⟩
  ofRecords rs := do
    let a ← Field.lookup 22 (BList FundingNonce) rs
    let b ← Field.lookup 62 (BList FundingNonce) rs
    let c ← Field.lookupOpt 74 Unit rs
    pure ⟨a, b, c⟩
  ofRecords_toStream m := by
    obtain ⟨a, b, c⟩ := m
    cases c <;> simp +decide [records, Field.recordOpt]
  known := [22, 62, 74]
  toStream_known m := by
    obtain ⟨a, b, c⟩ := m
    cases c <;> simp [records, Field.recordOpt]

/-- The codec of the set. -/
instance instWholeCodecChannelReestablishTlvs : WholeCodec ChannelReestablishTlvs :=
  schema.codec

end ChannelReestablishTlvs

/-! ## `shutdown` -/

/-- The TLVs of `shutdown` (sections 4.1 and 9): the sender's closee nonce for
each funding leaf. -/
structure ShutdownTlvs where
  /-- Type 8. -/
  shutdownNonce : ShutdownNonce
  /-- Type 48. -/
  shutdownHybridNonce : ShutdownHybridNonce
  deriving DecidableEq

namespace ShutdownTlvs

/-- The records, in type order. -/
def records (m : ShutdownTlvs) : List TlvRecord :=
  [m.shutdownNonce.toRecord, m.shutdownHybridNonce.toRecord]

/-- The schema of the set. -/
def schema : Schema ShutdownTlvs where
  toStream m := ⟨records m, by simp [records, Increasing]⟩
  ofRecords rs := do
    let a ← Field.lookup 8 PubNonce rs
    let b ← Field.lookup 48 PubNonce rs
    pure ⟨a, b⟩
  ofRecords_toStream m := by
    simp +decide [records]
  known := [8, 48]
  toStream_known m := by simp [records]

/-- The codec of the set. -/
instance instWholeCodecShutdownTlvs : WholeCodec ShutdownTlvs := schema.codec

end ShutdownTlvs

/-! ## `closing_complete` -/

/-- The TLVs of `closing_complete` (sections 4.1 and 9, rules CL1 and CL2).
For each of the three closing transactions the closer may sign, the ECC-leaf
partial signature with its closer nonce and the hybrid set. -/
structure ClosingCompleteTlvs where
  /-- Type 5, `closer_no_closee`. -/
  closerNoClosee : Option (CloserSig 5)
  /-- Type 6, `no_closer_closee`. -/
  noCloserClosee : Option (CloserSig 6)
  /-- Type 7, `closer_and_closee`. -/
  closerAndClosee : Option (CloserSig 7)
  /-- Type 45, `hybrid_closer_no_closee`. -/
  hybridCloserNoClosee : Option (HybridCloserSigField 45)
  /-- Type 46, `hybrid_no_closer_closee`. -/
  hybridNoCloserClosee : Option (HybridCloserSigField 46)
  /-- Type 47, `hybrid_closer_and_closee`. -/
  hybridCloserAndClosee : Option (HybridCloserSigField 47)
  deriving DecidableEq

namespace ClosingCompleteTlvs

/-- The records, in type order. -/
def records (m : ClosingCompleteTlvs) : List TlvRecord :=
  Field.recordOpt m.closerNoClosee ++ Field.recordOpt m.noCloserClosee ++ Field.recordOpt m.closerAndClosee ++
    Field.recordOpt m.hybridCloserNoClosee ++ Field.recordOpt m.hybridNoCloserClosee ++
    Field.recordOpt m.hybridCloserAndClosee

/-- The types of the records strictly increase. -/
theorem records_increasing (m : ClosingCompleteTlvs) : Increasing (records m) := by
  obtain ⟨a, b, c, d, e, f⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [records, Field.recordOpt, Increasing]

/-- The schema of the set. -/
def schema : Schema ClosingCompleteTlvs where
  toStream m := ⟨records m, records_increasing m⟩
  ofRecords rs := do
    let a ← Field.lookupOpt 5 PartialSigWithNonce rs
    let b ← Field.lookupOpt 6 PartialSigWithNonce rs
    let c ← Field.lookupOpt 7 PartialSigWithNonce rs
    let d ← Field.lookupOpt 45 HybridCloserSig rs
    let e ← Field.lookupOpt 46 HybridCloserSig rs
    let f ← Field.lookupOpt 47 HybridCloserSig rs
    pure ⟨a, b, c, d, e, f⟩
  ofRecords_toStream m := by
    obtain ⟨a, b, c, d, e, f⟩ := m
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp +decide [records, Field.recordOpt]
  known := [5, 6, 7, 45, 46, 47]
  toStream_known m := by
    obtain ⟨a, b, c, d, e, f⟩ := m
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp [records, Field.recordOpt]

/-- The codec of the set. -/
instance instWholeCodecClosingCompleteTlvs : WholeCodec ClosingCompleteTlvs := schema.codec

end ClosingCompleteTlvs

/-! ## `closing_sig` -/

/-- The TLVs of `closing_sig` (sections 4.1 and 9, rules CL1 and CL2). For the
closing transaction the closee signs, the ECC-leaf partial signature and the
hybrid set, and the closee's next nonce for each funding leaf. -/
structure ClosingSigTlvs where
  /-- Type 5, `closer_no_closee`. -/
  closerNoClosee : Option (CloseeSig 5)
  /-- Type 6, `no_closer_closee`. -/
  noCloserClosee : Option (CloseeSig 6)
  /-- Type 7, `closer_and_closee`. -/
  closerAndClosee : Option (CloseeSig 7)
  /-- Type 22, `next_closee_nonce`. -/
  nextCloseeNonce : NextCloseeNonce
  /-- Type 45, `hybrid_closer_no_closee`. -/
  hybridCloserNoClosee : Option (HybridCloseeSigField 45)
  /-- Type 46, `hybrid_no_closer_closee`. -/
  hybridNoCloserClosee : Option (HybridCloseeSigField 46)
  /-- Type 47, `hybrid_closer_and_closee`. -/
  hybridCloserAndClosee : Option (HybridCloseeSigField 47)
  /-- Type 62, `next_closee_hybrid_nonce`. -/
  nextCloseeHybridNonce : NextCloseeHybridNonce
  deriving DecidableEq

namespace ClosingSigTlvs

/-- The records, in type order. -/
def records (m : ClosingSigTlvs) : List TlvRecord :=
  Field.recordOpt m.closerNoClosee ++ Field.recordOpt m.noCloserClosee ++ Field.recordOpt m.closerAndClosee ++
    [m.nextCloseeNonce.toRecord] ++ Field.recordOpt m.hybridCloserNoClosee ++
    Field.recordOpt m.hybridNoCloserClosee ++ Field.recordOpt m.hybridCloserAndClosee ++
    [m.nextCloseeHybridNonce.toRecord]

/-- The types of the records strictly increase. -/
theorem records_increasing (m : ClosingSigTlvs) : Increasing (records m) := by
  obtain ⟨a, b, c, n, d, e, f, n'⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [records, Field.recordOpt, Increasing]

/-- The schema of the set. -/
def schema : Schema ClosingSigTlvs where
  toStream m := ⟨records m, records_increasing m⟩
  ofRecords rs := do
    let a ← Field.lookupOpt 5 PartialSig rs
    let b ← Field.lookupOpt 6 PartialSig rs
    let c ← Field.lookupOpt 7 PartialSig rs
    let n ← Field.lookup 22 PubNonce rs
    let d ← Field.lookupOpt 45 HybridCloseeSig rs
    let e ← Field.lookupOpt 46 HybridCloseeSig rs
    let f ← Field.lookupOpt 47 HybridCloseeSig rs
    let n' ← Field.lookup 62 PubNonce rs
    pure ⟨a, b, c, n, d, e, f, n'⟩
  ofRecords_toStream m := by
    obtain ⟨a, b, c, n, d, e, f, n'⟩ := m
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp +decide [records, Field.recordOpt]
  known := [5, 6, 7, 22, 45, 46, 47, 62]
  toStream_known m := by
    obtain ⟨a, b, c, n, d, e, f, n'⟩ := m
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp [records, Field.recordOpt]

/-- The codec of the set. -/
instance instWholeCodecClosingSigTlvs : WholeCodec ClosingSigTlvs := schema.codec

end ClosingSigTlvs

/-! ## `commitment_signed` -/

/-- The TLVs of `commitment_signed` (section 6, and section 4 of document 4) for a receiver's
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
