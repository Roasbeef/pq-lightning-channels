import PqChain.Wire.Whole
import PqChain.Wire.BigSize
/-!
  # BOLT 1's TLV stream

  A TLV record is a BigSize type, a BigSize length and that many bytes of
  value. A TLV stream is records one after another to the end of the message,
  with strictly increasing types. These are BOLT 1's rules as recalled; BOLT 1
  was not re-read for this module. The rules modelled:

  * the type and the length are BigSize, and a BigSize that is not in its
    shortest form is rejected (`BigSize.decode_canonical`);
  * a length larger than the bytes that remain is rejected (`decodeBytes`);
  * a stream whose types are not strictly increasing, which includes a type
    that repeats, is rejected (`TlvStream.decode`);
  * a known type whose value does not decode, including a value of the wrong
    length, is rejected (`Field.lookup` and the value codecs);
  * an unknown even type is rejected and an unknown odd type is skipped
    (`Schema.decodeLenient`).

  The last rule cannot be part of a canonical codec, since a skipped record
  is accepted and then not re-encoded. So each message has a strict codec,
  which rejects every type it does not know and satisfies both laws, and a
  lenient decoder, which drops unknown odd records first. `decode_lenient`
  says the lenient decoder accepts whatever the strict one accepts, with the
  same result.

  A message's TLV set is a `Schema`: how a record of fields becomes a stream,
  and how a stream is read back by looking each type up. The decoder ends by
  encoding what it read and comparing with the stream it was given, so every
  schema's codec is canonical by construction, and the work in each message is
  the round trip.

  Checked claims:

  * `instCodecVarBytes`: a BigSize length and that many bytes satisfies both
    laws, and so does a TLV record (`instCodecTlvRecord`).
  * `instWholeCodecTlvStream`: a stream with strictly increasing types,
    read to the end, satisfies both laws.
  * `instCodecField`: a single typed TLV satisfies both laws.
  * `Schema.codec`: every message schema gives a whole codec.
  * `Schema.decode_lenient`: what the strict decoder accepts, the lenient
    decoder accepts with the same result.
-/

namespace PqChain.Wire

open BtcLean BtcLean.Serialize

/-! ## Length-prefixed bytes -/

/-- A byte string short enough for a BigSize length. -/
abbrev VarBytes := { bs : List UInt8 // bs.length < 2 ^ 64 }

/-- Read a BigSize length and then that many bytes. -/
def decodeVarBytes (bs : List UInt8) : Option (VarBytes × List UInt8) := do
  let (n, rest) ← BigSize.decode bs
  let (v, rest') ← decodeBytes n.toNat rest
  return (⟨v.1, by rw [v.2]; exact n.toNat_lt⟩, rest')

/-- A BigSize length and then the bytes. -/
def encodeVarBytes (v : VarBytes) : List UInt8 :=
  BigSize.encode (UInt64.ofNat v.1.length) ++ v.1

/-- The codec of a length-prefixed byte string. -/
instance instCodecVarBytes : Codec VarBytes where
  encode := encodeVarBytes
  decode := decodeVarBytes
  decode_encode v rest := by
    have hn : (UInt64.ofNat v.1.length).toNat = v.1.length := by
      rw [UInt64.toNat_ofNat_of_lt' v.2]
    simp [encodeVarBytes, decodeVarBytes, BigSize.decode_encode, hn, decodeBytes]
  decode_canonical bs v rest h := by
    simp only [decodeVarBytes, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨n, r⟩, hd, ⟨b, r'⟩, hb, hv⟩ := h
    simp only [Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    have h1 := BigSize.decode_canonical bs n r hd
    have h2 := Codec.decode_canonical (α := Bytes n.toNat) r b r' hb
    have hlen : b.1.length = n.toNat := b.2
    have hn : UInt64.ofNat b.1.length = n := by rw [hlen]; exact UInt64.ofNat_toNat
    simp only [encodeVarBytes, hn, h1, h2, List.append_assoc]
    rfl

/-- The encoding of a length-prefixed byte string is its length's BigSize and
the bytes. -/
theorem encodeVarBytes_length (v : VarBytes) :
    (Codec.encode v).length = BigSize.len v.1.length + v.1.length := by
  show (encodeVarBytes v).length = _
  have hn : (UInt64.ofNat v.1.length).toNat = v.1.length := UInt64.toNat_ofNat_of_lt' v.2
  simp [encodeVarBytes, BigSize.encode_length, hn]

/-! ## Records -/

/-- One TLV record: a type and a value. -/
structure TlvRecord where
  /-- The type. -/
  type : UInt64
  /-- The value, with its length. -/
  value : VarBytes
  deriving DecidableEq, Repr

/-- A record is its type and its length-prefixed value. -/
def TlvRecord.equiv : TlvRecord ≃ BigSizeNum × VarBytes where
  toFun r := (⟨r.type⟩, r.value)
  invFun p := ⟨p.1.val, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The codec of a TLV record: BigSize type, BigSize length, value. -/
instance instCodecTlvRecord : Codec TlvRecord := Codec.ofEquiv TlvRecord.equiv inferInstance

/-- A record's encoding is its type's BigSize, then its value with its length. -/
theorem TlvRecord.encode_eq (r : TlvRecord) :
    Codec.encode r = BigSize.encode r.type ++ Codec.encode r.value := rfl

/-- The length of a record's encoding. -/
theorem TlvRecord.encode_length (r : TlvRecord) :
    (Codec.encode r).length =
      BigSize.len r.type.toNat + BigSize.len r.value.1.length + r.value.1.length := by
  rw [TlvRecord.encode_eq, List.length_append, BigSize.encode_length, encodeVarBytes_length,
    Nat.add_assoc]

/-- A record's encoding is never empty, since its type takes at least a byte. -/
theorem TlvRecord.encode_ne_nil (r : TlvRecord) : Codec.encode r ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [TlvRecord.encode_length] at this
  simp only [BigSize.len, List.length_nil] at this
  split_ifs at this <;> omega

/-! ## Streams -/

/-- The types of a list of records are strictly increasing. -/
def Increasing (rs : List TlvRecord) : Prop :=
  rs.Pairwise fun a b => a.type < b.type

/-- Whether the types are strictly increasing can be decided. -/
instance instDecidableIncreasing (rs : List TlvRecord) : Decidable (Increasing rs) := by
  unfold Increasing; infer_instance

/-- A TLV stream: records with strictly increasing types. -/
abbrev TlvStream := { rs : List TlvRecord // Increasing rs }

/-- Read records to the end of the input, and reject the stream unless the
types strictly increase. -/
def TlvStream.decode (bs : List UInt8) : Option TlvStream :=
  match decodeMany (α := TlvRecord) bs with
  | none => none
  | some rs => if h : Increasing rs then some ⟨rs, h⟩ else none

/-- The codec of a TLV stream, which runs to the end of its input. -/
instance instWholeCodecTlvStream : WholeCodec TlvStream where
  encode s := encodeMany s.1
  decode := TlvStream.decode
  decode_encode s := by
    simp [TlvStream.decode, decodeMany_encodeMany TlvRecord.encode_ne_nil, s.2]
  decode_canonical bs s h := by
    unfold TlvStream.decode at h
    split at h
    · cases h
    · rename_i rs hrs
      split at h
      · cases h
        exact decodeMany_canonical bs rs hrs
      · cases h

/-- The length of a stream's encoding is the sum of its records'. -/
theorem TlvStream.encode_length (s : TlvStream) :
    (WholeCodec.encode s).length =
      (s.1.map fun r => (Codec.encode r).length).sum :=
  encodeMany_length s.1

/-! ## Values and typed fields -/

/-- The codec of a TLV value: a whole codec whose encodings are short enough
for a BigSize length. -/
class TlvValue (α : Type) extends WholeCodec α where
  /-- An encoding fits a BigSize length. -/
  encode_length_lt : ∀ a : α, (encode a).length < 2 ^ 64

/-- A fixed-width prefix codec, read to the end, is a TLV value. -/
@[reducible] def TlvValue.ofFixed (α : Type) [Codec α] (n : Nat)
    (hlen : ∀ a : α, (Codec.encode a).length = n) (hn : n < 2 ^ 64) : TlvValue α :=
  { WholeCodec.ofCodec α with
    encode_length_lt := fun a => lt_of_eq_of_lt (hlen a) hn }

/-- The TLV of type `t` with a value of type `α`. Each TLV of the channel
spec is one of these, named in `PqChain.Wire.Fields`. -/
structure Field (t : UInt64) (α : Type) where
  /-- The value. -/
  val : α
  deriving DecidableEq, Repr

variable {t : UInt64} {α : Type}

/-- The record of a field. -/
def Field.toRecord [TlvValue α] (f : Field t α) : TlvRecord :=
  ⟨t, ⟨WholeCodec.encode f.val, TlvValue.encode_length_lt f.val⟩⟩

/-- Decode the value of a record as a field of type `t`, or fail if the type
differs or the value does not decode. -/
def Field.ofRecord [TlvValue α] (r : TlvRecord) : Option (Field t α) :=
  if r.type = t then (WholeCodec.decode r.value.1).map fun a => ⟨a⟩ else none

/-- A field's record reads back as the field. -/
theorem Field.ofRecord_toRecord [TlvValue α] (f : Field t α) :
    Field.ofRecord (t := t) f.toRecord = some f := by
  simp [Field.ofRecord, Field.toRecord, WholeCodec.decode_encode]

/-- A record that reads as a field is that field's record. -/
theorem Field.toRecord_of_ofRecord [TlvValue α] (r : TlvRecord) (f : Field t α)
    (h : Field.ofRecord r = some f) : f.toRecord = r := by
  unfold Field.ofRecord at h
  split at h
  · rename_i ht
    obtain ⟨a, ha, hf⟩ := Option.map_eq_some_iff.mp h
    subst hf
    have hv := WholeCodec.decode_canonical _ a ha
    obtain ⟨rt, ⟨rv, hrv⟩⟩ := r
    simp only at ht hv
    subst ht hv
    rfl
  · cases h

/-- The codec of a single typed TLV: its record, whose type must be `t` and
whose value must decode. -/
instance instCodecField [TlvValue α] : Codec (Field t α) where
  encode f := Codec.encode f.toRecord
  decode bs := match Codec.decode (α := TlvRecord) bs with
    | some (r, rest) => (Field.ofRecord r).map fun f => (f, rest)
    | none => none
  decode_encode f rest := by
    simp [Codec.decode_encode, Field.ofRecord_toRecord]
  decode_canonical bs f rest h := by
    split at h
    · rename_i r rest' hd
      obtain ⟨f', hf', hp⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [Codec.decode_canonical _ _ _ hd, Field.toRecord_of_ofRecord r f' hf']
    · cases h

/-- Find the record of type `t` and read it as a field. -/
def Field.lookup (t : UInt64) (α : Type) [TlvValue α] (rs : List TlvRecord) :
    Option (Field t α) :=
  match rs.find? (fun r => r.type == t) with
  | some r => Field.ofRecord r
  | none => none

/-! ## Message schemas -/

/-- A message's TLV set: how its record becomes a stream, how a stream is read
back by type, the proof that a record reads back as itself, and the types the
message knows. -/
structure Schema (R : Type) where
  /-- The stream of a record. -/
  toStream : R → TlvStream
  /-- Read a record from the records of a stream, looking each type up. -/
  ofRecords : List TlvRecord → Option R
  /-- A record's stream reads back as the record. -/
  ofRecords_toStream : ∀ r : R, ofRecords (toStream r).1 = some r
  /-- The types this message knows. -/
  known : List UInt64
  /-- A record's stream uses only known types. -/
  toStream_known : ∀ (r : R), ∀ x ∈ (toStream r).1, x.type ∈ known

namespace Schema

variable {R : Type}

/-- Read a record from a stream, and accept it only if it encodes back to
exactly that stream. This rejects any record of a type the message does not
know. -/
def ofStream (S : Schema R) (s : TlvStream) : Option R :=
  (S.ofRecords s.1).bind fun r => if (S.toStream r).1 = s.1 then some r else none

/-- The strict decoder of a message's TLV set. -/
def decode (S : Schema R) (bs : List UInt8) : Option R :=
  (WholeCodec.decode (α := TlvStream) bs).bind S.ofStream

/-- The encoder of a message's TLV set. -/
def encode (S : Schema R) (r : R) : List UInt8 :=
  WholeCodec.encode (S.toStream r)

/-- Decoding the encoding of a record returns it. -/
theorem decode_encode (S : Schema R) (r : R) : S.decode (S.encode r) = some r := by
  simp [decode, encode, WholeCodec.decode_encode, ofStream, S.ofRecords_toStream]

/-- An input the strict decoder accepts is the encoding of the record returned. -/
theorem decode_canonical (S : Schema R) (bs : List UInt8) (r : R)
    (h : S.decode bs = some r) : bs = S.encode r := by
  simp only [decode, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, hr⟩ := h
  simp only [ofStream, Option.bind_eq_some_iff] at hr
  obtain ⟨r', _, hr'⟩ := hr
  split at hr'
  · rename_i heq
    cases hr'
    rw [WholeCodec.decode_canonical bs s hs, encode]
    exact congrArg _ (Subtype.ext heq.symm)
  · cases hr'

/-- The whole codec of a message's TLV set. -/
@[reducible] def codec (S : Schema R) : WholeCodec R where
  encode := S.encode
  decode := S.decode
  decode_encode := S.decode_encode
  decode_canonical := S.decode_canonical

/-- The lenient decoder: reject a stream with an unknown even type, drop the
records of unknown odd types, and decode what is left strictly. -/
def decodeLenient (S : Schema R) (bs : List UInt8) : Option R :=
  (WholeCodec.decode (α := TlvStream) bs).bind fun s =>
    if s.1.all (fun x => x.type ∈ S.known || x.type % 2 == 1) then
      S.ofStream ⟨s.1.filter (fun x => x.type ∈ S.known), s.2.filter _⟩
    else none

/-- The lenient decoder accepts whatever the strict decoder accepts, with the
same result. -/
theorem decode_lenient (S : Schema R) (bs : List UInt8) (r : R)
    (h : S.decode bs = some r) : S.decodeLenient bs = some r := by
  have hcanon := S.decode_canonical bs r h
  subst hcanon
  have hall : ∀ x ∈ (S.toStream r).1, x.type ∈ S.known := S.toStream_known r
  have hfilter : (S.toStream r).1.filter (fun x => x.type ∈ S.known) = (S.toStream r).1 :=
    List.filter_eq_self.mpr (fun x hx => by simpa using hall x hx)
  have hall' : (S.toStream r).1.all (fun x => x.type ∈ S.known || x.type % 2 == 1) = true := by
    rw [List.all_eq_true]
    intro x hx
    simp [hall x hx]
  simp only [decodeLenient, encode, WholeCodec.decode_encode, Option.bind_some, hall',
    ite_true]
  have hs : (⟨(S.toStream r).1.filter (fun x => x.type ∈ S.known), (S.toStream r).2.filter _⟩ :
      TlvStream) = S.toStream r := Subtype.ext hfilter
  rw [hs]
  simp [ofStream, S.ofRecords_toStream]

end Schema

end PqChain.Wire
