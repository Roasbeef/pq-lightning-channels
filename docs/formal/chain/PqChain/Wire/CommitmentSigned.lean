import PqChain.Wire.Messages
/-!
  # The whole `commitment_signed` message and its size

  A Lightning message is a two-byte type, the fixed fields and a TLV stream,
  and the transport carries at most 65,535 bytes of it (BOLT 1 and BOLT 8,
  recalled and not re-read). The size bound in rule MC7 of
  `docs/spec/02-funding-and-messages.md` is about the whole message, so this
  module models the whole `commitment_signed`: type 132, BOLT 2's `channel_id`, `signature` and
  `num_htlcs` (recalled from BOLT 2, not re-read), and the TLV set of
  `PqChain.Wire.Messages`.

  Rule MC1 has the sender set `signature` to zero bytes and `num_htlcs` to 0,
  and section 4 of that document has the receiver ignore `signature`. The model reads
  "zero bytes" as 64 bytes of value zero, since the field is fixed-width, so
  the field still takes 64 bytes. The decoder keeps whatever 64 bytes it is
  given, which is what ignoring the field means, and rejects a `num_htlcs`
  other than 0, since BOLT 2's 64-byte HTLC signatures would follow it and
  the spec gives them no meaning.

  `encode_length` gives the size of any `commitment_signed` from its fields.
  `csLen` is that size as a function of the counts and the SHRINCS signature
  sizes, and `encode_length_eq_csLen` connects the two. The figures of the
  spec are then statements about `csLen`, checked in `PqChain.Wire.Sizes`.

  Checked claims:

  * `instWholeCodecCommitmentSigned`: the whole message satisfies both laws.
  * `encode_length`: the size of a message, exactly, from its fields.
  * `encode_length_eq_csLen`: the size from the number of HTLC entries,
    the number of PTLCs the sender offered, the number of claim
    pre-signatures and the SHRINCS signature sizes.
-/

namespace PqChain.Wire

open BtcLean BtcLean.Serialize

/-- A whole codec on `α` from a whole codec on `β`, an embedding of `α` in
`β` and a partial inverse that accepts exactly the image. -/
@[reducible] def WholeCodec.ofPartial {α β : Type} [WholeCodec β] (f : α → β)
    (g : β → Option α) (hgf : ∀ a, g (f a) = some a)
    (hfg : ∀ b a, g b = some a → b = f a) : WholeCodec α where
  encode a := WholeCodec.encode (f a)
  decode bs := (WholeCodec.decode (α := β) bs).bind g
  decode_encode a := by simp [WholeCodec.decode_encode, hgf]
  decode_canonical bs a h := by
    obtain ⟨b, hb, hg⟩ := Option.bind_eq_some_iff.mp h
    rw [WholeCodec.decode_canonical bs b hb, hfg b a hg]

/-- A whole `commitment_signed` for a receiver's commitment of the given
shape. The message type and `num_htlcs` are fixed and are not fields. -/
structure CommitmentSigned (shape : Shape) where
  /-- BOLT 2's `channel_id`. -/
  channelId : Hash32
  /-- BOLT 2's `signature`, which the sender sets to zero and the receiver
  ignores. -/
  signature : Bytes 64
  /-- The TLV stream. -/
  tlvs : CommitmentSignedTlvs shape
  deriving DecidableEq

namespace CommitmentSigned

variable {shape : Shape}

/-- The message type of `commitment_signed`, 132 in BOLT 2. -/
def msgType : U16 := U16.ofNat 132

/-- The fixed fields in front of the TLV stream: type, `channel_id`,
`signature`, `num_htlcs`. -/
abbrev Header := U16 × Hash32 × Bytes 64 × U16

/-- A message as its header and its stream. -/
def toWire (m : CommitmentSigned shape) : Header × CommitmentSignedTlvs shape :=
  ((msgType, m.channelId, m.signature, U16.ofNat 0), m.tlvs)

/-- Accept a header and a stream if the type is 132 and `num_htlcs` is 0. -/
def ofWire (w : Header × CommitmentSignedTlvs shape) : Option (CommitmentSigned shape) :=
  if w.1.1 = msgType ∧ w.1.2.2.2 = U16.ofNat 0 then some ⟨w.1.2.1, w.1.2.2.1, w.2⟩ else none

/-- The codec of a whole `commitment_signed`. -/
instance instWholeCodecCommitmentSigned (shape : Shape) :
    WholeCodec (CommitmentSigned shape) :=
  WholeCodec.ofPartial toWire ofWire
    (fun m => ite_eq_left ⟨rfl, rfl⟩)
    (fun w m h => by
      obtain ⟨⟨ty, cid, sig, num⟩, t⟩ := w
      unfold ofWire at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := hc
        cases h
        simp only at h1 h2
        subst h1 h2
        rfl
      · cases h)

/-! ## Size -/

/-- The size of a TLV record of type `t` with a value of `n` bytes. -/
def tlvLen (t n : Nat) : Nat := BigSize.len t + BigSize.len n + n

/-- The size of a TLV record that is left out when its value is empty. -/
def optLen (t n : Nat) : Nat := if n = 0 then 0 else tlvLen t n

/-- A field's record is `tlvLen` of its type and its value's length. -/
theorem _root_.PqChain.Wire.Field.toRecord_encode_length {t : UInt64} {α : Type} [TlvValue α]
    (f : Field t α) :
    (Codec.encode f.toRecord).length = tlvLen t.toNat (WholeCodec.encode f.val).length := by
  rw [TlvRecord.encode_length]
  rfl

/-- A run of length-prefixed SHRINCS signatures is two bytes more than each
signature. -/
theorem shrincsSigs_length (l : BList ShrincsSig) :
    (WholeCodec.encode l).length = (l.1.map fun s => 2 + s.1.length).sum := by
  show (encodeMany l.1).length = _
  rw [encodeMany_length]
  congr 1
  exact List.map_congr_left (fun s _ => ShrincsSig.encode_length s)

/-- A run of pre-signatures is 133 bytes each. -/
theorem preSigs_length (l : BList PreSig) :
    (WholeCodec.encode l).length = 133 * l.1.length := by
  show (encodeMany l.1).length = _
  rw [encodeMany_length, List.map_congr_left (fun s _ => PreSig.encode_length s)]
  simp [Nat.mul_comm]

/-- The size of an optional list's record. -/
theorem optRecord_length {t : UInt64} (f : Field t (BList PreSig)) :
    ((f.optRecord).map fun r => (Codec.encode r).length).sum =
      optLen t.toNat (133 * f.val.1.length) := by
  unfold Field.optRecord optLen
  by_cases h : f.val.1 = []
  · simp [h]
  · have hl : f.val.1.length ≠ 0 := by simpa using h
    have : 133 * f.val.1.length ≠ 0 := by omega
    simp [h, this, Field.toRecord_encode_length, preSigs_length]

/-- The size of a whole `commitment_signed`, from its fields: 100 bytes of
type and fixed fields, then each TLV record. -/
theorem encode_length (m : CommitmentSigned shape) :
    (WholeCodec.encode m).length =
      100 + tlvLen 2 200 + tlvLen 50 m.tlvs.pqCommitmentSig.val.1.length + tlvLen 52 48 +
        tlvLen 54 (shape.1.map EntryKind.width).sum +
        tlvLen 56 (m.tlvs.pqHtlcSigs.val.1.map fun s => 2 + s.1.length).sum +
        tlvLen 58 200 + tlvLen 64 (shape.1.map EntryKind.width).sum +
        optLen 70 (133 * m.tlvs.claimSigs.val.1.length) +
        optLen 72 (133 * m.tlvs.hybridClaimSigs.val.1.length) := by
  show (Codec.encode (toWire m).1 ++ WholeCodec.encode (toWire m).2).length = _
  have hstream : (WholeCodec.encode m.tlvs).length =
      ((CommitmentSignedTlvs.records m.tlvs).map fun r => (Codec.encode r).length).sum :=
    TlvStream.encode_length _
  have hhead : (Codec.encode (toWire m).1).length = 100 := by
    show (Codec.encode msgType ++ (m.channelId.1 ++ (m.signature.1 ++
      Codec.encode (U16.ofNat 0)))).length = 100
    simp [U16.encode_length]
  rw [List.length_append, hhead]
  show 100 + (WholeCodec.encode m.tlvs).length = _
  rw [hstream]
  unfold CommitmentSignedTlvs.records CommitmentSignedTlvs.baseRecords
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
    optRecord_length, optRecord_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Field.toRecord_encode_length]
  have h2 : (WholeCodec.encode m.tlvs.partialSig.val).length = 200 :=
    PartialSigWithNonce.encode_length _
  have h58 : (WholeCodec.encode m.tlvs.hybridPartialSig.val).length = 200 :=
    PartialSigWithNonce.encode_length _
  have h52 : (WholeCodec.encode m.tlvs.pqHtlcKey.val).length = 48 :=
    Bytes.encode_length (n := 48) _
  have h50 : (WholeCodec.encode m.tlvs.pqCommitmentSig.val).length =
      m.tlvs.pqCommitmentSig.val.1.length := rfl
  have h54 : (WholeCodec.encode m.tlvs.p521HtlcSigs.val).length =
      (shape.1.map EntryKind.width).sum := Sigs.encode_length shape _
  have h64 : (WholeCodec.encode m.tlvs.hybridP521HtlcSigs.val).length =
      (shape.1.map EntryKind.width).sum := Sigs.encode_length shape _
  rw [h2, h58, h52, h50, h54, h64, shrincsSigs_length]
  simp only [UInt64.reduceToNat]
  omega

/-- The size of a `commitment_signed` as a function of: `sc`, the size of the
SHRINCS commitment signature; `sh`, the size of each SHRINCS HTLC signature;
`a`, the number of 132-byte entries in each P-521 HTLC list (HTLCs, and PTLCs
the receiver offered); `b`, the number of 133-byte entries (PTLCs the sender
offered); and `c`, the number of entries in each claim list. -/
def csLen (sc sh a b c : Nat) : Nat :=
  100 + tlvLen 2 200 + tlvLen 50 sc + tlvLen 52 48 + tlvLen 54 (132 * a + 133 * b) +
    tlvLen 56 ((2 + sh) * (a + b)) + tlvLen 58 200 + tlvLen 64 (132 * a + 133 * b) +
    optLen 70 (133 * c) + optLen 72 (133 * c)

/-- The widths of a shape add up to 132 for each plain entry and 133 for each
pre-signature. -/
theorem width_sum_count (ks : List EntryKind) :
    (ks.map EntryKind.width).sum = 132 * ks.count .plain + 133 * ks.count .pre := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    cases k <;> simp [EntryKind.width, ih] <;> omega

/-- A message whose shape has `a` plain entries and `b` pre-signatures, whose
SHRINCS commitment signature is `sc` bytes, whose `a + b` SHRINCS HTLC
signatures are `sh` bytes each, and whose claim lists have `c` entries each,
is `csLen sc sh a b c` bytes. -/
theorem encode_length_eq_csLen (m : CommitmentSigned shape) (sc sh a b c : Nat)
    (ha : shape.1.count .plain = a) (hb : shape.1.count .pre = b)
    (hsc : m.tlvs.pqCommitmentSig.val.1.length = sc)
    (hn : m.tlvs.pqHtlcSigs.val.1.length = a + b)
    (hsh : ∀ s ∈ m.tlvs.pqHtlcSigs.val.1, s.1.length = sh)
    (hc : m.tlvs.claimSigs.val.1.length = c)
    (hc' : m.tlvs.hybridClaimSigs.val.1.length = c) :
    (WholeCodec.encode m).length = csLen sc sh a b c := by
  have hpq : (m.tlvs.pqHtlcSigs.val.1.map fun s => 2 + s.1.length).sum = (2 + sh) * (a + b) := by
    rw [List.map_congr_left (fun s hs => by rw [hsh s hs])]
    simp [hn, Nat.mul_comm]
  rw [encode_length, width_sum_count, ha, hb, hsc, hpq, hc, hc']
  rfl

end CommitmentSigned

end PqChain.Wire
