import PqChain.Pair.Normal
import PqChain.Wire.CommitmentSigned

/-!
  # The turn's messages as bytes

  Each message of the two-node world is sent as a Lightning message: a
  two-byte type, BOLT 2's fixed fields, and a TLV stream, encoded with the
  codecs of `PqChain.Wire`. `Material.enc` is the sender's encoder and
  `Material.dec` the receiver's decoder. `dec_enc` proves that a receiver
  decodes the bytes of every message it would accept to that message.

  | Message | Type | Fixed fields here | TLV stream |
  |---|---:|---|---|
  | `update_add_htlc` | 128 | `channel_id`, `id` | `AddTlvs`: `payment_point` (66) for a PTLC |
  | `update_noop` | 129 | `channel_id` | none |
  | `update_fulfill_htlc` | 130 | `channel_id`, `id` | none |
  | `update_fail_htlc` | 131 | `channel_id`, `id` | none |
  | `commitment_signed` | 132 | `PqChain.Wire.CommitmentSigned` | `CommitmentSignedTlvs` |
  | `revoke_and_ack` | 133 | `channel_id`, `per_commitment_secret` | `RevokeAndAckTlvs` |
  | `channel_reestablish` | 136 | `channel_id`, the two counters | `ChannelReestablishTlvs` |
  | `yield` | 138 | `channel_id` | none |

  The types 129 and 138 are the spec's (`docs/spec/01-turn-protocol.md`,
  section 3); the others are BOLT 2's, recalled and not re-read. The
  fields are those the ledger reads, as the spec's table of messages lists
  them; the rest of BOLT 2's fixed fields (an add's amount, hash, expiry
  and onion, a fulfill's preimage, a failure's reason) are not modelled,
  and neither are `payment_scalar` (rule PT15), BOLT 2's 33-byte
  `next_per_commitment_point` in `revoke_and_ack`, which the spec neither
  keeps nor drops, and the two data-loss fields of `channel_reestablish`,
  which the spec leaves unspecified (open point 8).

  ## What the ledger abstracts away, as a parameter

  The ledger's messages leave out what is cryptographic: a
  `commitment_signed` is a height, a digest and a flag that its signatures
  verified, and a `revoke_and_ack` is the height it revokes. A `Material`
  supplies the bytes: the channel id, each PTLC's payment point, the
  per-commitment secrets and next-commitment fields, the nonces of
  `channel_reestablish`, and the whole `commitment_signed` for a ledger
  signature (`sealSig`), with the receiver's reading of one (`readSig`).

  The receiver parses a `commitment_signed` against the commitment it
  expects, as `PqChain.Wire` already does for the list of HTLC signatures:
  `shapeOf` gives the shape of the receiver's commitment from its digest.
  It reads a `revoke_and_ack` as the revocation of the commitment it
  expects revoked, when the secret is the one for that commitment (rule
  MV3, with the hash check folded into equality with `secret`).

  `Material.Opens` is the one law the receiver needs: reading, against
  the digest that was signed, the message sealed for a ledger signature
  whose height is the digest's gives that signature back. Every signature
  a ledger accepts has that height (`SigOk`). The receiver therefore needs
  to recover from the bytes only the flag that says whether the signature
  verified, which a finite message can carry; a law over every height
  could hold of no material, since `CommitmentSigned` is a finite type. It
  stands for the completeness of the signatures and is a named hypothesis;
  `PqChain.Pair.Tests.testMaterial_opens` shows a material that satisfies
  it. It says nothing about forgery.

  Two more conditions are named: `Msg.Normal` (proved of every reachable
  world in `PqChain.Pair.Normal`) and `Msg.Fits`, that a message's HTLC id
  and counters are below 2^64, the width of BOLT 2's `u64` fields.
-/

namespace PqChain.Pair

open PqChannels.Ledger PqChain.Wire BtcLean BtcLean.Serialize

/-! ## `u64` -/

/-- A big-endian `u64`, as BOLT 1 writes it. -/
structure U64 where
  /-- The value. -/
  val : BitVec 64
  deriving DecidableEq, Repr

/-- A `u64` is its 64-bit word. -/
def U64.equiv : U64 ≃ BitVec (8 * 8) where
  toFun u := u.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The codec of a big-endian `u64`: eight bytes, high byte first. -/
instance instCodecU64 : Codec U64 := Codec.ofEquiv U64.equiv (bitVecCodecBE 8)

/-- The `u64` with the value `n`, reduced modulo 2^64. -/
def U64.ofNat (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

/-- The value of a `u64`. -/
def U64.toNat (u : U64) : Nat := u.val.toNat

theorem U64.toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (U64.ofNat n).toNat = n := by
  simp only [U64.ofNat, U64.toNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-! ## The TLV stream of `update_add_htlc` -/

/-- The TLVs of `update_add_htlc` that this channel type adds: the payment
point of a PTLC (rule PT15), present exactly for a PTLC. -/
structure AddTlvs where
  /-- Type 66. -/
  paymentPoint : Option PaymentPoint
  deriving DecidableEq

namespace AddTlvs

/-- The records, in type order. -/
def records (m : AddTlvs) : List TlvRecord := Field.recordOpt m.paymentPoint

/-- The schema of the set. -/
def schema : Schema AddTlvs where
  toStream m := ⟨records m, by
    obtain ⟨a⟩ := m
    cases a <;> simp [records, Field.recordOpt, Increasing]⟩
  ofRecords rs := do
    let a ← Field.lookupOpt 66 Point521 rs
    pure ⟨a⟩
  ofRecords_toStream m := by
    obtain ⟨a⟩ := m
    cases a <;> simp +decide [records, Field.recordOpt]
  known := [66]
  toStream_known m := by
    obtain ⟨a⟩ := m
    cases a <;> simp [records, Field.recordOpt]

/-- The codec of the set. -/
instance instWholeCodecAddTlvs : WholeCodec AddTlvs := schema.codec

end AddTlvs

/-- A prefix codec read to the end of its input, as an instance for the
fixed fields of the turn's small messages. -/
instance instWholeCodecHash32 : WholeCodec Hash32 := WholeCodec.ofCodec Hash32

/-- The same for a `channel_id` and an id. -/
instance instWholeCodecIdBody : WholeCodec (Hash32 × U64) := WholeCodec.ofCodec (Hash32 × U64)

/-! ## The material -/

/-- **What the ledger abstracts away**, a parameter: the bytes a node puts
in the fields the ledger does not model. -/
structure Material where
  /-- The channel's `channel_id`. -/
  channelId : Hash32
  /-- The payment point of the sender's PTLC with this id. -/
  point : Nat → Point521
  /-- The per-commitment secret of the commitment with this height. -/
  secret : Nat → Hash32
  /-- The next-commitment fields of the `revoke_and_ack` that revokes the
  commitment with this height (rule MV2). -/
  revTlvs : Nat → RevokeAndAckTlvs
  /-- The two nonce lists for the commitment with this number (rule ME1). -/
  nonces : Nat → NextLocalNonces × NextHybridNonces
  /-- The shape of a commitment, from its digest. -/
  shapeOf : Digest → Shape
  /-- The whole `commitment_signed` that carries a ledger signature. -/
  sealSig : (c : CommitSig) → CommitmentSigned (shapeOf c.digest)
  /-- The receiver's reading of a `commitment_signed` for the commitment
  with digest `d`. -/
  readSig : (d : Digest) → CommitmentSigned (shapeOf d) → Option CommitSig

/-- **The law of the material**, a named hypothesis: a receiver that
expects the digest a ledger signature is for reads the sealed message back
as that signature, for a signature at its digest's height. -/
def Material.Opens (M : Material) : Prop :=
  ∀ c : CommitSig, c.height = c.digest.height → M.readSig c.digest (M.sealSig c) = some c

/-- A message whose fields fit BOLT 2's `u64` fields. -/
def _root_.PqChannels.Ledger.Msg.Fits : Msg → Prop
  | .update u => u.id < 2 ^ 64
  | .reestablish r => r.nextCommitmentNumber < 2 ^ 64 ∧ r.nextRevocationNumber < 2 ^ 64
  | _ => True

/-- A `channel_reestablish` whose counters fit. -/
def _root_.PqChannels.Ledger.Reest.Fits (r : Reest) : Prop :=
  r.nextCommitmentNumber < 2 ^ 64 ∧ r.nextRevocationNumber < 2 ^ 64

namespace Material

variable (M : Material)

/-! ## The sender -/

/-- A message of type `t`: the type, then the body. -/
def typed (t : Nat) (body : List UInt8) : List UInt8 := Codec.encode (U16.ofNat t) ++ body

/-- The TLVs of a `channel_reestablish`. -/
def reestTlvs (r : Reest) : ChannelReestablishTlvs :=
  ⟨(M.nonces r.nextCommitmentNumber).1, (M.nonces r.nextCommitmentNumber).2,
    if r.turnUnfinished then some ⟨()⟩ else none⟩

/-- **The bytes of a `channel_reestablish`.** -/
def encReest (r : Reest) : List UInt8 :=
  typed 136 (WholeCodec.encode (α := Hash32 × U64 × U64 × ChannelReestablishTlvs)
    (M.channelId, U64.ofNat r.nextCommitmentNumber, U64.ofNat r.nextRevocationNumber,
      M.reestTlvs r))

/-- **The bytes of a message.** -/
def enc : Msg → List UInt8
  | .update ⟨.add, id, lock⟩ =>
    typed 128 (WholeCodec.encode (α := Hash32 × U64 × AddTlvs) (M.channelId, U64.ofNat id,
      ⟨match lock with | .hash => none | .point => some ⟨M.point id⟩⟩))
  | .update ⟨.fulfill, id, _⟩ => typed 130 (WholeCodec.encode (M.channelId, U64.ofNat id))
  | .update ⟨.fail, id, _⟩ => typed 131 (WholeCodec.encode (M.channelId, U64.ofNat id))
  | .noop => typed 129 (WholeCodec.encode M.channelId)
  | .yield => typed 138 (WholeCodec.encode M.channelId)
  | .commitSig c => WholeCodec.encode (M.sealSig c)
  | .revokeAndAck h =>
    typed 133 (WholeCodec.encode (α := Hash32 × Hash32 × RevokeAndAckTlvs)
      (M.channelId, M.secret h, M.revTlvs h))
  | .reestablish r => M.encReest r

/-! ## The receiver -/

/-- The digest of the commitment a node expects a `commitment_signed`
for, in the phases that accept one (rule C7, as `SigOk` states it). -/
def expect (l : Ledger) : Digest :=
  match l.turn with
  | .following us => (Commitment.mk (l.loc.height + 1) (l.loc.table.apply .remote us)).digest
      .local l.lesser
  | .revoked us => (Commitment.mk (l.loc.height + 1) (l.loc.table.apply .local us)).digest
      .local l.lesser
  | _ => l.loc.digest .local l.lesser

/-- Read a `commitment_signed` for the commitment with digest `d`. -/
def decSig (d : Digest) (bs : List UInt8) : Option CommitSig :=
  (WholeCodec.decode (α := CommitmentSigned (M.shapeOf d)) bs).bind (M.readSig d)

/-- Read the body of a message of type `t`. -/
def decBody (l : Ledger) (t : Nat) (bs body : List UInt8) : Option Msg :=
  match t with
  | 128 => (WholeCodec.decode (α := Hash32 × U64 × AddTlvs) body).bind fun (cid, id, tl) =>
      if cid = M.channelId then
        some (.update ⟨.add, id.toNat, if tl.paymentPoint.isSome then .point else .hash⟩)
      else none
  | 129 => (WholeCodec.decode (α := Hash32) body).bind fun cid =>
      if cid = M.channelId then some .noop else none
  | 130 => (WholeCodec.decode (α := Hash32 × U64) body).bind fun (cid, id) =>
      if cid = M.channelId then some (.update ⟨.fulfill, id.toNat, .hash⟩) else none
  | 131 => (WholeCodec.decode (α := Hash32 × U64) body).bind fun (cid, id) =>
      if cid = M.channelId then some (.update ⟨.fail, id.toNat, .hash⟩) else none
  | 132 => (M.decSig (expect l) bs).map .commitSig
  | 133 => (WholeCodec.decode (α := Hash32 × Hash32 × RevokeAndAckTlvs) body).bind
      fun (cid, sec, _) =>
        if cid = M.channelId ∧ sec = M.secret l.rem.height then some (.revokeAndAck l.rem.height)
        else none
  | 138 => (WholeCodec.decode (α := Hash32) body).bind fun cid =>
      if cid = M.channelId then some .yield else none
  | _ => none

/-- **The receiver's decoder**: the type, then the message of that type,
read against the receiver's ledger. -/
def dec (l : Ledger) (bs : List UInt8) : Option Msg :=
  match Codec.decode (α := U16) bs with
  | some (t, body) => M.decBody l t.val.toNat bs body
  | none => none

/-- Read a `channel_reestablish`. -/
def decReest (bs : List UInt8) : Option Reest :=
  match Codec.decode (α := U16) bs with
  | some (t, body) =>
    if t.val.toNat = 136 then
      (WholeCodec.decode (α := Hash32 × U64 × U64 × ChannelReestablishTlvs) body).bind
        fun (cid, nc, nr, tl) =>
          if cid = M.channelId then some ⟨nc.toNat, nr.toNat, tl.turnUnfinished.isSome⟩ else none
    else none
  | none => none

/-! ## Round trips -/

theorem decode_typed (t : Nat) (body : List UInt8) :
    Codec.decode (α := U16) (typed t body) = some (U16.ofNat t, body) := by
  unfold typed
  exact Codec.decode_encode _ _

/-- A `commitment_signed` starts with its type. -/
theorem encode_commitmentSigned {s : Shape} (m : CommitmentSigned s) :
    ∃ rest, WholeCodec.encode m = typed 132 rest :=
  ⟨_, (List.append_assoc _ _ _).trans rfl⟩

theorem decSig_sealSig (hM : M.Opens) (c : CommitSig) (hc : c.height = c.digest.height) :
    M.decSig c.digest (WholeCodec.encode (M.sealSig c)) = some c := by
  simp [decSig, WholeCodec.decode_encode, hM c hc]

/-- **A `channel_reestablish` decodes to what was sent**, when its counters
fit. -/
theorem decReest_encReest {r : Reest} (hr : r.Fits) : M.decReest (M.encReest r) = some r := by
  obtain ⟨nc, nr, tu⟩ := r
  obtain ⟨h1, h2⟩ := hr
  simp only [decReest, encReest, decode_typed, WholeCodec.decode_encode]
  cases tu <;> simp [reestTlvs, U16.ofNat, U64.toNat_ofNat h1, U64.toNat_ofNat h2]

/-- **The receiver decodes what the sender encoded**: a message that the
receiver's ledger accepts, normal and fitting, decodes from its bytes to
itself, against the receiver's own ledger. -/
theorem dec_enc (hM : M.Opens) {l : Ledger} {m : Msg} (hn : m.Normal) (hf : m.Fits)
    (hacc : ∃ p, l.exec (.receive m) = .ok p) : M.dec l (M.enc m) = some m := by
  obtain ⟨⟨l', s⟩, h⟩ := hacc
  cases m with
  | update u =>
    obtain ⟨k, id, lock⟩ := u
    have hf : id < 2 ^ 64 := hf
    cases k with
    | add =>
      cases lock <;>
        simp [dec, enc, decBody, decode_typed, WholeCodec.decode_encode, U16.ofNat,
          U64.toNat_ofNat hf]
    | fulfill =>
      have hl : lock = .hash := by rcases hn with h | h <;> first | (cases h; done) | exact h
      subst hl
      simp [dec, enc, decBody, decode_typed, WholeCodec.decode_encode, U16.ofNat,
        U64.toNat_ofNat hf]
    | fail =>
      have hl : lock = .hash := by rcases hn with h | h <;> first | (cases h; done) | exact h
      subst hl
      simp [dec, enc, decBody, decode_typed, WholeCodec.decode_encode, U16.ofNat,
        U64.toNat_ofNat hf]
  | noop => simp [dec, enc, decBody, decode_typed, WholeCodec.decode_encode, U16.ofNat]
  | yield => simp [dec, enc, decBody, decode_typed, WholeCodec.decode_encode, U16.ofNat]
  | commitSig c =>
    have hdc : expect l = c.digest ∧ c.height = c.digest.height := by
      have ht := exec_trans h
      cases ht with
      | propose _ us u hop => rcases hop with h | h | h <;> cases h
      | answer us _ ht hm =>
        simp only [expect, ht]; exact ⟨hm.2.1.symm, by rw [hm.2.1, hm.1]; rfl⟩
      | finish us _ ht hm =>
        simp only [expect, ht]; exact ⟨hm.2.1.symm, by rw [hm.2.1, hm.1]; rfl⟩
    obtain ⟨hd, hc⟩ := hdc
    obtain ⟨rest, hr⟩ := encode_commitmentSigned (M.sealSig c)
    simp only [dec, enc, hr, decode_typed]
    simp only [U16.ofNat, BitVec.toNat_ofNat, decBody]
    rw [hd, ← hr, decSig_sealSig M hM c hc]
    rfl
  | revokeAndAck n =>
    have hn : n = l.rem.height := by
      have ht := exec_trans h
      cases ht with
      | propose _ us u hop => rcases hop with h | h | h <;> cases h
      | revokedBy => rfl
      | handed => rfl
    subst hn
    simp [dec, enc, decBody, decode_typed, WholeCodec.decode_encode, U16.ofNat]
  | reestablish r => simp [Ledger.exec, Ledger.receive] at h

end Material

end PqChain.Pair
