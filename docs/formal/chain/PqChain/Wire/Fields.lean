import PqChain.Wire.Prim
/-!
  # The TLVs of the channel spec

  Every TLV of the tables in sections 10.1 and 19.7 of `docs/spec/channel.md`,
  types 2 to 72, as a typed field: `Field t α` is the TLV of type `t` whose
  value has type `α`, and `instCodecField` is its codec. This module gives
  each value type its codec and names each field after the spec.

  Three kinds of value are lists, and a list in a TLV has no count: it runs to
  the end of the value. `BList α` is such a list, bounded to fewer than 2^16
  entries so that its encoding always fits a BigSize length. A Lightning
  message is at most 65,535 bytes, so no list a message can carry is excluded
  by the bound.

  The two lists of P-521 HTLC signatures, types 54 and 64, cannot be read
  without the receiver's commitment. Rule PT17 makes the entry of a PTLC that
  the sender offered a 133-byte pre-signature and every other entry a
  132-byte signature, in the order of the commitment's outputs, and nothing
  in the bytes says which is which. So the value type `Sigs shape` is indexed
  by the commitment's `Shape`, the kind of each entry in output order, which
  the receiver computes before it reads the message (rule SG3, step 2).

  Checked claims:

  * a `TlvValue` instance, with both laws, for every value type of the two
    tables;
  * `Sigs.encode_length`: the list of P-521 HTLC signatures is the sum of its
    entries' widths.
-/

namespace PqChain.Wire

open BtcLean BtcLean.Serialize

/-! ## Fixed-width values -/

/-- A 32-byte hash as a TLV value. -/
instance instTlvValueBytes32 : TlvValue (Bytes 32) :=
  TlvValue.ofFixed _ 32 Bytes.encode_length (by decide)

/-- A SHRINCS key as a TLV value. -/
instance instTlvValueBytes48 : TlvValue (Bytes 48) :=
  TlvValue.ofFixed _ 48 Bytes.encode_length (by decide)

/-- A partial signature or a scalar as a TLV value. -/
instance instTlvValueBytes66 : TlvValue (Bytes 66) :=
  TlvValue.ofFixed _ 66 Bytes.encode_length (by decide)

/-- A `point521` as a TLV value. -/
instance instTlvValueBytes67 : TlvValue (Bytes 67) :=
  TlvValue.ofFixed _ 67 Bytes.encode_length (by decide)

/-- A public nonce as a TLV value. -/
instance instTlvValueBytes134 : TlvValue (Bytes 134) :=
  TlvValue.ofFixed _ 134 Bytes.encode_length (by decide)

/-- A partial signature with its nonce as a TLV value. -/
instance instTlvValuePartialSigWithNonce : TlvValue PartialSigWithNonce :=
  TlvValue.ofFixed _ 200 PartialSigWithNonce.encode_length (by decide)

/-- The six P-521 points a node sends when the channel opens (type 40). -/
structure P521ChannelKeys where
  /-- The funding key. -/
  fundingPubkey : Point521
  /-- The revocation basepoint. -/
  revocationBasepoint : Point521
  /-- The payment basepoint. -/
  paymentBasepoint : Point521
  /-- The delayed payment basepoint. -/
  delayedPaymentBasepoint : Point521
  /-- The HTLC basepoint. -/
  htlcBasepoint : Point521
  /-- The per-commitment point of commitment 0. -/
  firstPerCommitmentPoint : Point521
  deriving DecidableEq, Repr

/-- The six points in wire order. -/
def P521ChannelKeys.equiv :
    P521ChannelKeys ≃ Point521 × Point521 × Point521 × Point521 × Point521 × Point521 where
  toFun k := (k.fundingPubkey, k.revocationBasepoint, k.paymentBasepoint,
    k.delayedPaymentBasepoint, k.htlcBasepoint, k.firstPerCommitmentPoint)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The codec of the six points. -/
instance instCodecP521ChannelKeys : Codec P521ChannelKeys :=
  Codec.ofEquiv P521ChannelKeys.equiv inferInstance

/-- The six points are 402 bytes. -/
theorem P521ChannelKeys.encode_length (k : P521ChannelKeys) :
    (Codec.encode k).length = 402 := by
  show (k.fundingPubkey.1 ++ (k.revocationBasepoint.1 ++ (k.paymentBasepoint.1 ++
    (k.delayedPaymentBasepoint.1 ++ (k.htlcBasepoint.1 ++ k.firstPerCommitmentPoint.1))))).length
    = 402
  simp

/-- The six points as a TLV value. -/
instance instTlvValueP521ChannelKeys : TlvValue P521ChannelKeys :=
  TlvValue.ofFixed _ 402 P521ChannelKeys.encode_length (by decide)

/-- The four fixed SHRINCS keys and the depth of the funding key's tree, sent
when the channel opens (type 42). -/
structure PqChannelKeys where
  /-- The stateful funding key. -/
  pqFundingKey : ShrincsKey
  /-- The revocation key. -/
  pqRevocationKey : ShrincsKey
  /-- The delayed key. -/
  pqDelayedKey : ShrincsKey
  /-- The payment key. -/
  pqPaymentKey : ShrincsKey
  /-- The depth of the funding key's tree. -/
  pqFundingDepth : UInt8
  deriving DecidableEq, Repr

/-- The four keys and the depth in wire order. -/
def PqChannelKeys.equiv :
    PqChannelKeys ≃ ShrincsKey × ShrincsKey × ShrincsKey × ShrincsKey × UInt8 where
  toFun k := (k.pqFundingKey, k.pqRevocationKey, k.pqDelayedKey, k.pqPaymentKey,
    k.pqFundingDepth)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The codec of the four keys and the depth. -/
instance instCodecPqChannelKeys : Codec PqChannelKeys :=
  Codec.ofEquiv PqChannelKeys.equiv inferInstance

/-- The four keys and the depth are 193 bytes. -/
theorem PqChannelKeys.encode_length (k : PqChannelKeys) :
    (Codec.encode k).length = 193 := by
  show (k.pqFundingKey.1 ++ (k.pqRevocationKey.1 ++ (k.pqDelayedKey.1 ++
    (k.pqPaymentKey.1 ++ Codec.encode k.pqFundingDepth)))).length = 193
  have h1 : (Codec.encode k.pqFundingDepth).length = 1 :=
    encodeBitVecLE_length 1 k.pqFundingDepth.toBitVec
  simp [h1]

/-- The four keys and the depth as a TLV value. -/
instance instTlvValuePqChannelKeys : TlvValue PqChannelKeys :=
  TlvValue.ofFixed _ 193 PqChannelKeys.encode_length (by decide)

/-! ## Lists -/

/-- A list of fewer than 2^16 entries. -/
abbrev BList (α : Type) := { l : List α // l.length < 2 ^ 16 }

/-- Read entries to the end of the input and check the bound. -/
def BList.decode {α : Type} [Codec α] (bs : List UInt8) : Option (BList α) :=
  match decodeMany (α := α) bs with
  | none => none
  | some l => if h : l.length < 2 ^ 16 then some ⟨l, h⟩ else none

/-- A run of entries whose encodings are each at most `k` bytes is at most
`k` bytes per entry. -/
theorem encodeMany_length_le {α : Type} [Codec α] (k : Nat)
    (hk : ∀ a : α, (Codec.encode a).length ≤ k) (l : List α) :
    (encodeMany l).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encodeMany_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := hk a
    omega

/-- A list of entries, each non-empty and at most `k` bytes with `k` below
2^48, is a TLV value. -/
@[reducible] def TlvValue.many (α : Type) [Codec α] (k : Nat)
    (hne : ∀ a : α, Codec.encode a ≠ []) (hk : ∀ a : α, (Codec.encode a).length ≤ k)
    (hkb : k < 2 ^ 48) : TlvValue (BList α) where
  encode l := encodeMany l.1
  decode := BList.decode
  decode_encode l := by
    have h2 : l.1.length < 65536 := l.2
    simp [BList.decode, decodeMany_encodeMany hne, h2]
  decode_canonical bs l h := by
    unfold BList.decode at h
    split at h
    · cases h
    · rename_i l' hl'
      split at h
      · cases h
        exact decodeMany_canonical bs l' hl'
      · cases h
  encode_length_lt l := by
    have h1 := encodeMany_length_le k hk l.1
    have h2 := l.2
    have h3 : k * l.1.length < 2 ^ 48 * 2 ^ 16 := by
      calc k * l.1.length ≤ k * 2 ^ 16 := Nat.mul_le_mul_left _ (Nat.le_of_lt h2)
        _ < 2 ^ 48 * 2 ^ 16 := Nat.mul_lt_mul_of_pos_right hkb (by decide)
    have h4 : (2 : Nat) ^ 48 * 2 ^ 16 = 2 ^ 64 := by decide
    omega

/-- A funding transaction id and the nonce for it: one entry of
`next_local_nonces` and `next_hybrid_nonces`. -/
structure FundingNonce where
  /-- The funding transaction id. -/
  fundingTxid : Hash32
  /-- The public nonce. -/
  nonce : PubNonce
  deriving DecidableEq, Repr

/-- An entry is the pair, in wire order. -/
def FundingNonce.equiv : FundingNonce ≃ Hash32 × PubNonce where
  toFun e := (e.fundingTxid, e.nonce)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The codec of one entry. -/
instance instCodecFundingNonce : Codec FundingNonce :=
  Codec.ofEquiv FundingNonce.equiv inferInstance

/-- An entry is 166 bytes. -/
theorem FundingNonce.encode_length (e : FundingNonce) : (Codec.encode e).length = 166 := by
  show (e.fundingTxid.1 ++ e.nonce.1).length = 166
  simp

/-- An encoding of a given positive length is not empty. -/
theorem ne_nil_of_length {α : Type} [Codec α] {n : Nat}
    (h : ∀ a : α, (Codec.encode a).length = n) (hn : 0 < n) (a : α) :
    Codec.encode a ≠ [] := by
  intro he
  have := h a
  rw [he] at this
  simp at this
  omega

/-- A list of funding nonces as a TLV value. -/
instance instTlvValueFundingNonces : TlvValue (BList FundingNonce) :=
  TlvValue.many _ 166 (ne_nil_of_length FundingNonce.encode_length (by decide))
    (fun e => le_of_eq (FundingNonce.encode_length e)) (by decide)

/-- A list of pre-signatures as a TLV value. -/
instance instTlvValuePreSigs : TlvValue (BList PreSig) :=
  TlvValue.many _ 133 (ne_nil_of_length PreSig.encode_length (by decide))
    (fun e => le_of_eq (PreSig.encode_length e)) (by decide)

/-- A list of length-prefixed SHRINCS signatures as a TLV value. -/
instance instTlvValueShrincsSigs : TlvValue (BList ShrincsSig) :=
  TlvValue.many _ (2 + 5777)
    (fun s h => by have := congrArg List.length h; rw [ShrincsSig.encode_length] at this; simp at this)
    (fun s => by
      rw [ShrincsSig.encode_length]
      have := s.2
      unfold ShrincsSig.ValidLen at this
      omega)
    (by decide)

/-! ## The P-521 HTLC signature lists -/

/-- The kind of an entry in `p521_htlc_signatures` and
`hybrid_p521_htlc_signatures`: a plain signature, or a pre-signature for a
PTLC the sender offered (rule PT17). -/
inductive EntryKind where
  /-- A 132-byte signature. -/
  | plain
  /-- A 133-byte pre-signature. -/
  | pre
  deriving DecidableEq, Repr

/-- The type of an entry of a kind. -/
def EntryKind.Sig : EntryKind → Type
  | .plain => Sig521
  | .pre => PreSig

/-- The width of an entry of a kind. -/
def EntryKind.width : EntryKind → Nat
  | .plain => 132
  | .pre => 133

/-- The codec of an entry of a kind. -/
instance instCodecEntryKindSig : (k : EntryKind) → Codec k.Sig
  | .plain => inferInstanceAs (Codec Sig521)
  | .pre => inferInstanceAs (Codec PreSig)

/-- Equality of entries of a kind can be decided. -/
instance instDecidableEqEntryKindSig : (k : EntryKind) → DecidableEq k.Sig
  | .plain => inferInstanceAs (DecidableEq Sig521)
  | .pre => inferInstanceAs (DecidableEq PreSig)

/-- An entry is as long as its kind's width. -/
theorem EntryKind.encode_length : (k : EntryKind) → (s : k.Sig) →
    (Codec.encode s).length = k.width
  | .plain, s => Bytes.encode_length (n := 132) s
  | .pre, s => PreSig.encode_length s

/-- One entry for each kind in a list, in order. -/
def SigTuple : List EntryKind → Type
  | [] => Unit
  | k :: ks => k.Sig × SigTuple ks

/-- The codec of nothing. -/
@[reducible] def unitCodec : Codec Unit where
  encode _ := []
  decode bs := some ((), bs)
  decode_encode _ _ := rfl
  decode_canonical _ _ _ h := by cases h; rfl

/-- The codec of a tuple of entries: the entries one after another. -/
@[instance_reducible] def SigTuple.codec : (ks : List EntryKind) → Codec (SigTuple ks)
  | [] => unitCodec
  | k :: ks => @instCodecProd k.Sig (SigTuple ks) (instCodecEntryKindSig k) (SigTuple.codec ks)

/-- The codec of a tuple of entries. -/
instance instCodecSigTuple (ks : List EntryKind) : Codec (SigTuple ks) := SigTuple.codec ks

/-- Equality of tuples of entries can be decided. -/
@[instance_reducible] def SigTuple.decEq : (ks : List EntryKind) → DecidableEq (SigTuple ks)
  | [] => inferInstanceAs (DecidableEq Unit)
  | k :: ks => @instDecidableEqProd _ _ (instDecidableEqEntryKindSig k) (SigTuple.decEq ks)

/-- Equality of tuples of entries can be decided. -/
instance instDecidableEqSigTuple (ks : List EntryKind) : DecidableEq (SigTuple ks) :=
  SigTuple.decEq ks

/-- A tuple of entries is the sum of its kinds' widths. -/
theorem SigTuple.encode_length : (ks : List EntryKind) → (t : SigTuple ks) →
    (Codec.encode t).length = (ks.map EntryKind.width).sum
  | [], _ => rfl
  | k :: ks, t => by
    show (Codec.encode t.1 ++ Codec.encode (α := SigTuple ks) t.2).length = _
    rw [List.length_append, EntryKind.encode_length k t.1, SigTuple.encode_length ks t.2]
    simp

/-- The kinds of the entries of the receiver's commitment, in output order,
fewer than 2^16 of them. -/
abbrev Shape := { ks : List EntryKind // ks.length < 2 ^ 16 }

/-- A list of P-521 HTLC signatures for a commitment of a shape. -/
def Sigs (shape : Shape) : Type := SigTuple shape.1

/-- The codec of a list of P-521 HTLC signatures. -/
instance instCodecSigs (shape : Shape) : Codec (Sigs shape) := SigTuple.codec shape.1

/-- Equality of lists of P-521 HTLC signatures can be decided. -/
instance instDecidableEqSigs (shape : Shape) : DecidableEq (Sigs shape) := SigTuple.decEq shape.1

/-- The list of P-521 HTLC signatures is the sum of its entries' widths. -/
theorem Sigs.encode_length (shape : Shape) (t : Sigs shape) :
    (Codec.encode t).length = (shape.1.map EntryKind.width).sum :=
  SigTuple.encode_length shape.1 t

/-- Each entry is at most 133 bytes. -/
theorem width_sum_le (ks : List EntryKind) : (ks.map EntryKind.width).sum ≤ 133 * ks.length := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have : k.width ≤ 133 := by cases k <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- A list of P-521 HTLC signatures as a TLV value. Its length is the TLV
length; the shape says how to split it. -/
instance instTlvValueSigs (shape : Shape) : TlvValue (Sigs shape) :=
  { WholeCodec.ofCodec (Sigs shape) with
    encode_length_lt := fun t => by
      show (Codec.encode t).length < 2 ^ 64
      rw [Sigs.encode_length]
      have h1 := width_sum_le shape.1
      have h2 := shape.2
      omega }

/-! ## The fields -/

/-- Type 2, `partial_signature_with_nonce`, for `funding_ecc`. -/
abbrev PartialSignatureWithNonce := Field 2 PartialSigWithNonce
/-- Type 4, `next_local_nonce`, for `funding_ecc`. -/
abbrev NextLocalNonce := Field 4 PubNonce
/-- Type 6, `partial_signature`, in `closing_sig`. -/
abbrev PartialSignature := Field 6 PartialSig
/-- Type 8, `shutdown_nonce`. -/
abbrev ShutdownNonce := Field 8 PubNonce
/-- Type 22, `next_local_nonces`, for `funding_ecc`. -/
abbrev NextLocalNonces := Field 22 (BList FundingNonce)
/-- Type 40, `p521_channel_keys`. -/
abbrev P521ChannelKeysTlv := Field 40 P521ChannelKeys
/-- Type 42, `pq_channel_keys`. -/
abbrev PqChannelKeysTlv := Field 42 PqChannelKeys
/-- Type 44, `per_commitment_hash`. -/
abbrev PerCommitmentHash := Field 44 Hash32
/-- Type 46, `next_pq_htlc_key`. -/
abbrev NextPqHtlcKey := Field 46 ShrincsKey
/-- Type 48, `next_per_commitment_point521`. -/
abbrev NextPerCommitmentPoint521 := Field 48 Point521
/-- Type 50, `pq_commitment_signature`, for `funding_hybrid`. -/
abbrev PqCommitmentSignature := Field 50 ShrincsSig
/-- Type 52, `pq_htlc_key`. -/
abbrev PqHtlcKey := Field 52 ShrincsKey
/-- Type 54, `p521_htlc_signatures`, for the ECC two-key leaves. -/
abbrev P521HtlcSignatures (shape : Shape) := Field 54 (Sigs shape)
/-- Type 56, `pq_htlc_signatures`. -/
abbrev PqHtlcSignatures := Field 56 (BList ShrincsSig)
/-- Type 58, `hybrid_partial_signature_with_nonce`, for `funding_hybrid`. -/
abbrev HybridPartialSignatureWithNonce := Field 58 PartialSigWithNonce
/-- Type 60, `next_hybrid_nonce`, for `funding_hybrid`. -/
abbrev NextHybridNonce := Field 60 PubNonce
/-- Type 62, `next_hybrid_nonces`, for `funding_hybrid`. -/
abbrev NextHybridNonces := Field 62 (BList FundingNonce)
/-- Type 64, `hybrid_p521_htlc_signatures`, for the hybrid two-key leaves. -/
abbrev HybridP521HtlcSignatures (shape : Shape) := Field 64 (Sigs shape)
/-- Type 66, `payment_point`, in `update_add_htlc`. -/
abbrev PaymentPoint := Field 66 Point521
/-- Type 68, `payment_scalar`, in `update_fulfill_htlc`. -/
abbrev PaymentScalar := Field 68 Scalar521
/-- Type 70, `p521_ptlc_claim_signatures`, for the ECC claim leaves. -/
abbrev P521PtlcClaimSignatures := Field 70 (BList PreSig)
/-- Type 72, `hybrid_p521_ptlc_claim_signatures`, for the hybrid claim leaves. -/
abbrev HybridP521PtlcClaimSignatures := Field 72 (BList PreSig)

end PqChain.Wire
