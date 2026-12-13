import PqChain.Wire.Tlv
/-!
  # The primitive encodings of the channel spec

  The section "Encodings" of `docs/spec/README.md` fixes the bytes of every
  key, nonce and signature the channel's messages carry, and section 2 of
  `docs/spec/04-ptlcs.md` adds the pre-signature. In the table, "Encodings"
  is that section of the README. This module gives each its type and its
  codec. Most are fixed-width byte strings, btclean's `Bytes n`, so their
  codecs and laws are btclean's. Nothing here checks that a key is a point on
  the curve or that a signature verifies; those are checks of the receiver,
  not of the encoding.

  | Name | Bytes | Source |
  |---|---:|---|
  | `XOnlyKey521` | 66 | Encodings, the libp521 draft |
  | `Point521` | 67 | Encodings, `point521`: a parity byte and the x coordinate |
  | `Sig521` | 132 | Encodings |
  | `PubNonce` | 134 | Encodings, a MuSig2 public nonce pair |
  | `PartialSig` | 66 | Encodings, a MuSig2 partial signature |
  | `PartialSigWithNonce` | 200 | Encodings, `partial_signature_with_nonce` |
  | `PreSig` | 133 | document 4, rule PT6: a 67-byte nonce point and a 66-byte scalar |
  | `Scalar521` | 66 | document 4, rule PT6, and type 68 |
  | `ShrincsKey` | 48 | Encodings |
  | `ShrincsSig` | 548 to 4,619, or 5,777 | Encodings and the design draft |
  | `Hash32` | 32 | `per_commitment_hash` and `funding_txid` |

  A SHRINCS signature has no fixed width. The spec gives its sizes as
  "548 to 4,619 bytes" for a stateful signature and 5,777 for a stateless
  one (design draft, "Design in one paragraph"), and `ShrincsSig` accepts
  exactly those lengths. Where it travels inside a list (TLV type 56) it has a
  `u16` length in front; where it is a whole TLV value (type 50) the TLV
  length is its length.

  Checked claims:

  * the codec instances of this module, each with both laws;
  * `ShrincsSig.encode_length`: a SHRINCS signature in a list takes two bytes
    more than itself.
-/

namespace PqChain.Wire

open BtcLean BtcLean.Serialize

/-- A P-521 public key in a script: the 66-byte x coordinate. -/
abbrev XOnlyKey521 := Bytes 66

/-- A P-521 point on the wire: a parity byte and the 66-byte x coordinate. -/
abbrev Point521 := Bytes 67

/-- A P-521 Schnorr signature. -/
abbrev Sig521 := Bytes 132

/-- A MuSig2 public nonce pair over P-521. -/
abbrev PubNonce := Bytes 134

/-- A MuSig2 partial signature over P-521. -/
abbrev PartialSig := Bytes 66

/-- A P-521 scalar, such as the adaptor secret of a PTLC. -/
abbrev Scalar521 := Bytes 66

/-- A SHRINCS public key. -/
abbrev ShrincsKey := Bytes 48

/-- A 32-byte hash or transaction id. -/
abbrev Hash32 := Bytes 32

/-- A MuSig2 partial signature followed by its signing nonce. -/
structure PartialSigWithNonce where
  /-- The partial signature. -/
  sig : PartialSig
  /-- The signing nonce. -/
  nonce : PubNonce
  deriving DecidableEq, Repr

/-- A partial signature with its nonce is the pair, in wire order. -/
def PartialSigWithNonce.equiv : PartialSigWithNonce ≃ PartialSig × PubNonce where
  toFun p := (p.sig, p.nonce)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The codec of `partial_signature_with_nonce`. -/
instance instCodecPartialSigWithNonce : Codec PartialSigWithNonce :=
  Codec.ofEquiv PartialSigWithNonce.equiv inferInstance

/-- A partial signature with its nonce is 200 bytes. -/
theorem PartialSigWithNonce.encode_length (p : PartialSigWithNonce) :
    (Codec.encode p).length = 200 := by
  show (p.sig.1 ++ p.nonce.1).length = 200
  simp

/-- A single-signer P-521 pre-signature under an adaptor point: the nonce
point and the scalar. -/
structure PreSig where
  /-- The compressed nonce point. -/
  nonce : Point521
  /-- The scalar. -/
  scalar : Scalar521
  deriving DecidableEq, Repr

/-- A pre-signature is the pair, in wire order. -/
def PreSig.equiv : PreSig ≃ Point521 × Scalar521 where
  toFun p := (p.nonce, p.scalar)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The codec of a pre-signature. -/
instance instCodecPreSig : Codec PreSig := Codec.ofEquiv PreSig.equiv inferInstance

/-- A pre-signature is 133 bytes. -/
theorem PreSig.encode_length (p : PreSig) : (Codec.encode p).length = 133 := by
  show (p.nonce.1 ++ p.scalar.1).length = 133
  simp

/-! ## SHRINCS signatures -/

/-- The lengths a SHRINCS signature may have: 548 to 4,619 bytes stateful, or
5,777 stateless. -/
def ShrincsSig.ValidLen (n : Nat) : Prop := (548 ≤ n ∧ n ≤ 4619) ∨ n = 5777

/-- Whether a length is valid can be decided. -/
instance instDecidablePredValidLen : DecidablePred ShrincsSig.ValidLen := fun n => by
  unfold ShrincsSig.ValidLen; infer_instance

/-- A valid length fits a `u16`. -/
theorem ShrincsSig.ValidLen.lt {n : Nat} (h : ShrincsSig.ValidLen n) : n < 2 ^ 16 := by
  unfold ShrincsSig.ValidLen at h; omega

/-- A SHRINCS signature, of a valid length. -/
abbrev ShrincsSig := { bs : List UInt8 // ShrincsSig.ValidLen bs.length }

/-- Read a `u16` length, check it, and read that many bytes. -/
def ShrincsSig.decodePrefixed (bs : List UInt8) : Option (ShrincsSig × List UInt8) :=
  match Codec.decode (α := U16) bs with
  | none => none
  | some (u, rest) =>
    if hv : ShrincsSig.ValidLen u.val.toNat then
      if hle : u.val.toNat ≤ rest.length then
        some (⟨rest.take u.val.toNat, by rw [List.length_take_of_le hle]; exact hv⟩,
          rest.drop u.val.toNat)
      else none
    else none

/-- The codec of a SHRINCS signature inside a list: a `u16` length and the
bytes. -/
instance instCodecShrincsSig : Codec ShrincsSig where
  encode s := Codec.encode (U16.ofNat s.1.length) ++ s.1
  decode := ShrincsSig.decodePrefixed
  decode_encode s rest := by
    have hlt := s.2.lt
    have hu : (U16.ofNat s.1.length).val.toNat = s.1.length := by
      simp only [U16.ofNat, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    simp [ShrincsSig.decodePrefixed, Codec.decode_encode, hu, s.2]
  decode_canonical bs s rest h := by
    unfold ShrincsSig.decodePrefixed at h
    split at h
    · cases h
    · rename_i u r hd
      split at h
      · split at h
        · rename_i hv hle
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := Codec.decode_canonical bs u r hd
          have hu : U16.ofNat (r.take u.val.toNat).length = u := by
            rw [List.length_take_of_le hle]; simp [U16.ofNat]
          show bs = (Codec.encode (U16.ofNat (r.take u.val.toNat).length) ++
            r.take u.val.toNat) ++ r.drop u.val.toNat
          rw [hu, List.append_assoc, List.take_append_drop, h1]
        · cases h
      · cases h

/-- A SHRINCS signature inside a list takes two bytes more than itself. -/
theorem ShrincsSig.encode_length (s : ShrincsSig) :
    (Codec.encode s).length = 2 + s.1.length := by
  show (Codec.encode (U16.ofNat s.1.length) ++ s.1).length = _
  rw [List.length_append, U16.encode_length]

/-- Accept a whole input as a SHRINCS signature if its length is valid. -/
def ShrincsSig.decodeBare (bs : List UInt8) : Option ShrincsSig :=
  if h : ShrincsSig.ValidLen bs.length then some ⟨bs, h⟩ else none

/-- A SHRINCS signature as a whole TLV value: the bytes alone, whose length is
the TLV length. -/
instance instTlvValueShrincsSig : TlvValue ShrincsSig where
  encode s := s.1
  decode := ShrincsSig.decodeBare
  decode_encode s := by simp [ShrincsSig.decodeBare, s.2]
  decode_canonical bs s h := by
    unfold ShrincsSig.decodeBare at h
    split at h
    · cases h; rfl
    · cases h
  encode_length_lt s := lt_trans s.2.lt (by decide)

end PqChain.Wire
