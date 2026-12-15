import PqChain.Wire.Tlv
/-!
  # The TLV record decoder, case by case

  `PqChain.Wire` decodes a record through the product and equivalence
  combinators of btclean's codecs. The Go reader is written as two BigSize
  reads and a length check. These lemmas restate the Lean decoder in that
  shape, one lemma per way the Go code can return.
-/

namespace PqGoose.Wire

open PqChain.Wire BtcLean BtcLean.Serialize

/-- The record decoder fails when the type does not decode. -/
theorem decodeRecord_none_type (bs : List UInt8) (h : BigSize.decode bs = none) :
    Codec.decode (α := TlvRecord) bs = none := by
  simp [Codec.decode, decodeProd, h]

/-- The record decoder fails when the length does not decode. -/
theorem decodeRecord_none_len (bs r : List UInt8) (t : UInt64)
    (h1 : BigSize.decode bs = some (t, r)) (h2 : BigSize.decode r = none) :
    Codec.decode (α := TlvRecord) bs = none := by
  simp [Codec.decode, decodeProd, h1, h2, decodeVarBytes]

/-- The record decoder fails when fewer bytes remain than the length says. -/
theorem decodeRecord_none_short (bs r r2 : List UInt8) (t n : UInt64)
    (h1 : BigSize.decode bs = some (t, r)) (h2 : BigSize.decode r = some (n, r2))
    (h3 : r2.length < n.toNat) :
    Codec.decode (α := TlvRecord) bs = none := by
  have : ¬ n.toNat ≤ r2.length := by omega
  simp [Codec.decode, decodeProd, h1, h2, decodeVarBytes, decodeBytes, this]

/-- Otherwise the record has the type read first and the bytes the length
covers, and the bytes after them are left. -/
theorem decodeRecord_some (bs r r2 : List UInt8) (t n : UInt64)
    (h1 : BigSize.decode bs = some (t, r)) (h2 : BigSize.decode r = some (n, r2))
    (h3 : n.toNat ≤ r2.length) :
    ∃ rec, Codec.decode (α := TlvRecord) bs = some (rec, r2.drop n.toNat) ∧
      rec.type = t ∧ rec.value.1 = r2.take n.toNat := by
  have hlt : (r2.take n.toNat).length < 2 ^ 64 := by
    rw [List.length_take_of_le h3]; exact n.toNat_lt
  refine ⟨⟨t, ⟨r2.take n.toNat, hlt⟩⟩, ?_, rfl, rfl⟩
  simp [Codec.decode, decodeProd, h1, h2, decodeVarBytes, decodeBytes, h3]
  rfl

end PqGoose.Wire
