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

/-! ## The stream loop -/

/-- A record that decodes from the front of the input leaves fewer bytes. -/
theorem decodeRecord_shorter (bs rest : List UInt8) (r : TlvRecord)
    (h : Codec.decode (α := TlvRecord) bs = some (r, rest)) : rest.length < bs.length := by
  have h1 := Codec.decode_canonical bs r rest h
  have h2 := TlvRecord.encode_ne_nil r
  rw [h1, List.length_append]
  have : 0 < (Codec.encode r).length := List.length_pos_iff.mpr h2
  omega

/-- One turn of the Go loop: a record read from a non-empty input is the head
of the records `decodeMany` reads. -/
theorem decodeMany_step (bs rest : List UInt8) (r : TlvRecord) (hne : bs ≠ [])
    (h : Codec.decode (α := TlvRecord) bs = some (r, rest)) :
    decodeMany (α := TlvRecord) bs = (decodeMany (α := TlvRecord) rest).map (r :: ·) := by
  obtain ⟨b, bs', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hs := decodeRecord_shorter _ _ _ h
  rw [decodeMany]
  simp only [h, hs, ↓reduceIte]

/-- A record that fails to decode from a non-empty input fails the run. -/
theorem decodeMany_fail (bs : List UInt8) (hne : bs ≠ [])
    (h : Codec.decode (α := TlvRecord) bs = none) :
    decodeMany (α := TlvRecord) bs = none := by
  obtain ⟨b, bs', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [decodeMany]
  simp only [h]

/-- The run so far: the records read from the whole input are `acc` followed
by those read from what is left, and `acc` is in strictly increasing order. -/
def StreamInv (bs cur : List UInt8) (acc : List TlvRecord) : Prop :=
  decodeMany (α := TlvRecord) bs = (decodeMany (α := TlvRecord) cur).map (acc ++ ·) ∧
    Increasing acc

theorem streamInv_start (bs : List UInt8) : StreamInv bs bs [] := by
  refine ⟨?_, List.Pairwise.nil⟩
  cases decodeMany (α := TlvRecord) bs <;> rfl

/-- At the end of the input the run is `acc`, and the stream decodes to it. -/
theorem streamInv_done (bs : List UInt8) (acc : List TlvRecord) (h : StreamInv bs [] acc) :
    TlvStream.decode bs = some ⟨acc, h.2⟩ := by
  have h1 : decodeMany (α := TlvRecord) bs = some acc := by
    rw [h.1]; simp [decodeMany]
  simp [TlvStream.decode, h1, h.2]

/-- A record that fails to decode fails the stream. -/
theorem streamInv_fail (bs cur : List UInt8) (acc : List TlvRecord) (h : StreamInv bs cur acc)
    (hne : cur ≠ []) (hd : Codec.decode (α := TlvRecord) cur = none) :
    TlvStream.decode bs = none := by
  have h1 : decodeMany (α := TlvRecord) bs = none := by
    rw [h.1, decodeMany_fail cur hne hd]; rfl
  simp [TlvStream.decode, h1]

/-- A record whose type is not above the last one read fails the stream. -/
theorem streamInv_order (bs cur rest : List UInt8) (acc : List TlvRecord) (r : TlvRecord)
    (h : StreamInv bs cur acc) (hne : cur ≠ [])
    (hd : Codec.decode (α := TlvRecord) cur = some (r, rest))
    (hacc : acc ≠ []) (hle : r.type ≤ (acc.getLast hacc).type) :
    TlvStream.decode bs = none := by
  have h1 := h.1
  rw [decodeMany_step cur rest r hne hd] at h1
  unfold TlvStream.decode
  rw [h1]
  cases hm : decodeMany (α := TlvRecord) rest with
  | none => rfl
  | some l =>
    simp only [Option.map_some]
    rw [dif_neg]
    intro hinc
    unfold Increasing at hinc
    rw [List.pairwise_append] at hinc
    have := hinc.2.2 (acc.getLast hacc) (List.getLast_mem hacc) r (by simp)
    rw [UInt64.lt_iff_toNat_lt] at this; rw [UInt64.le_iff_toNat_le] at hle; omega

/-- A record whose type is above the last one read extends the run. -/
theorem streamInv_step (bs cur rest : List UInt8) (acc : List TlvRecord) (r : TlvRecord)
    (h : StreamInv bs cur acc) (hne : cur ≠ [])
    (hd : Codec.decode (α := TlvRecord) cur = some (r, rest))
    (hlt : ∀ hacc : acc ≠ [], (acc.getLast hacc).type < r.type) :
    StreamInv bs rest (acc ++ [r]) := by
  refine ⟨?_, ?_⟩
  · rw [h.1, decodeMany_step cur rest r hne hd]
    cases decodeMany (α := TlvRecord) rest <;> simp
  · unfold Increasing
    rw [List.pairwise_append]
    refine ⟨h.2, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    have hacc : acc ≠ [] := List.ne_nil_of_mem ha
    have hl := hlt hacc
    have hpw := h.2
    unfold Increasing at hpw
    rw [UInt64.lt_iff_toNat_lt] at hl ⊢
    rw [← List.dropLast_append_getLast hacc] at ha hpw
    rw [List.pairwise_append] at hpw
    rcases List.mem_append.mp ha with hm | hm
    · have := hpw.2.2 a hm _ (List.mem_singleton_self _)
      rw [UInt64.lt_iff_toNat_lt] at this
      omega
    · rw [List.mem_singleton] at hm
      rw [hm]; exact hl

end PqGoose.Wire
