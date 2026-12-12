import BtcLean.Serialize.CompactSize
import BtcLean.Serialize.Bytes
/-!
  # Big-endian integers and BigSize

  Lightning writes its integers big-endian, where Bitcoin and btclean write
  them little-endian. This module gets the big-endian forms from btclean's
  little-endian primitive by reversing the bytes, so that the bit-level
  argument stays in one place, and then defines BOLT 1's BigSize: a marker
  byte and a big-endian payload, accepted only in its shortest form.

  The BigSize forms, from BOLT 1 as recalled and not re-read:

  * `n < 0xfd`: one byte, `[n]`
  * `n < 2^16`: `0xfd` and a big-endian `u16`
  * `n < 2^32`: `0xfe` and a big-endian `u32`
  * otherwise: `0xff` and a big-endian `u64`

  BigSize is btclean's CompactSize with the payload reversed, and the proofs
  below follow `BtcLean.CompactSize` step for step.

  Checked claims:

  * `decodeBitVecBE_encodeBitVecBE` and `decodeBitVecBE_canonical`: the
    big-endian `n`-byte codec satisfies both laws.
  * `BigSize.decode_encode` and `BigSize.decode_canonical`: BigSize satisfies
    both laws, so a decoder that accepts a value accepted its shortest
    encoding and nothing else.
  * `BigSize.encode_length`: the encoding is 1, 3, 5 or 9 bytes, by the value.
-/

namespace PqChain.Wire

open BtcLean BtcLean.Serialize

/-! ## Big-endian fixed width -/

/-- The `n` bytes of a word, high byte first. -/
def encodeBitVecBE (n : Nat) (v : BitVec (8 * n)) : List UInt8 :=
  (encodeBitVecLE n v).reverse

/-- Read `n` bytes, high byte first. -/
def decodeBitVecBE (n : Nat) (bs : List UInt8) : Option (BitVec (8 * n) × List UInt8) :=
  if n ≤ bs.length then
    match decodeBitVecLE n (bs.take n).reverse with
    | some (v, []) => some (v, bs.drop n)
    | _ => none
  else none

/-- A big-endian word of `n` bytes is `n` bytes long. -/
theorem encodeBitVecBE_length (n : Nat) (v : BitVec (8 * n)) :
    (encodeBitVecBE n v).length = n := by
  simp [encodeBitVecBE, encodeBitVecLE_length]

/-- Encoding a word big-endian and decoding returns it and the trailing bytes. -/
theorem decodeBitVecBE_encodeBitVecBE (n : Nat) (v : BitVec (8 * n)) (rest : List UInt8) :
    decodeBitVecBE n (encodeBitVecBE n v ++ rest) = some (v, rest) := by
  have hlen := encodeBitVecBE_length n v
  have hle : n ≤ (encodeBitVecBE n v ++ rest).length := by simp [hlen]
  have htake : (encodeBitVecBE n v ++ rest).take n = encodeBitVecBE n v := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (encodeBitVecBE n v ++ rest).drop n = rest := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  have hdec := decodeBitVecLE_encodeBitVecLE n v []
  rw [List.append_nil] at hdec
  unfold decodeBitVecBE
  simp only [hle, ite_true]
  rw [htake, hdrop]
  unfold encodeBitVecBE
  rw [List.reverse_reverse, hdec]

/-- An input the big-endian decoder accepts starts with the encoding of the
word returned, and the rest is the tail returned. -/
theorem decodeBitVecBE_canonical (n : Nat) (bs : List UInt8) (v : BitVec (8 * n))
    (rest : List UInt8) :
    decodeBitVecBE n bs = some (v, rest) → bs = encodeBitVecBE n v ++ rest := by
  intro h
  unfold decodeBitVecBE at h
  by_cases hle : n ≤ bs.length
  · simp only [hle, ite_true] at h
    cases hd : decodeBitVecLE n (bs.take n).reverse with
    | none => simp [hd] at h
    | some p =>
      obtain ⟨w, r⟩ := p
      cases r with
      | cons _ _ => simp [hd] at h
      | nil =>
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hc := decodeBitVecLE_canonical n _ w [] hd
        rw [List.append_nil] at hc
        have htake : bs.take n = encodeBitVecBE n w := by
          rw [encodeBitVecBE, ← hc, List.reverse_reverse]
        rw [← htake, List.take_append_drop]
  · simp only [hle, ite_false] at h
    cases h

/-- The big-endian codec for an `n`-byte word. -/
@[reducible] def bitVecCodecBE (n : Nat) : Codec (BitVec (8 * n)) where
  encode := encodeBitVecBE n
  decode := decodeBitVecBE n
  decode_encode := decodeBitVecBE_encodeBitVecBE n
  decode_canonical := decodeBitVecBE_canonical n

/-- A big-endian `u16`, as BOLT 1 writes it. -/
structure U16 where
  /-- The value. -/
  val : BitVec 16
  deriving DecidableEq, Repr

/-- A `u16` is its 16-bit word. -/
def U16.equiv : U16 ≃ BitVec (8 * 2) where
  toFun u := u.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The codec of a big-endian `u16`: two bytes, high byte first. -/
instance instCodecU16 : Codec U16 := Codec.ofEquiv U16.equiv (bitVecCodecBE 2)

/-- A `u16` is two bytes. -/
theorem U16.encode_length (u : U16) : (Codec.encode u).length = 2 :=
  encodeBitVecBE_length 2 u.val

/-- The `u16` with the value `n`, reduced modulo 2^16. -/
def U16.ofNat (n : Nat) : U16 := ⟨BitVec.ofNat 16 n⟩

/-! ## BigSize -/

namespace BigSize

/-- The `byteWidth` big-endian bytes of `n`'s low `8 * byteWidth` bits. -/
def encodeFixedWidth (byteWidth : Nat) (n : UInt64) : List UInt8 :=
  encodeBitVecBE byteWidth (n.toBitVec.setWidth (8 * byteWidth))

/-- A payload is `byteWidth` bytes long. -/
theorem encodeFixedWidth_length (byteWidth : Nat) (n : UInt64) :
    (encodeFixedWidth byteWidth n).length = byteWidth :=
  encodeBitVecBE_length byteWidth _

/-- Decode a `byteWidth`-byte big-endian payload, rejecting a value below
`minValue`, which a shorter form would have carried. -/
def decodeFixedWidth (byteWidth minValue : Nat) (bs : List UInt8) :
    Option (UInt64 × List UInt8) := do
  let (w, rest) ← decodeBitVecBE byteWidth bs
  guard (minValue ≤ w.toNat)
  return (⟨w.setWidth 64⟩, rest)

/-- A value in this form's range, encoded as its payload and decoded, comes
back with the trailing bytes. -/
theorem decodeFixedWidth_encodeFixedWidth (byteWidth minValue : Nat) (n : UInt64)
    (hlo : minValue ≤ n.toNat) (hhi : n.toNat < 2 ^ (8 * byteWidth)) (xs : List UInt8) :
    decodeFixedWidth byteWidth minValue (encodeFixedWidth byteWidth n ++ xs) = some (n, xs) := by
  have hw : (n.toBitVec.setWidth (8 * byteWidth)).toNat = n.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hhi
  simp only [encodeFixedWidth, decodeFixedWidth, decodeBitVecBE_encodeBitVecBE,
    Option.bind_eq_bind, Option.bind_some, hw]
  unfold guard
  rw [ite_eq_left hlo]
  simp [setWidth_setWidth_eq_self hhi, UInt64.ofBitVec_toBitVec]

/-- A payload the decoder accepts holds a value in the form's range and is
exactly that value's payload. -/
theorem decodeFixedWidth_canonical (byteWidth minValue : Nat) (hbw : 8 * byteWidth ≤ 64)
    (bs : List UInt8) (n : UInt64) (rest : List UInt8) :
    decodeFixedWidth byteWidth minValue bs = some (n, rest) →
      minValue ≤ n.toNat ∧ n.toNat < 2 ^ (8 * byteWidth) ∧
        bs = encodeFixedWidth byteWidth n ++ rest := by
  intro parses
  unfold decodeFixedWidth at parses
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parses
  obtain ⟨⟨w, rest'⟩, hd, _, hg, parses⟩ := parses
  dsimp only at hg parses
  unfold guard at hg
  by_cases hw : minValue ≤ w.toNat
  · rw [ite_eq_left hw] at hg
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at parses
    obtain ⟨rfl, rfl⟩ := parses
    have hwlt : w.toNat < 2 ^ (8 * byteWidth) := w.isLt
    have hw64 : w.toNat < 2 ^ 64 := lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by omega) hbw)
    have hval : (⟨w.setWidth 64⟩ : UInt64).toNat = w.toNat := by
      rw [UInt64.toNat_ofBitVec, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hw64
    refine ⟨?_, ?_, ?_⟩
    · rw [hval]; exact hw
    · rw [hval]; exact hwlt
    · have hbs := decodeBitVecBE_canonical byteWidth bs w rest' hd
      have hb : encodeFixedWidth byteWidth (⟨w.setWidth 64⟩ : UInt64)
          = encodeBitVecBE byteWidth w := by
        unfold encodeFixedWidth
        rw [UInt64.toBitVec_ofBitVec, setWidth_setWidth_eq_self hw64]
      rw [hbs, hb]
  · rw [ite_eq_right hw] at hg
    simp at hg

/-- The shortest BigSize encoding of a `UInt64`. -/
def encode (n : UInt64) : List UInt8 :=
  if n < 0xFD then [n.toUInt8]
  else if n < 2 ^ 16 then 0xFD :: encodeFixedWidth 2 n
  else if n < 2 ^ 32 then 0xFE :: encodeFixedWidth 4 n
  else 0xFF :: encodeFixedWidth 8 n

/-- Decode a BigSize from the front of the input. A form longer than the value
needs, and an input that ends early, are rejected. -/
def decode (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match bs with
  | [] => none
  | h :: t =>
    if h < 0xFD then some (h.toUInt64, t)
    else if h = 0xFD then decodeFixedWidth 2 0xFD t
    else if h = 0xFE then decodeFixedWidth 4 (2 ^ 16) t
    else if h = 0xFF then decodeFixedWidth 8 (2 ^ 32) t
    else none

private theorem decode_FD (t : List UInt8) :
    decode (0xFD :: t) = decodeFixedWidth 2 0xFD t := rfl

private theorem decode_FE (t : List UInt8) :
    decode (0xFE :: t) = decodeFixedWidth 4 (2 ^ 16) t := rfl

private theorem decode_FF (t : List UInt8) :
    decode (0xFF :: t) = decodeFixedWidth 8 (2 ^ 32) t := rfl

/-- Encoding a value and decoding returns it and the trailing bytes. -/
theorem decode_encode (n : UInt64) (xs : List UInt8) : decode (encode n ++ xs) = some (n, xs) := by
  unfold encode
  split_ifs with h1 h2 h3
  · have hn : n.toNat < 0xFD := UInt64.lt_iff_toNat_lt.mp h1
    have hb : n.toUInt8 < (0xFD : UInt8) := by
      rw [UInt8.lt_iff_toNat_lt, UInt64.toNat_toUInt8]
      simp only [UInt8.reduceToNat]
      omega
    have hv : n.toUInt8.toUInt64 = n := by
      apply UInt64.toNat_inj.mp
      rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
      omega
    simp [decode, hb, hv]
  · rw [List.cons_append, decode_FD]
    exact decodeFixedWidth_encodeFixedWidth 2 0xFD n
      (by simpa using UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h1))
      (by simpa using! UInt64.lt_iff_toNat_lt.mp h2) xs
  · rw [List.cons_append, decode_FE]
    exact decodeFixedWidth_encodeFixedWidth 4 (2 ^ 16) n
      (by simpa using! UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h2))
      (by simpa using! UInt64.lt_iff_toNat_lt.mp h3) xs
  · rw [List.cons_append, decode_FF]
    exact decodeFixedWidth_encodeFixedWidth 8 (2 ^ 32) n
      (by simpa using! UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h3))
      n.toBitVec.isLt xs

/-- An input the decoder accepts starts with the shortest encoding of the value
returned, and the rest is the tail returned. -/
theorem decode_canonical (bs : List UInt8) (n : UInt64) (rest : List UInt8) :
    decode bs = some (n, rest) → bs = encode n ++ rest := by
  intro parses
  match bs with
  | [] => simp [decode] at parses
  | h :: t =>
    simp only [decode] at parses
    split_ifs at parses with c1 c2 c3 c4
    · simp only [Option.some.injEq, Prod.mk.injEq] at parses
      obtain ⟨rfl, rfl⟩ := parses
      have h253 : h.toUInt64 < 0xFD := by simpa [UInt8.lt_iff_toNat_lt] using! c1
      simp [encode, h253]
    · subst c2
      obtain ⟨hlo, hhi, rfl⟩ := decodeFixedWidth_canonical 2 0xFD (by decide) t n rest parses
      have hn1 : ¬ n < 0xFD := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by simpa using hlo))
      have hn2 : n < 2 ^ 16 := UInt64.lt_iff_toNat_lt.mpr (by simpa using! hhi)
      simp [encode, hn1, hn2]
    · subst c3
      obtain ⟨hlo, hhi, rfl⟩ := decodeFixedWidth_canonical 4 (2 ^ 16) (by decide) t n rest parses
      have hn1 : ¬ n < 2 ^ 16 :=
        UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by simpa using! hlo))
      have hn2 : n < 2 ^ 32 := UInt64.lt_iff_toNat_lt.mpr (by simpa using! hhi)
      have hn0 : ¬ n < 0xFD := fun hc => hn1 (UInt64.lt_trans hc (by decide))
      simp [encode, hn0, hn1, hn2]
    · subst c4
      obtain ⟨hlo, hhi, rfl⟩ := decodeFixedWidth_canonical 8 (2 ^ 32) (by decide) t n rest parses
      have hn1 : ¬ n < 2 ^ 32 :=
        UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by simpa using! hlo))
      have hn2 : ¬ n < 2 ^ 16 := fun hc => hn1 (UInt64.lt_trans hc (by decide))
      have hn0 : ¬ n < 0xFD := fun hc => hn1 (UInt64.lt_trans hc (by decide))
      simp [encode, hn0, hn2, hn1]

/-- The number of bytes BigSize takes for the value `n`. -/
def len (n : Nat) : Nat :=
  if n < 0xFD then 1 else if n < 2 ^ 16 then 3 else if n < 2 ^ 32 then 5 else 9

/-- The encoding of `n` is `len n` bytes long. -/
theorem encode_length (n : UInt64) : (encode n).length = len n.toNat := by
  have e1 : n < 0xFD ↔ n.toNat < 0xFD := UInt64.lt_iff_toNat_lt
  have e2 : n < 2 ^ 16 ↔ n.toNat < 2 ^ 16 := by rw [UInt64.lt_iff_toNat_lt]; rfl
  have e3 : n < 2 ^ 32 ↔ n.toNat < 2 ^ 32 := by rw [UInt64.lt_iff_toNat_lt]; rfl
  unfold encode len
  simp only [e1, e2, e3]
  split_ifs <;> simp [encodeFixedWidth_length]

end BigSize

/-- A number written as a BigSize. A structure, so that its codec is not taken
for the fixed-width `UInt64` codec of btclean. -/
structure BigSizeNum where
  /-- The value. -/
  val : UInt64
  deriving DecidableEq, Repr

/-- The codec of a BigSize number. -/
instance instCodecBigSizeNum : Codec BigSizeNum where
  encode n := BigSize.encode n.val
  decode bs := (BigSize.decode bs).map fun p => (⟨p.1⟩, p.2)
  decode_encode n rest := by simp [BigSize.decode_encode]
  decode_canonical bs n rest h := by
    obtain ⟨⟨v, r⟩, hd, hp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact BigSize.decode_canonical bs v r hd

end PqChain.Wire
