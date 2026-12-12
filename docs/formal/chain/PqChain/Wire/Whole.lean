import BtcLean.Serialize.Codec
/-!
  # Codecs that consume their whole input

  btclean's `Codec` decodes a prefix and returns the tail, which suits a value
  whose encoding says where it ends. Two things on the Lightning wire do not
  say where they end. A TLV value is delimited by the length in front of it,
  not by its own bytes, and a TLV stream runs to the end of the message
  (BOLT 1, recalled). Neither can satisfy `Codec`'s round trip law for every
  tail, since a decoder that reads to the end cannot tell the tail from more
  of the value.

  `WholeCodec` is the same pair of laws for a decoder that must consume the
  whole input: decoding an encoding returns the value, and every accepted
  input is the encoding of the value returned. This module connects it to
  `Codec` in three ways: a `Codec` decoded with nothing left over, a `Codec`
  followed by a `WholeCodec`, and a run of `Codec` values to the end of the
  input.

  Checked claims:

  * `WholeCodec.ofCodec`: a prefix codec read to the end of its input is a
    whole codec.
  * `instWholeCodecProd`: a prefix codec followed by a whole codec is a whole
    codec.
  * `decodeMany_encodeMany` and `decodeMany_canonical`: a run of values, each
    with a non-empty encoding, read to the end of the input, satisfies both
    laws.
  * `encodeMany_length`: the encoding of a run is the sum of its parts.
-/

namespace PqChain.Wire

open BtcLean.Serialize

/-- A codec whose decoder consumes its whole input, with the round trip and
canonicality laws stated for the whole input. -/
class WholeCodec (α : Type) where
  /-- Serialize a value. -/
  encode : α → List UInt8
  /-- Parse a value from the whole input. -/
  decode : List UInt8 → Option α
  /-- Decoding an encoding returns the value. -/
  decode_encode : ∀ a : α, decode (encode a) = some a
  /-- An accepted input is exactly the encoding of the value returned. -/
  decode_canonical : ∀ (bs : List UInt8) (a : α), decode bs = some a → bs = encode a

/-- Two values with the same whole encoding are equal. -/
theorem WholeCodec.encode_injective {α : Type} [WholeCodec α] {a b : α}
    (h : WholeCodec.encode a = WholeCodec.encode b) : a = b := by
  have ha := WholeCodec.decode_encode a
  rw [h, WholeCodec.decode_encode b] at ha
  exact (Option.some.inj ha).symm

/-! ## A prefix codec read to the end -/

/-- Decode a value with a prefix codec and require that nothing is left. -/
def decodeExact {α : Type} [Codec α] (bs : List UInt8) : Option α :=
  match Codec.decode (α := α) bs with
  | some (a, []) => some a
  | _ => none

/-- Decoding the encoding of `a` with nothing after it returns `a`. -/
theorem decodeExact_encode {α : Type} [Codec α] (a : α) :
    decodeExact (Codec.encode a) = some a := by
  have h := Codec.decode_encode a ([] : List UInt8)
  rw [List.append_nil] at h
  simp [decodeExact, h]

/-- An input that `decodeExact` accepts is the encoding of the value returned. -/
theorem decodeExact_canonical {α : Type} [Codec α] (bs : List UInt8) (a : α) :
    decodeExact bs = some a → bs = Codec.encode a := by
  intro h
  unfold decodeExact at h
  cases hd : Codec.decode (α := α) bs with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨a', r⟩ := p
    cases r with
    | nil =>
      simp only [hd, Option.some.injEq] at h
      subst h
      simpa using Codec.decode_canonical bs a' [] hd
    | cons _ _ => simp [hd] at h

/-- A prefix codec read to the end of its input. -/
@[reducible] def WholeCodec.ofCodec (α : Type) [Codec α] : WholeCodec α where
  encode := Codec.encode
  decode := decodeExact
  decode_encode := decodeExact_encode
  decode_canonical := decodeExact_canonical

/-! ## A prefix codec followed by a whole codec -/

/-- Decode a prefix value, then the rest of the input as a whole value. -/
def decodeThen {α β : Type} [Codec α] [WholeCodec β] (bs : List UInt8) : Option (α × β) :=
  match Codec.decode (α := α) bs with
  | some (a, rest) => (WholeCodec.decode rest).map fun b => (a, b)
  | none => none

/-- A prefix codec followed by a whole codec is a whole codec. -/
instance instWholeCodecProd {α β : Type} [Codec α] [WholeCodec β] : WholeCodec (α × β) where
  encode p := Codec.encode p.1 ++ WholeCodec.encode p.2
  decode := decodeThen
  decode_encode p := by
    simp [decodeThen, Codec.decode_encode, WholeCodec.decode_encode]
  decode_canonical bs p h := by
    unfold decodeThen at h
    split at h
    · rename_i a rest hd
      obtain ⟨b, hb, hp⟩ := Option.map_eq_some_iff.mp h
      subst hp
      rw [Codec.decode_canonical bs a rest hd, WholeCodec.decode_canonical rest b hb]
    · cases h

/-! ## A run of values to the end of the input -/

/-- Encode a list of values one after another. -/
def encodeMany {α : Type} [Codec α] (l : List α) : List UInt8 :=
  l.flatMap Codec.encode

/-- Decode values one after another until the input is used up. A step that
consumes nothing is rejected, which is what makes the recursion terminate. -/
def decodeMany {α : Type} [Codec α] (bs : List UInt8) : Option (List α) :=
  match bs with
  | [] => some []
  | b :: bs' =>
    match Codec.decode (α := α) (b :: bs') with
    | none => none
    | some (a, rest) =>
      if rest.length < (b :: bs').length then
        (decodeMany rest).map (a :: ·)
      else none
termination_by bs.length

/-- The encoding of a run is the concatenation of its elements' encodings. -/
@[simp] theorem encodeMany_nil {α : Type} [Codec α] : encodeMany ([] : List α) = [] := rfl

/-- The encoding of `a :: l` is `a`'s encoding followed by `l`'s. -/
@[simp] theorem encodeMany_cons {α : Type} [Codec α] (a : α) (l : List α) :
    encodeMany (a :: l) = Codec.encode a ++ encodeMany l := by
  simp [encodeMany]

/-- The length of a run's encoding is the sum of its elements' lengths. -/
theorem encodeMany_length {α : Type} [Codec α] (l : List α) :
    (encodeMany l).length = (l.map fun a => (Codec.encode a).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- When every value has a non-empty encoding, decoding the encoding of a run
returns the run. -/
theorem decodeMany_encodeMany {α : Type} [Codec α]
    (hne : ∀ a : α, Codec.encode a ≠ []) (l : List α) :
    decodeMany (encodeMany l) = some l := by
  induction l with
  | nil => simp [decodeMany]
  | cons a l ih =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (hne a)
    have hdec := Codec.decode_encode a (encodeMany l)
    rw [encodeMany_cons, hx, List.cons_append]
    rw [hx, List.cons_append] at hdec
    rw [decodeMany, hdec]
    have hlt : (encodeMany l).length < (x :: (xs ++ encodeMany l)).length := by
      simp only [List.length_cons, List.length_append]
      omega
    simp only [hlt, ite_true, ih, Option.map_some]

/-- An input that `decodeMany` accepts is the encoding of the run returned. -/
theorem decodeMany_canonical {α : Type} [Codec α] (bs : List UInt8) (l : List α)
    (h : decodeMany bs = some l) : bs = encodeMany l := by
  induction hn : bs.length using Nat.strongRecOn generalizing bs l with
  | _ n ih =>
    match bs with
    | [] =>
      simp only [decodeMany, Option.some.injEq] at h
      subst h
      rfl
    | b :: bs' =>
      rw [decodeMany] at h
      split at h
      · cases h
      · rename_i a rest hd
        split at h
        · rename_i hlt
          obtain ⟨l', hl', hl⟩ := Option.map_eq_some_iff.mp h
          subst hl
          have hrest := ih rest.length (by omega) rest l' hl' rfl
          rw [Codec.decode_canonical _ _ _ hd, hrest, encodeMany_cons]
        · cases h

end PqChain.Wire
