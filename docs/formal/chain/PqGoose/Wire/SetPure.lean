import PqChain.Wire.Messages
/-!
  # A message's TLV set, in the shape the Go decoders take

  `PqChain.Wire.Schema` decodes a message's TLV set in one expression: read
  the stream, look each field up, and accept the result only if it encodes
  back to the records read. Package `pqwire` runs the same three steps as
  three functions: `readSet`, a set's `fromRecords`, and `checkCanonical`.
  These lemmas restate the Lean decoders in that shape, so that a proof of
  each Go step can be matched to one Lean step.

  The value codecs are whole codecs, so a value's decoder is fixed by its
  encoder: `decode bs = some a` exactly when `bs = encode a`
  (`whole_decode_eq_some`). The Go value decoders are proved against that
  characterisation rather than against each Lean decoder's own steps.

  Checked claims:

  * `decode_eq_readSetL`, `decodeLenient_eq_readSetL`: a schema's strict and
    lenient decoders are `readSetL` followed by `ofList`.
  * `lookup_eq`: a field's lookup is `List.find?` followed by the value's
    decoder.
  * `lookup_fixed`: for a fixed-width value, the lookup succeeds exactly when
    the record is present and its value has the width.
  * `find?_of_prefix`, `find?_none_of_all`: what the Go `lookup` loop finds
    is `List.find?`.
  * `lenient_step` and its companions: what the Go `readSet` loop keeps is
    what `readSetL` keeps.
-/

namespace PqGoose.Wire

open PqChain.Wire BtcLean BtcLean.Serialize

/-! ## Whole codecs are fixed by their encoders -/

/-- A whole codec decodes `bs` to `a` exactly when `bs` is `a`'s encoding. -/
theorem whole_decode_eq_some {α : Type} [WholeCodec α] (bs : List UInt8) (a : α) :
    WholeCodec.decode bs = some a ↔ bs = WholeCodec.encode a := by
  constructor
  · exact WholeCodec.decode_canonical bs a
  · intro h; subst h; exact WholeCodec.decode_encode a

/-- A whole codec rejects an input that is no value's encoding. -/
theorem whole_decode_eq_none {α : Type} [WholeCodec α] (bs : List UInt8)
    (h : ∀ a : α, bs ≠ WholeCodec.encode a) : WholeCodec.decode (α := α) bs = none := by
  cases hd : WholeCodec.decode (α := α) bs with
  | none => rfl
  | some a => exact absurd (WholeCodec.decode_canonical bs a hd) (h a)

/-- A fixed-width value read as a whole TLV value: present exactly when the
input has the width, and then the input itself. -/
theorem decode_fixed (n : Nat) [inst : TlvValue (Bytes n)]
    (henc : ∀ a : Bytes n, inst.encode a = a.1) (bs : List UInt8) :
    WholeCodec.decode (α := Bytes n) bs =
      if h : bs.length = n then some ⟨bs, h⟩ else none := by
  split
  · rename_i h
    rw [whole_decode_eq_some]
    exact (henc ⟨bs, h⟩).symm
  · rename_i h
    apply whole_decode_eq_none
    intro a ha
    apply h
    have : WholeCodec.encode a = a.1 := henc a
    rw [ha, this, a.2]

/-! ## Looking a field up -/

/-- A field's lookup is `List.find?` on the type, then the value's decoder. -/
theorem lookup_eq (t : UInt64) (α : Type) [TlvValue α] (rs : List TlvRecord) :
    Field.lookup t α rs =
      match rs.find? (fun r => r.type == t) with
      | some r => (WholeCodec.decode (α := α) r.value.1).map fun a => ⟨a⟩
      | none => none := by
  unfold Field.lookup
  cases h : rs.find? (fun r => r.type == t) with
  | none => rfl
  | some r =>
    have ht : r.type = t := by simpa using List.find?_some h
    simp [Field.ofRecord, ht]

/-- The bytes a fixed-width field takes: those of the record of its type, if
there is one and it has the width. -/
def fixedLookup (rs : List TlvRecord) (t : UInt64) (n : Nat) : Option (List UInt8) :=
  match rs.find? (fun r => r.type == t) with
  | some r => if r.value.1.length = n then some r.value.1 else none
  | none => none

/-- A fixed-width field's lookup is `fixedLookup`. -/
theorem lookup_fixed (t : UInt64) (n : Nat) [inst : TlvValue (Bytes n)]
    (henc : ∀ a : Bytes n, inst.encode a = a.1) (rs : List TlvRecord) :
    (Field.lookup t (Bytes n) rs).map (fun f => f.val.1) = fixedLookup rs t n := by
  rw [lookup_eq, fixedLookup]
  cases rs.find? (fun r => r.type == t) with
  | none => rfl
  | some r =>
    simp only
    rw [decode_fixed n henc]
    split <;> simp [*]

/-- The fixed-width instances of `PqChain.Wire.Fields` encode a value as its
bytes. -/
theorem enc32 (a : Bytes 32) : instTlvValueBytes32.encode a = a.1 := rfl
theorem enc48 (a : Bytes 48) : instTlvValueBytes48.encode a = a.1 := rfl
theorem enc66 (a : Bytes 66) : instTlvValueBytes66.encode a = a.1 := rfl
theorem enc67 (a : Bytes 67) : instTlvValueBytes67.encode a = a.1 := rfl
theorem enc134 (a : Bytes 134) : instTlvValueBytes134.encode a = a.1 := rfl

/-- A lookup that `fixedLookup` answers with `bs` returns the field holding
`bs`. -/
theorem lookup_fixed_some (t : UInt64) (n : Nat) [inst : TlvValue (Bytes n)]
    (henc : ∀ a : Bytes n, inst.encode a = a.1) (rs : List TlvRecord) (bs : List UInt8)
    (h : fixedLookup rs t n = some bs) :
    ∃ hl : bs.length = n, Field.lookup t (Bytes n) rs = some ⟨⟨bs, hl⟩⟩ := by
  have e := lookup_fixed t n henc rs
  rw [h] at e
  obtain ⟨f, hf, hv⟩ := Option.map_eq_some_iff.mp e
  refine ⟨hv ▸ f.val.2, ?_⟩
  rw [hf]
  obtain ⟨⟨v, hv'⟩⟩ := f
  simp only at hv
  subst hv
  rfl

/-- A lookup that `fixedLookup` refuses fails. -/
theorem lookup_fixed_none (t : UInt64) (n : Nat) [inst : TlvValue (Bytes n)]
    (henc : ∀ a : Bytes n, inst.encode a = a.1) (rs : List TlvRecord)
    (h : fixedLookup rs t n = none) : Field.lookup t (Bytes n) rs = none := by
  have e := lookup_fixed t n henc rs
  rw [h] at e
  exact Option.map_eq_none_iff.mp e

/-! ## The Go `lookup` loop -/

/-- When no record before index `i` has type `t` and the record at `i` has
it, `find?` returns the record at `i`. -/
theorem find?_of_prefix (rs : List TlvRecord) (t : UInt64) (i : Nat) (hi : i < rs.length)
    (hpre : ∀ j (hj : j < i), (rs[j]'(by omega)).type ≠ t) (ht : rs[i].type = t) :
    rs.find? (fun r => r.type == t) = some rs[i] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using ht, i, hi, rfl, ?_⟩
  intro j hj
  simpa using hpre j hj

/-- When no record has type `t`, `find?` finds nothing. -/
theorem find?_none_of_all (rs : List TlvRecord) (t : UInt64)
    (h : ∀ j (hj : j < rs.length), rs[j].type ≠ t) :
    rs.find? (fun r => r.type == t) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simpa using h j hj

/-! ## The strict and the lenient decoder, as Go runs them -/

/-- What `readSet` keeps of a stream's records: strictly, all of them;
leniently, none if one has an unknown even type, and otherwise the known
ones. -/
def keepL (known : List UInt64) (lenient : Bool) (rs : List TlvRecord) :
    Option (List TlvRecord) :=
  if lenient then
    if rs.all (fun x => x.type ∈ known || x.type % 2 == 1) then
      some (rs.filter (fun x => x.type ∈ known))
    else none
  else some rs

/-- What `readSet` returns: the stream's records, kept as `keepL` keeps them. -/
def readSetL (known : List UInt64) (lenient : Bool) (bs : List UInt8) :
    Option (List TlvRecord) :=
  (TlvStream.decode bs).bind fun s => keepL known lenient s.1

/-- What a set's decoder returns from the records `readSet` kept: the set read
from them, if it encodes back to exactly those records. -/
def ofList {R : Type} (S : Schema R) (rs : List TlvRecord) : Option R :=
  (S.ofRecords rs).bind fun r => if (S.toStream r).1 = rs then some r else none

/-- The strict decoder is `readSetL` without leniency, then `ofList`. -/
theorem decode_eq_readSetL {R : Type} (S : Schema R) (bs : List UInt8) :
    S.decode bs = (readSetL S.known false bs).bind (ofList S) := by
  unfold Schema.decode readSetL keepL
  have e : WholeCodec.decode (α := TlvStream) bs = TlvStream.decode bs := rfl
  rw [e]
  cases TlvStream.decode bs with
  | none => rfl
  | some s => simp [ofList, Schema.ofStream]

/-- The lenient decoder is `readSetL` with leniency, then `ofList`. -/
theorem decodeLenient_eq_readSetL {R : Type} (S : Schema R) (bs : List UInt8) :
    S.decodeLenient bs = (readSetL S.known true bs).bind (ofList S) := by
  unfold Schema.decodeLenient readSetL keepL
  have e : WholeCodec.decode (α := TlvStream) bs = TlvStream.decode bs := rfl
  rw [e]
  cases TlvStream.decode bs with
  | none => rfl
  | some s =>
    simp only [Option.bind_some, ↓reduceIte]
    split
    · simp [ofList, Schema.ofStream]
    · rfl

/-- A set's decoder by leniency. -/
def decodeBy {R : Type} (S : Schema R) (lenient : Bool) (bs : List UInt8) : Option R :=
  if lenient then S.decodeLenient bs else S.decode bs

theorem decodeBy_eq {R : Type} (S : Schema R) (lenient : Bool) (bs : List UInt8) :
    decodeBy S lenient bs = (readSetL S.known lenient bs).bind (ofList S) := by
  cases lenient
  · exact decode_eq_readSetL S bs
  · exact decodeLenient_eq_readSetL S bs

/-- The lenient loop's invariant after `n` records: none of them is an
unknown even record, and `kept` is the known ones. -/
def LenientInv (known : List UInt64) (rs : List TlvRecord) (n : Nat) (kept : List TlvRecord) :
    Prop :=
  ((rs.take n).all fun x => x.type ∈ known || x.type % 2 == 1) = true ∧
    kept = (rs.take n).filter (fun x => x.type ∈ known)

/-- The lenient loop so far: every record seen is known or odd, and the kept
records are the known ones. -/
theorem lenient_step (known : List UInt64) (seen kept : List TlvRecord) (x : TlvRecord)
    (h : (seen.all fun x => x.type ∈ known || x.type % 2 == 1) = true)
    (hk : kept = seen.filter (fun x => x.type ∈ known)) (hx : x.type ∈ known) :
    ((seen ++ [x]).all fun x => x.type ∈ known || x.type % 2 == 1) = true ∧
      kept ++ [x] = (seen ++ [x]).filter (fun x => x.type ∈ known) := by
  refine ⟨?_, ?_⟩
  · simp only [List.all_append, h, List.all_cons, List.all_nil, Bool.true_and, Bool.and_true]
    simp [hx]
  · rw [hk, List.filter_append]
    simp [hx]

/-- An unknown odd record is skipped. -/
theorem lenient_skip (known : List UInt64) (seen kept : List TlvRecord) (x : TlvRecord)
    (h : (seen.all fun x => x.type ∈ known || x.type % 2 == 1) = true)
    (hk : kept = seen.filter (fun x => x.type ∈ known)) (hx : x.type ∉ known)
    (hodd : x.type % 2 = 1) :
    ((seen ++ [x]).all fun x => x.type ∈ known || x.type % 2 == 1) = true ∧
      kept = (seen ++ [x]).filter (fun x => x.type ∈ known) := by
  refine ⟨?_, ?_⟩
  · simp only [List.all_append, h, List.all_cons, List.all_nil, Bool.true_and, Bool.and_true]
    simp [hodd]
  · rw [hk, List.filter_append]
    simp [hx]

/-- An unknown even record fails the lenient decoder. -/
theorem lenient_fail (known : List UInt64) (rs seen : List TlvRecord) (x : TlvRecord)
    (rest : List TlvRecord) (hrs : rs = seen ++ x :: rest) (hx : x.type ∉ known)
    (heven : x.type % 2 = 0) : keepL known true rs = none := by
  subst hrs
  simp [keepL, hx, heven]

/-- At the end of the lenient loop, `keepL` keeps what the loop kept. -/
theorem lenient_done (known : List UInt64) (rs kept : List TlvRecord)
    (h : (rs.all fun x => x.type ∈ known || x.type % 2 == 1) = true)
    (hk : kept = rs.filter (fun x => x.type ∈ known)) : keepL known true rs = some kept := by
  simp [keepL, h, hk]

/-! ## The Go `sameRecords` loop -/

/-- Two lists of records are equal exactly when they have the same length and
agree, type and value, at every index. -/
theorem records_eq_iff (as bs : List TlvRecord) :
    as = bs ↔ as.length = bs.length ∧
      ∀ i (ha : i < as.length) (hb : i < bs.length),
        as[i].type = bs[i].type ∧ as[i].value.1 = bs[i].value.1 := by
  constructor
  · rintro rfl; exact ⟨rfl, fun i _ _ => ⟨rfl, rfl⟩⟩
  · rintro ⟨hl, h⟩
    apply List.ext_getElem hl
    intro i ha hb
    obtain ⟨h1, h2⟩ := h i ha hb
    cases h3 : as[i]
    cases h4 : bs[i]
    rw [h3, h4] at h1 h2
    simp only at h1 h2
    subst h1
    congr 1
    exact Subtype.ext h2

end PqGoose.Wire
