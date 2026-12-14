import Vectors.Common
import PqChain.Wire.CommitmentSigned
/-!
  # Wire vectors

  The inputs are byte strings built from a seed: for each message, valid
  TLV streams of its schema and mutations of them that break one rule each.
  The verdicts are the Lean decoders' own. Each input goes through the
  strict decoder (`WholeCodec.decode`) and the lenient one
  (`Schema.decodeLenient`), and the vector records whether each accepted it
  and, for the lenient decoder, what it encodes back to when that differs
  from the input. A strict decoder that accepts returns the input when it
  encodes back (`Schema.decode_canonical`), so its encoding is not written.

  The emitter only builds bytes and calls the package's decoders. It makes
  no claim of its own about which inputs are valid.
-/

namespace Vectors.Wire

open Lean BtcLean BtcLean.Serialize PqChain.Wire Vectors

/-! ## Records as bytes -/

/-- The shortest BigSize encoding of a number. -/
def bigSize (n : Nat) : List UInt8 :=
  if n < 0xfd then [n.toUInt8]
  else if n < 0x10000 then 0xfd :: u16 n
  else if n < 0x100000000 then
    0xfe :: (u16 (n / 0x10000) ++ u16 n)
  else
    0xff :: (u16 (n / 2 ^ 48) ++ u16 (n / 2 ^ 32) ++ u16 (n / 0x10000) ++ u16 n)

/-- A record: a type and a value. -/
structure Rec where
  /-- The type. -/
  type : Nat
  /-- The value. -/
  value : List UInt8
  deriving Inhabited

/-- A record's bytes, with the shortest encodings. -/
def Rec.encode (r : Rec) : List UInt8 := bigSize r.type ++ bigSize r.value.length ++ r.value

/-- A stream's bytes. -/
def encodeRecs (rs : List Rec) : List UInt8 := rs.flatMap Rec.encode

/-! ## Value generators -/

/-- What a record's value holds. -/
inductive Kind where
  /-- A fixed number of bytes. -/
  | fixed (n : Nat)
  /-- A bare SHRINCS signature: the whole value. -/
  | shrincs
  /-- SHRINCS signatures, each with a `u16` length. -/
  | shrincsList
  /-- Funding nonces, 166 bytes each. -/
  | nonces
  /-- Pre-signatures, 133 bytes each, at least one. -/
  | preSigs
  /-- A flag with an empty value. -/
  | flag
  /-- Fixed bytes followed by a bare SHRINCS signature. -/
  | thenShrincs (n : Nat)
  /-- The P-521 HTLC signatures of a shape. -/
  | sigs (shape : List EntryKind)
  deriving Inhabited

/-- One record of a schema. -/
structure Spec where
  /-- The type. -/
  type : Nat
  /-- What the value holds. -/
  kind : Kind
  /-- Whether the record must be present. -/
  required : Bool
  deriving Inhabited

/-- A valid SHRINCS length. Mostly short, so the vectors stay small, with
the bounds and the stateless length now and then. -/
def shrincsLen : Gen Nat := do
  match ← below 8 with
  | 0 => pick [548, 4619, 5777]
  | 1 => pure 644
  | 2 => pure 854
  | _ => pure (548 + (← below 160))

/-- A value of a kind. -/
def value : Kind → Gen (List UInt8)
  | .fixed n => bytes n
  | .shrincs => do bytes (← shrincsLen)
  | .shrincsList => do
    let n ← below 3
    let mut out := []
    for _ in [0:n] do
      let len ← shrincsLen
      out := out ++ u16 len ++ (← bytes len)
    pure out
  | .nonces => do bytes (166 * (← below 3))
  | .preSigs => do bytes (133 * (1 + (← below 2)))
  | .flag => pure []
  | .thenShrincs n => do
    let a ← bytes n
    pure (a ++ (← bytes (← shrincsLen)))
  | .sigs shape => bytes (shape.foldl (fun acc k => acc + k.width) 0)

/-- A value of a kind that breaks the kind's own rule, where it has one
beyond its length. -/
def badValue : Kind → Gen (Option (List UInt8))
  | .shrincs => do pure (some (← bytes (← pick [547, 4620, 5776, 5778])))
  | .shrincsList => do
    let len ← pick [547, 4620]
    pure (some (u16 len ++ (← bytes len)))
  | .nonces => do pure (some (← bytes 165))
  | .preSigs => pure (some [])
  | .flag => pure (some [0])
  | .thenShrincs n => do pure (some (← bytes (n + (← pick [0, 547, 4620]))))
  | .sigs shape => do
    let w := shape.foldl (fun acc k => acc + k.width) 0
    pure (some (← bytes (w + 1)))
  | .fixed _ => pure none

/-- A valid stream of a schema: every required record, and each optional one
with even odds. -/
def sample (specs : List Spec) : Gen (List Rec) := do
  let mut out := []
  for s in specs do
    if s.required || (← below 2) = 0 then
      out := out ++ [⟨s.type, ← value s.kind⟩]
  pure out

/-! ## Mutations -/

/-- Insert a record into a stream at its place by type. -/
def insertSorted (r : Rec) : List Rec → List Rec
  | [] => [r]
  | x :: xs => if r.type < x.type then r :: x :: xs else x :: insertSorted r xs

/-- Unknown odd types and unknown even types, some needing a longer BigSize. -/
def oddTypes : List Nat := [1, 3, 9, 59, 75, 101, 253, 0xfffd, 0x10001]

/-- Unknown even types. -/
def evenTypes : List Nat := [0, 10, 76, 100, 254, 0x10000]

/-- The mutations of one valid stream, each named. The stream is assumed
non-empty; every schema has a required record. -/
def mutations (specs : List Spec) (rs : List Rec) : Gen (List (String × List UInt8)) := do
  let known := specs.map (·.type)
  let enc := encodeRecs rs
  let n := rs.length
  let i ← below n
  let r := rs.getD i default
  let odd ← pick (oddTypes.filter (· ∉ known))
  let even ← pick (evenTypes.filter (· ∉ known))
  let extra ← bytes (← below 4)
  let mut out : List (String × List UInt8) := [
    ("truncated", enc.take (enc.length - 1)),
    ("trailing byte", enc ++ [0]),
    ("unknown odd type", encodeRecs (insertSorted ⟨odd, extra⟩ rs)),
    ("unknown even type", encodeRecs (insertSorted ⟨even, extra⟩ rs)),
    ("unknown odd type out of order", enc ++ Rec.encode ⟨1, extra⟩),
    ("record dropped", encodeRecs (rs.eraseIdx i)),
    ("record duplicated", encodeRecs (rs.take (i + 1) ++ [r] ++ rs.drop (i + 1))),
    ("value one byte long", encodeRecs (rs.set i { r with value := r.value ++ [0] })),
    ("value one byte short", encodeRecs (rs.set i { r with value := r.value.dropLast })),
    ("non-minimal type", encodeRecs (rs.take i) ++
      ([0xfd] ++ u16 r.type ++ bigSize r.value.length ++ r.value) ++ encodeRecs (rs.drop (i + 1))),
    ("non-minimal length", encodeRecs (rs.take i) ++
      (bigSize r.type ++ [0xfd] ++ u16 r.value.length ++ r.value) ++
      encodeRecs (rs.drop (i + 1))),
    ("length past the end", enc ++ [0xfd, 0x01, 0x00, 0x00])]
  if n ≥ 2 then
    let j := if i + 1 < n then i else i - 1
    let a := rs.getD j default
    let b := rs.getD (j + 1) default
    out := out ++ [("records swapped", encodeRecs ((rs.set j b).set (j + 1) a))]
  for s in specs do
    if let some v ← badValue s.kind then
      out := out ++ [(s!"type {s.type} bad value",
        encodeRecs (insertSorted ⟨s.type, v⟩ (rs.filter (·.type != s.type))))]
  pure out

/-! ## The messages -/

/-- A message's TLV set: its schema as records, and the Lean decoders. -/
structure Message where
  /-- The message's name. -/
  name : String
  /-- The records. -/
  specs : List Spec
  /-- The strict decoder: whether it accepts. -/
  strict : List UInt8 → Bool
  /-- The lenient decoder: the encoding of what it returns. -/
  lenient : List UInt8 → Option (List UInt8)

/-- A message from its TLV set type. -/
def mkMessage (name : String) (specs : List Spec) (R : Type) [WholeCodec R]
    (lenient : List UInt8 → Option R) : Message :=
  ⟨name, specs, fun bs => (WholeCodec.decode (α := R) bs).isSome,
    fun bs => (lenient bs).map WholeCodec.encode⟩

/-- A required record. -/
def req (t : Nat) (k : Kind) : Spec := ⟨t, k, true⟩

/-- An optional record. -/
def opt (t : Nat) (k : Kind) : Spec := ⟨t, k, false⟩

/-- The schemas, with the decoders of `PqChain.Wire.Messages`. -/
def messages : List Message := [
  mkMessage "open_channel"
    [req 4 (.fixed 134), req 40 (.fixed 402), req 42 (.fixed 193), req 44 (.fixed 32),
      req 60 (.fixed 134)]
    OpenChannelTlvs OpenChannelTlvs.schema.decodeLenient,
  mkMessage "funding_created"
    [req 2 (.fixed 200), req 50 .shrincs, req 58 (.fixed 200)]
    FundingCreatedTlvs FundingCreatedTlvs.schema.decodeLenient,
  mkMessage "channel_ready"
    [req 4 (.fixed 134), req 44 (.fixed 32), req 46 (.fixed 48), req 48 (.fixed 67),
      req 60 (.fixed 134)]
    ChannelReadyTlvs ChannelReadyTlvs.schema.decodeLenient,
  mkMessage "revoke_and_ack"
    [req 22 .nonces, req 44 (.fixed 32), req 46 (.fixed 48), req 48 (.fixed 67),
      req 62 .nonces]
    RevokeAndAckTlvs RevokeAndAckTlvs.schema.decodeLenient,
  mkMessage "channel_reestablish"
    [req 22 .nonces, req 62 .nonces, opt 74 .flag]
    ChannelReestablishTlvs ChannelReestablishTlvs.schema.decodeLenient,
  mkMessage "shutdown"
    [req 8 (.fixed 134), req 48 (.fixed 134)]
    ShutdownTlvs ShutdownTlvs.schema.decodeLenient,
  mkMessage "closing_complete"
    [opt 5 (.fixed 200), opt 6 (.fixed 200), opt 7 (.fixed 200),
      opt 45 (.thenShrincs 200), opt 46 (.thenShrincs 200), opt 47 (.thenShrincs 200)]
    ClosingCompleteTlvs ClosingCompleteTlvs.schema.decodeLenient,
  mkMessage "closing_sig"
    [opt 5 (.fixed 66), opt 6 (.fixed 66), opt 7 (.fixed 66), req 22 (.fixed 134),
      opt 45 (.thenShrincs 66), opt 46 (.thenShrincs 66), opt 47 (.thenShrincs 66),
      req 62 (.fixed 134)]
    ClosingSigTlvs ClosingSigTlvs.schema.decodeLenient]

/-- A shape as the package's type. -/
def toShape (ks : List EntryKind) : Shape :=
  if h : ks.length < 2 ^ 16 then ⟨ks, h⟩ else ⟨[], by decide⟩

/-- The records of `commitment_signed` for a shape. -/
def commitmentSpecs (ks : List EntryKind) : List Spec :=
  [req 2 (.fixed 200), req 50 .shrincs, req 52 (.fixed 48), req 54 (.sigs ks),
    req 56 .shrincsList, req 58 (.fixed 200), req 64 (.sigs ks), opt 70 .preSigs,
    opt 72 .preSigs]

/-- `commitment_signed`'s TLV set for a shape. -/
def commitmentMessage (ks : List EntryKind) : Message :=
  let shape := toShape ks
  mkMessage "commitment_signed" (commitmentSpecs ks) (CommitmentSignedTlvs shape)
    (CommitmentSignedTlvs.schema shape).decodeLenient

/-- A shape's name in the vectors: `p` for a plain entry, `r` for a
pre-signature. -/
def shapeString (ks : List EntryKind) : String :=
  String.ofList (ks.map fun | .plain => 'p' | .pre => 'r')

/-- A shape of up to four entries. -/
def genShape : Gen (List EntryKind) := do
  let n ← below 5
  let mut out := []
  for _ in [0:n] do
    out := out ++ [if (← below 2) = 0 then EntryKind.plain else EntryKind.pre]
  pure out

/-! ## Emitting -/

/-- One vector: an input and both decoders' verdicts. -/
def vector (m : Message) (shape : Option (List EntryKind)) (name : String)
    (input : List UInt8) : Json :=
  let lenient := m.lenient input
  Json.mkObj ([("message", Json.str m.name), ("name", Json.str name)] ++
    (match shape with
      | some ks => [("shape", Json.str (shapeString ks))]
      | none => []) ++
    [("input", jhex input), ("strict", Json.bool (m.strict input)),
      ("lenient", Json.bool lenient.isSome)] ++
    (match lenient with
      | some bs => if bs == input then [] else [("lenientEncoding", jhex bs)]
      | none => []))

/-- The vectors of one message: `count` valid streams and their mutations. -/
def messageVectors (m : Message) (shape : Option (List EntryKind)) (count : Nat) :
    Gen (List Json) := do
  let mut out := []
  for k in [0:count] do
    let rs ← sample m.specs
    out := out ++ [vector m shape s!"sample {k}" (encodeRecs rs)]
    if !rs.isEmpty then
      for (name, input) in ← mutations m.specs rs do
        out := out ++ [vector m shape s!"sample {k}, {name}" input]
  pure out

/-- The header of a whole `commitment_signed`. -/
def header (ty : Nat) (numHtlcs : Nat) : Gen (List UInt8) := do
  pure (u16 ty ++ (← bytes 32) ++ (← bytes 64) ++ u16 numHtlcs)

/-- Vectors of whole `commitment_signed` messages: the header and a TLV
stream, valid and with the fixed fields broken. Only the strict decoder
applies to the whole message. -/
def wholeVectors (count : Nat) : Gen (List Json) := do
  let mut out := []
  for k in [0:count] do
    let ks ← genShape
    let shape := toShape ks
    let rs ← sample (commitmentSpecs ks)
    let tlvs := encodeRecs rs
    let cases := [
      ("valid", (← header 132 0) ++ tlvs),
      ("type 133", (← header 133 0) ++ tlvs),
      ("num_htlcs 1", (← header 132 1) ++ tlvs),
      ("header truncated", ((← header 132 0) ++ tlvs).take 99),
      ("no records", (← header 132 0))]
    for (name, input) in cases do
      out := out ++ [Json.mkObj [("name", Json.str s!"sample {k}, {name}"),
        ("shape", Json.str (shapeString ks)), ("input", jhex input),
        ("strict", Json.bool (WholeCodec.decode (α := CommitmentSigned shape) input).isSome)]]
  pure out

/-- Every wire vector, from a seed. -/
def all (seed : UInt64) : Json := runGen seed do
  let mut tlvs := []
  for m in messages do
    tlvs := tlvs ++ (← messageVectors m none 4)
  for _ in [0:6] do
    let ks ← genShape
    tlvs := tlvs ++ (← messageVectors (commitmentMessage ks) (some ks) 1)
  let whole ← wholeVectors 4
  pure (Json.mkObj [
    ("comment", Json.str "Generated by docs/formal/chain/Vectors from the Lean decoders; do not edit."),
    ("tlvs", Json.arr tlvs.toArray), ("commitmentSigned", Json.arr whole.toArray)])

end Vectors.Wire
