import Lean.Data.Json
/-!
  # Shared pieces of the vector emitter

  A seeded generator of bytes, hex encoding and JSON helpers. The generator
  is splitmix64: it is fast under the interpreter, and its output is written
  into the vectors, so a Go test never has to reproduce it.
-/

namespace Vectors

open Lean

/-- The state of the generator. -/
abbrev Gen := StateM UInt64

/-- The next 64 bits of splitmix64. -/
def next : Gen UInt64 := do
  let s := (← get) + 0x9e3779b97f4a7c15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  pure (z ^^^ (z >>> 31))

/-- A number below `n`, or 0 when `n` is 0. -/
def below (n : Nat) : Gen Nat := do
  if n = 0 then pure 0 else pure ((← next).toNat % n)

/-- One of the elements of a non-empty list. -/
def pick {α : Type} [Inhabited α] (xs : List α) : Gen α := do
  pure (xs.getD (← below xs.length) default)

/-- `n` bytes. -/
def bytes (n : Nat) : Gen (List UInt8) := do
  let mut out : Array UInt8 := Array.mkEmpty n
  let mut w : UInt64 := 0
  for i in [0:n] do
    if i % 8 = 0 then w ← next
    out := out.push (w >>> (8 * (i % 8).toUInt64)).toUInt8
  pure out.toList

/-- Run a generator from a seed. -/
def runGen {α : Type} (seed : UInt64) (g : Gen α) : α := (g.run seed).1

/-- The hex digit of a nibble. -/
def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

/-- Lowercase hex of bytes. -/
def hex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun (b : UInt8) => [hexDigit (b >>> 4), hexDigit (b &&& 0x0f)])

/-- Hex as JSON. -/
def jhex (bs : List UInt8) : Json := Json.str (hex bs)

/-- An optional byte string as JSON: hex or null. -/
def jopt (o : Option (List UInt8)) : Json :=
  match o with
  | some bs => jhex bs
  | none => Json.null

/-- A natural number as JSON. -/
def jnat (n : Nat) : Json := Json.num (JsonNumber.fromNat n)

/-- `n` as a big-endian `u16`. -/
def u16 (n : Nat) : List UInt8 := [(n / 256 % 256).toUInt8, (n % 256).toUInt8]

end Vectors
