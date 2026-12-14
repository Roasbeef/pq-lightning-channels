import BtcLean.Crypto.Shrincs.Layout.Correct
/-!
  # Replaying btcd's SHRINCS vectors through the Lean signer

  `vectors/shrincs.csv` holds keys and signatures made by the btcd
  `shrincs` module that this repository's `go.mod` pins, written by
  `gen/shrincs` (`make chain-vectors`). Each row names a seed, a layout in
  btcd's encoding, a mode, a message, a context, a state counter (or `-` for
  the stateless path), and the public key and signature btcd made.

  `checkRow` runs one row through btclean's model of btcd's layouts
  (`BtcLean/Crypto/Shrincs/Layout`): it parses the layout, generates the key
  from the seed, and requires that

  1. the Lean public key is btcd's, byte for byte;
  2. the Lean signature is btcd's, byte for byte;
  3. the reference's `shrincsVerify` accepts btcd's signature; and
  4. `shrincsVerify` refuses it with one byte changed, for a stateful
     signature (a changed stateless signature costs a second SLH-DSA
     verification and adds little).

  The rows cover both prescribed layouts, three joined layouts, the
  closing-leaf layout through `pqsig`'s own signing functions, and keys with
  either path disabled. The checks run in `lake exe pqchain-shrincs`, since
  a SHRINCS key generation is far too slow for the kernel.
-/

namespace PqChain.Shrincs

open BtcLean.Shrincs

/-- The value of a lowercase or uppercase hexadecimal digit. -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The bytes of a list of hexadecimal digits, or `none` if one is not a digit
or there is an odd number. -/
def ofHexChars? : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | a :: b :: rest => do
    let hi ← hexDigit? a
    let lo ← hexDigit? b
    return UInt8.ofNat (hi * 16 + lo) :: (← ofHexChars? rest)

/-- The bytes of a hexadecimal string. -/
def ofHex? (s : String) : Option (List UInt8) := ofHexChars? s.toList

/-- The mode a row names. -/
def modeOf? : String → Option Mode
  | "both" => some .both
  | "stateful-only" => some .statefulOnly
  | "stateless-only" => some .statelessOnly
  | _ => none

/-- One row of `vectors/shrincs.csv`. -/
structure Row where
  /-- What the row covers. -/
  name : String
  /-- Which paths the key signs on. -/
  mode : Mode
  /-- The 48-byte seed. -/
  seed : List UInt8
  /-- The layout, parsed from btcd's encoding. -/
  layout : Layout
  /-- btcd's public key. -/
  pubkey : List UInt8
  /-- The message signed. -/
  msg : List UInt8
  /-- The context. -/
  ctx : List UInt8
  /-- The state counter, or `none` for the stateless path. -/
  counter : Option Nat
  /-- btcd's signature. -/
  sig : List UInt8

/-- Parse one row, or say what is wrong with it. -/
def Row.parse (fields : List String) : Except String Row := do
  let [name, mode, seed, tree, pub, msg, ctx, counter, sig] := fields
    | throw s!"a row has {fields.length} fields, not 9"
  let hex (what v : String) : Except String (List UInt8) :=
    match ofHex? v with
    | some b => .ok b
    | none => .error s!"{name}: {what} is not hexadecimal"
  let some mode := modeOf? mode | throw s!"{name}: unknown mode {mode}"
  let some layout := Layout.parse (← hex "tree" tree) | throw s!"{name}: invalid layout"
  let counter ← if counter = "-" then pure none else
    match counter.toNat? with
    | some c => pure (some c)
    | none => throw s!"{name}: bad counter {counter}"
  return {
    name := name, mode := mode, seed := ← hex "seed" seed, layout := layout,
    pubkey := ← hex "pubkey" pub, msg := ← hex "msg" msg, ctx := ← hex "ctx" ctx,
    counter := counter, sig := ← hex "sig" sig }

/-- Parse the file: every line that is not empty and does not start with
`#`. -/
def parseFile (text : String) : Except String (List Row) :=
  ((text.splitOn "\n").filter fun l => l ≠ "" ∧ !l.startsWith "#").mapM fun l =>
    Row.parse (l.splitOn ",")

/-- The signature with its last byte changed. -/
def mutate (sig : List UInt8) : List UInt8 :=
  match sig.reverse with
  | [] => []
  | b :: rest => (rest.reverse) ++ [b ^^^ 1]

/-- Check a row against a key generated for it, and return what failed. -/
def checkRow (k : LayoutKey) (r : Row) : List String :=
  let fail (b : Bool) (what : String) : List String := if b then [] else [s!"{r.name}: {what}"]
  let signed := k.sign r.msg r.ctx r.counter
  fail (k.pubkey == r.pubkey) "the Lean public key differs from btcd's" ++
  fail (match signed with
    | .ok s => s == r.sig
    | .error _ => false) "the Lean signature differs from btcd's" ++
  fail (shrincsVerify r.msg r.sig r.ctx r.pubkey) "shrincsVerify refuses btcd's signature" ++
  fail (r.counter.isNone || !shrincsVerify r.msg (mutate r.sig) r.ctx r.pubkey)
    "shrincsVerify accepts a changed signature"

end PqChain.Shrincs
