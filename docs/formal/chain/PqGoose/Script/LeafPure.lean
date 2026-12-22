import LeanScript.Tokens
import LeanScript.Pq.SigRun
/-!
  # A leaf's script as `pqscript.Leaf.Script` builds it

  The Go code lists a leaf's requirements in script order and appends each
  one's tokens, the last in its final form. `Req` is that list's Lean form,
  and `leafScript` the script, written with btclean's tokens: `pushToken`,
  `pushNum`, `opToken` and `encodeTokens`, the vocabulary the leaves of
  `LeanScript.Pq` and `PqChain.Script` are built from. It imports no Go
  semantics.

  Checked claims:

  * `scriptNum_eq`: the Go encoding of a script number, the little-endian
    bytes of the value with a zero byte added when the last has its top
    bit set, is btclean's `ScriptNum.encode` of the value.
  * `leafTokens_snoc`: the tokens of the first `k + 1` requirements are
    those of the first `k` and then those of requirement `k`, the step of
    the Go loop.
-/

namespace PqGoose.Script

open BtcLean.Script LeanScript

/-- One requirement of a leaf, the Lean form of a Go `Req`. -/
inductive Req where
  /-- A signature under the key: `<key> OP_CHECKSIGVERIFY`, or
  `OP_CHECKSIG` when last. -/
  | sig (key : List UInt8)
  /-- A 32-byte preimage of the digest, with the size check. -/
  | hash (digest : List UInt8)
  /-- A preimage of the digest, without the size check. -/
  | hashUnsized (digest : List UInt8)
  /-- The relative lock `<n> OP_CHECKSEQUENCEVERIFY`. -/
  | older (n : Nat)
  /-- The absolute lock `<n> OP_CHECKLOCKTIMEVERIFY`. -/
  | after (n : Nat)
  /-- A signature under the key, of which the script holds only the digest:
  `OP_DUP OP_SHA256 <digest> OP_EQUALVERIFY OP_CHECKSIGVERIFY`. The builder
  makes the digest the key's SHA-256. It is never last. -/
  | sigByHash (key digest : List UInt8)

/-- The tokens of one requirement, in its final form when `last`. -/
def reqTokens (last : Bool) : Req → List Token
  | .sig k => [pushToken k, opToken (if last then 0xac else 0xad)]
  | .hash d => [opToken 0x82, pushToken [0x20], opToken 0x88, opToken 0xa8, pushToken d,
      opToken (if last then 0x87 else 0x88)]
  | .hashUnsized d => [opToken 0xa8, pushToken d, opToken 0x88]
  | .older n => [pushNum n, opToken 0xb2]
  | .after n => [pushNum n, opToken 0xb1]
  | .sigByHash _ d => [opToken 0x76, opToken 0xa8, pushToken d, opToken 0x88, opToken 0xad]

/-- The tokens of requirements whose indices start at `start`, in a leaf of
`n` requirements: requirement `i` is last when `i + 1 = n`. -/
def leafTokensFrom (n : Nat) : Nat → List Req → List Token
  | _, [] => []
  | i, r :: rs => reqTokens (i + 1 == n) r ++ leafTokensFrom n (i + 1) rs

/-- The tokens of a leaf's requirements. -/
def leafTokens (rs : List Req) : List Token := leafTokensFrom rs.length 0 rs

/-- A leaf's script. -/
def leafScript (rs : List Req) : List UInt8 := encodeTokens (leafTokens rs)

theorem leafTokensFrom_append (n i : Nat) (xs ys : List Req) :
    leafTokensFrom n i (xs ++ ys) = leafTokensFrom n i xs ++ leafTokensFrom n (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [leafTokensFrom]
  | cons x xs ih =>
    simp only [List.cons_append, leafTokensFrom, ih, List.length_cons, List.append_assoc]
    congr 3
    omega

/-- One step of the Go loop over a leaf's requirements. -/
theorem leafTokens_snoc (rs : List Req) (k : Nat) (hk : k < rs.length) :
    leafTokensFrom rs.length 0 (rs.take (k + 1)) =
      leafTokensFrom rs.length 0 (rs.take k) ++ reqTokens (k + 1 == rs.length) rs[k] := by
  rw [List.take_succ_eq_append_getElem hk, leafTokensFrom_append]
  simp [leafTokensFrom, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]

/-- The bytes of a direct push. -/
theorem encodeToken_push (d : List UInt8) :
    encodeToken (pushToken d) = UInt8.ofNat d.length :: d := rfl

/-- The Go encoding of a script number: the little-endian bytes, with a
zero byte added when the last has its top bit set. -/
def scriptNumGo (n : Nat) : List UInt8 :=
  let m := ScriptNum.magnitudeBytes n
  match m.getLast? with
  | none => []
  | some top => if top.toNat < 128 then m else m ++ [0]

/-- The Go encoding is btclean's for a non-negative number. -/
theorem scriptNum_eq (n : Nat) : scriptNumGo n = ScriptNum.encode (n : Int) := by
  unfold scriptNumGo ScriptNum.encode
  have hn : ¬ (n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg n)
  simp only [Int.natAbs_natCast, hn, ite_false]
  generalize ScriptNum.magnitudeBytes n = m
  rcases List.eq_nil_or_concat m with h | ⟨low, top, rfl⟩
  · subst h; rfl
  · rw [List.concat_eq_append, List.getLast?_append, List.reverse_append]
    simp only [List.getLast?_singleton, Option.some_or, List.reverse_singleton,
      List.singleton_append, List.reverse_reverse]
    split <;> simp

end PqGoose.Script
