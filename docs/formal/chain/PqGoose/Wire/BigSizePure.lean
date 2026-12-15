import PqChain.Wire.BigSize
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
  # BigSize as the Go decoder computes it

  `pqwire.ReadBigSize` reads a BigSize payload with a loop that shifts an
  accumulator left by eight bits and ors in the next byte, then compares the
  value with the least value of its form. `PqChain.Wire.BigSize.decode` reads
  the payload through btclean's little-endian codec on the reversed bytes.
  This module restates the Lean decoder in the Go decoder's terms: the
  payload's value is `beNat` of its bytes, the high byte first. It imports no
  Go semantics, so it builds without Perennial.

  Checked claims:

  * `leNat_decodeBitVecLE`: btclean's little-endian decoder returns the
    little-endian value of the bytes it reads.
  * `beNat_take_succ`: one more byte, read big-endian, is the value so far
    times 256 plus the byte.
  * `decodeFixedWidth_eq`: a BigSize payload of `k` bytes decodes to its
    big-endian value when there are `k` bytes and the value is at least the
    form's least value, and to nothing otherwise.
-/

namespace PqGoose.Wire

open PqChain.Wire BtcLean BtcLean.Serialize

/-- The value of bytes read high byte first. -/
def beNat (bs : List UInt8) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The value of bytes read low byte first. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- Bytes read high byte first from the front are bytes read low byte first
from the back. -/
theorem foldl_eq_leNat_reverse (acc : Nat) (bs : List UInt8) :
    bs.foldl (fun acc b => acc * 256 + b.toNat) acc =
      acc * 256 ^ bs.length + leNat bs.reverse := by
  induction bs generalizing acc with
  | nil => simp [leNat]
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons]
    have hl : ∀ xs ys : List UInt8, leNat (xs ++ ys) = leNat xs + 256 ^ xs.length * leNat ys := by
      intro xs ys
      induction xs with
      | nil => simp [leNat]
      | cons x xs ihx =>
        simp only [List.cons_append, leNat, ihx, List.length_cons, Nat.pow_succ]
        ring
    rw [hl]
    simp only [leNat, List.length_reverse, List.length_cons, Nat.pow_succ, Nat.mul_zero,
      Nat.add_zero]
    ring

/-- The big-endian value of bytes is the little-endian value of their
reversal. -/
theorem beNat_eq_leNat_reverse (bs : List UInt8) : beNat bs = leNat bs.reverse := by
  rw [beNat, foldl_eq_leNat_reverse]; simp

/-- One more byte read big-endian. -/
theorem beNat_append (bs : List UInt8) (b : UInt8) :
    beNat (bs ++ [b]) = beNat bs * 256 + b.toNat := by
  simp [beNat, List.foldl_append]

/-- One more byte of a window read big-endian. -/
theorem beNat_take_succ (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    beNat (bs.take (i + 1)) = beNat (bs.take i) * 256 + bs[i].toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, beNat_append]

/-- Bytes read big-endian are below `256 ^ length`. -/
theorem beNat_lt (bs : List UInt8) : beNat bs < 256 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [beNat]
  | append_singleton bs b ih =>
    rw [beNat_append, List.length_append, List.length_singleton, Nat.pow_succ]
    have := b.toNat_lt
    have : beNat bs + 1 ≤ 256 ^ bs.length := ih
    nlinarith

/-- btclean's little-endian decoder, on at least `n` bytes, returns their
little-endian value and the bytes after them. -/
theorem leNat_decodeBitVecLE :
    ∀ (n : Nat) (bs : List UInt8), n ≤ bs.length →
      decodeBitVecLE n bs = some (BitVec.ofNat (8 * n) (leNat (bs.take n)), bs.drop n) := by
  intro n
  induction n with
  | zero => intro bs _; simp [decodeBitVecLE, leNat]
  | succ n ih =>
    intro bs h
    cases bs with
    | nil => simp at h
    | cons b bs' =>
      have h' : n ≤ bs'.length := by simpa using h
      simp only [decodeBitVecLE, decodeByte, Option.bind_eq_bind, Option.bind_some, ih bs' h',
        Option.pure_def, List.take_succ_cons, List.drop_succ_cons, leNat, Option.some.injEq,
        Prod.mk.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      have hb := b.toNat_lt
      have hlt : leNat (bs'.take n) < 2 ^ (8 * n) := by
        have := beNat_lt (bs'.take n).reverse
        rw [beNat_eq_leNat_reverse, List.reverse_reverse, List.length_reverse,
          List.length_take_of_le h'] at this
        rwa [show (256 : Nat) ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul]] at this
      have h2 : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by rw [Nat.mul_succ, Nat.pow_add]
      simp only [BitVec.toNat_append, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
        Nat.mod_eq_of_lt hlt]
      rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.toNat < 2 ^ 8), Nat.shiftLeft_eq]
      have e : (BitVec.ofNat (8 * (n + 1)) (b.toNat + 256 * leNat (bs'.take n))).toNat =
          b.toNat + 256 * leNat (bs'.take n) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [h2]; omega)]
      rw [e]
      ring

/-- btclean's big-endian decoder, on at least `n` bytes, returns their
big-endian value and the bytes after them. -/
theorem decodeBitVecBE_eq (n : Nat) (bs : List UInt8) (h : n ≤ bs.length) :
    decodeBitVecBE n bs = some (BitVec.ofNat (8 * n) (beNat (bs.take n)), bs.drop n) := by
  have hl : n ≤ (bs.take n).reverse.length := by simp [List.length_take_of_le h]
  rw [decodeBitVecBE, ite_eq_left h, leNat_decodeBitVecLE n _ hl]
  have hd : (bs.take n).reverse.drop n = [] :=
    List.drop_of_length_le (by simp [List.length_take_of_le h])
  have ht : (bs.take n).reverse.take n = (bs.take n).reverse :=
    List.take_of_length_le (by simp [List.length_take_of_le h])
  rw [hd, ht, beNat_eq_leNat_reverse]

/-- A BigSize payload of `k ≤ 8` bytes: its big-endian value when the input
holds `k` bytes and the value is at least `m`, and nothing otherwise. -/
theorem decodeFixedWidth_eq (k m : Nat) (hk : k ≤ 8) (t : List UInt8) :
    BigSize.decodeFixedWidth k m t =
      if k ≤ t.length then
        if m ≤ beNat (t.take k) then some (UInt64.ofNat (beNat (t.take k)), t.drop k)
        else none
      else none := by
  unfold BigSize.decodeFixedWidth
  by_cases hl : k ≤ t.length
  · have hlt : beNat (t.take k) < 2 ^ (8 * k) := by
      have := beNat_lt (t.take k)
      rwa [List.length_take_of_le hl, show (256 : Nat) ^ k = 2 ^ (8 * k) by
        rw [Nat.pow_mul]] at this
    have h64 : beNat (t.take k) < 2 ^ 64 :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [decodeBitVecBE_eq k t hl, ite_eq_left hl]
    simp only [Option.bind_eq_bind, Option.bind_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    by_cases hm : m ≤ beNat (t.take k)
    · rw [ite_eq_left hm]
      simp only [guard, ite_eq_left hm, Option.pure_def, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq, and_true]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt h64, UInt64.toNat_ofNat_of_lt' h64]
    · rw [ite_eq_right hm]
      simp [guard, hm]
  · rw [decodeBitVecBE, ite_eq_right hl, ite_eq_right hl]
    rfl

end PqGoose.Wire
