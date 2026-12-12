import Mathlib.Tactic.Ring
import PqChain.Wire.CommitmentSigned
/-!
  # The spec's size figures for `commitment_signed`

  Sections 11 and 19.7 of `docs/spec/channel.md` give sizes for
  `commitment_signed` that were computed by hand: each HTLC adds 911 bytes,
  the rest of the message is 1,423 bytes with a stateful commitment
  signature, so 70 HTLCs fit in 65,535 bytes, and 10 with stateless HTLC
  signatures; a PTLC the sender offered adds 913, and 266 more for its claim
  pre-signatures, so 54 fit. This module states each figure about `csLen`,
  which `CommitmentSigned.encode_length_eq_csLen` ties to the encoder.

  The SHRINCS sizes are the spec's: 645 bytes for an HTLC signature (depth
  7), 5,777 stateless. For the commitment signature section 11 says "about
  855", section 9.4 uses 853 and section 4.4 reports 854 measured at depth
  20. The figures below use 853, the one with which the 1,423 comes out; the
  same statements with 855 are given beside them.

  What Lean computes and the spec does not say:

  * The 911 and the 1,423 hold from the second HTLC on. A TLV length below
    253 takes one byte and from 253 to 65,535 three, so with no HTLC the
    message is 1,417 bytes and with one it is 2,330: the first HTLC adds 913
    and the second 915 (`csLen_zero`, `csLen_one`).
  * With PTLCs the sender offered, the message is 1,431 + 1,179 b bytes from
    b = 2 on, not 1,423 + 1,179 b: the two claim lists, types 70 and 72, add
    a type byte and a three-byte length each, which the 1,423 does not
    include (`csLen_sender_ptlcs`). The count of 54 is unchanged.
  * With 855 for the commitment signature the fixed part is 1,425, and the
    count of 70 is unchanged.

  Checked claims:

  * `csLen_htlcs`: for 2 to 101 HTLCs with 645-byte HTLC signatures and an
    853-byte commitment signature, the message is 1,423 + 911 n bytes.
  * `htlc_capacity`: such a message fits in 65,535 bytes exactly when n is at
    most 70.
  * `stateless_capacity`: with 5,777-byte HTLC signatures it fits exactly
    when n is at most 10, and from 2 on each HTLC adds 6,043 bytes.
  * `sender_ptlc_step`, `claim_step`, `sender_ptlc_capacity`: a PTLC the
    sender offered adds 913 bytes to the HTLC lists and 266 to the claim
    lists, and 54 fit.
-/

namespace PqChain.Wire.CommitmentSigned

open BtcLean BtcLean.Serialize

/-- A value below 253 takes one byte. -/
theorem len_one {n : Nat} (h : n < 253) : BigSize.len n = 1 := by
  simp [BigSize.len]; omega

/-- A value from 253 to 65,535 takes three bytes. -/
theorem len_three {n : Nat} (h1 : 253 ≤ n) (h2 : n < 2 ^ 16) : BigSize.len n = 3 := by
  unfold BigSize.len
  split_ifs <;> omega

/-- A record is at least as long as its value. -/
theorem le_tlvLen (t n : Nat) : n ≤ tlvLen t n := by
  unfold tlvLen; omega

/-- A message is at least as long as its SHRINCS HTLC signature list. -/
theorem le_csLen (sc sh a b c : Nat) : (2 + sh) * (a + b) ≤ csLen sc sh a b c := by
  have := le_tlvLen 56 ((2 + sh) * (a + b))
  unfold csLen; omega

/-! ## HTLCs -/

/-- With no HTLC the message is 1,417 bytes. -/
theorem csLen_zero : csLen 853 645 0 0 0 = 1417 := by decide

/-- With one HTLC the message is 2,330 bytes. -/
theorem csLen_one : csLen 853 645 1 0 0 = 2330 := by decide

/-- With two HTLCs the message is 3,245 bytes. -/
theorem csLen_two : csLen 853 645 2 0 0 = 3245 := by decide

/-- For `n` HTLCs, from 2 while every list stays below 65,536 bytes, the
message is 566 bytes, the commitment signature's record, and `266 + sh`
bytes per HTLC. -/
theorem csLen_htlcs_general (sc sh n : Nat) (h1 : 2 ≤ n) (h2 : 132 * n < 2 ^ 16)
    (h3 : 253 ≤ (2 + sh) * n) (h4 : (2 + sh) * n < 2 ^ 16) :
    csLen sc sh n 0 0 = 566 + tlvLen 50 sc + (266 + sh) * n := by
  unfold csLen tlvLen optLen
  simp only [Nat.mul_zero, Nat.add_zero, ite_true]
  rw [len_one (n := 2) (by decide), len_one (n := 200) (by decide), len_one (n := 50) (by decide),
    len_one (n := 52) (by decide), len_one (n := 48) (by decide), len_one (n := 54) (by decide),
    len_three (n := 132 * n) (by omega) h2, len_one (n := 56) (by decide),
    len_three (n := (2 + sh) * n) h3 h4, len_one (n := 58) (by decide),
    len_one (n := 64) (by decide)]
  ring

/-- For 2 to 101 HTLCs with 645-byte HTLC signatures and an 853-byte
commitment signature, the message is 1,423 bytes and 911 per HTLC. -/
theorem csLen_htlcs (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 101) :
    csLen 853 645 n 0 0 = 1423 + 911 * n := by
  rw [csLen_htlcs_general 853 645 n h1 (by omega) (by omega) (by omega)]
  have : tlvLen 50 853 = 857 := by decide
  omega

/-- The same with an 855-byte commitment signature: 1,425 bytes and 911 per
HTLC. -/
theorem csLen_htlcs_855 (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 101) :
    csLen 855 645 n 0 0 = 1425 + 911 * n := by
  rw [csLen_htlcs_general 855 645 n h1 (by omega) (by omega) (by omega)]
  have : tlvLen 50 855 = 859 := by decide
  omega

/-- From the second HTLC on, each HTLC adds 911 bytes. -/
theorem htlc_step (sc n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 100) :
    csLen sc 645 (n + 1) 0 0 = csLen sc 645 n 0 0 + 911 := by
  rw [csLen_htlcs_general sc 645 (n + 1) (by omega) (by omega) (by omega) (by omega),
    csLen_htlcs_general sc 645 n h1 (by omega) (by omega) (by omega)]
  ring

/-- A message of `n` HTLCs with 645-byte HTLC signatures and an 853-byte
commitment signature fits in 65,535 bytes exactly when `n` is at most 70. -/
theorem htlc_capacity (n : Nat) : csLen 853 645 n 0 0 ≤ 65535 ↔ n ≤ 70 := by
  constructor
  · intro h
    by_contra hn
    by_cases hn' : n ≤ 101
    · rw [csLen_htlcs n (by omega) hn'] at h; omega
    · have := le_csLen 853 645 n 0 0; omega
  · intro h
    by_cases h2 : 2 ≤ n
    · rw [csLen_htlcs n h2 (by omega)]; omega
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · decide
      · decide

/-- The same holds with an 855-byte commitment signature. -/
theorem htlc_capacity_855 (n : Nat) : csLen 855 645 n 0 0 ≤ 65535 ↔ n ≤ 70 := by
  constructor
  · intro h
    by_contra hn
    by_cases hn' : n ≤ 101
    · rw [csLen_htlcs_855 n (by omega) hn'] at h; omega
    · have := le_csLen 855 645 n 0 0; omega
  · intro h
    by_cases h2 : 2 ≤ n
    · rw [csLen_htlcs_855 n h2 (by omega)]; omega
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · decide
      · decide

/-- With stateless 5,777-byte HTLC signatures, from 2 to 11 HTLCs, each HTLC
adds 6,043 bytes to 1,423. -/
theorem csLen_stateless (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 11) :
    csLen 853 5777 n 0 0 = 1423 + 6043 * n := by
  rw [csLen_htlcs_general 853 5777 n h1 (by omega) (by omega) (by omega)]
  have : tlvLen 50 853 = 857 := by decide
  omega

/-- With stateless HTLC signatures the message fits in 65,535 bytes exactly
when there are at most 10 HTLCs. -/
theorem stateless_capacity (n : Nat) : csLen 853 5777 n 0 0 ≤ 65535 ↔ n ≤ 10 := by
  constructor
  · intro h
    by_contra hn
    by_cases hn' : n ≤ 11
    · rw [csLen_stateless n (by omega) hn'] at h; omega
    · have := le_csLen 853 5777 n 0 0; omega
  · intro h
    by_cases h2 : 2 ≤ n
    · rw [csLen_stateless n h2 (by omega)]; omega
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · decide
      · decide

/-! ## PTLCs

A PTLC the receiver offered is an entry of the same kind as an HTLC, so the
HTLC statements above cover it: `a` counts both. -/

/-- For `b` PTLCs the sender offered and `c` claim pre-signatures in each
claim list, with every list from 253 to 65,535 bytes, the message is 574
bytes, the commitment signature's record, `268 + sh` per PTLC and 266 per
claim entry. -/
theorem csLen_sender_general (sc sh b c : Nat) (h1 : 2 ≤ b) (h2 : 133 * b < 2 ^ 16)
    (h3 : 253 ≤ (2 + sh) * b) (h4 : (2 + sh) * b < 2 ^ 16) (h5 : 2 ≤ c)
    (h6 : 133 * c < 2 ^ 16) :
    csLen sc sh 0 b c = 574 + tlvLen 50 sc + (268 + sh) * b + 266 * c := by
  unfold csLen optLen
  simp only [Nat.mul_zero, Nat.zero_add, show 133 * c ≠ 0 by omega, ite_false]
  unfold tlvLen
  rw [len_one (n := 2) (by decide), len_one (n := 200) (by decide), len_one (n := 50) (by decide),
    len_one (n := 52) (by decide), len_one (n := 48) (by decide), len_one (n := 54) (by decide),
    len_three (n := 133 * b) (by omega) h2, len_one (n := 56) (by decide),
    len_three (n := (2 + sh) * b) h3 h4, len_one (n := 58) (by decide),
    len_one (n := 64) (by decide), len_one (n := 70) (by decide), len_one (n := 72) (by decide),
    len_three (n := 133 * c) (by omega) h6]
  ring

/-- For 2 to 101 PTLCs the sender offered, each with its two claim
pre-signatures, the message is 1,431 bytes and 1,179 per PTLC. -/
theorem csLen_sender_ptlcs (b : Nat) (h1 : 2 ≤ b) (h2 : b ≤ 101) :
    csLen 853 645 0 b b = 1431 + 1179 * b := by
  rw [csLen_sender_general 853 645 b b h1 (by omega) (by omega) (by omega) h1 (by omega)]
  have : tlvLen 50 853 = 857 := by decide
  omega

/-- From the second on, a PTLC the sender offered adds 913 bytes to the HTLC
lists. -/
theorem sender_ptlc_step (sc b c : Nat) (h1 : 2 ≤ b) (h2 : b ≤ 100) (h5 : 2 ≤ c)
    (h6 : c ≤ 400) :
    csLen sc 645 0 (b + 1) c = csLen sc 645 0 b c + 913 := by
  rw [csLen_sender_general sc 645 (b + 1) c (by omega) (by omega) (by omega) (by omega) h5 (by omega),
    csLen_sender_general sc 645 b c h1 (by omega) (by omega) (by omega) h5 (by omega)]
  ring

/-- From the second on, a claim pre-signature in each claim list adds 266
bytes. -/
theorem claim_step (sc b c : Nat) (h1 : 2 ≤ b) (h2 : b ≤ 101) (h5 : 2 ≤ c)
    (h6 : c ≤ 400) :
    csLen sc 645 0 b (c + 1) = csLen sc 645 0 b c + 266 := by
  rw [csLen_sender_general sc 645 b (c + 1) h1 (by omega) (by omega) (by omega) (by omega) (by omega),
    csLen_sender_general sc 645 b c h1 (by omega) (by omega) (by omega) h5 (by omega)]
  ring

/-- A message of `b` PTLCs the sender offered, with their claim
pre-signatures, fits in 65,535 bytes exactly when `b` is at most 54. -/
theorem sender_ptlc_capacity (b : Nat) : csLen 853 645 0 b b ≤ 65535 ↔ b ≤ 54 := by
  constructor
  · intro h
    by_contra hb
    by_cases hb' : b ≤ 101
    · rw [csLen_sender_ptlcs b (by omega) hb'] at h; omega
    · have := le_csLen 853 645 0 b b; omega
  · intro h
    by_cases h2 : 2 ≤ b
    · rw [csLen_sender_ptlcs b h2 (by omega)]; omega
    · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · decide
      · decide

end PqChain.Wire.CommitmentSigned
