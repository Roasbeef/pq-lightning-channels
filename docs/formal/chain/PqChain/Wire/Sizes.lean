import Mathlib.Tactic.Ring
import PqChain.Wire.CommitmentSigned
/-!
  # The spec's size figures for `commitment_signed`

  Appendix A of the spec (`docs/spec/appendix-sizes.md`, sections 4 and 5)
  gives the sizes of `commitment_signed`: each HTLC adds 910 bytes, the rest
  of the message is 1,424 bytes with a stateful commitment signature, so 70
  HTLCs fit in 65,535 bytes, and 10 with stateless HTLC signatures; a PTLC the
  sender offered adds 912, and 266 more for its claim pre-signatures, so 54
  fit. This module states each figure about `csLen`, which
  `CommitmentSigned.encode_length_eq_csLen` ties to the encoder.

  The SHRINCS sizes are the spec's (README, "Encodings"): a stateful signature
  of a balanced tree of depth d is 531 + ceil(d/8) + 16 d bytes, so 854 for
  the commitment signature at depth 20 and 644 for an HTLC signature at depth
  7, and a stateless one is 5,777. The formula is the one the Go package
  `pqsig` tests against signatures it makes, and `PqChain.Shrincs.Sizes`
  proves it of the signatures btclean's model of btcd's signer makes and
  restates `htlc_capacity` for them (`htlc_capacity_signed`). The
  general statements, `csLen_htlcs_general` and `csLen_sender_general`, hold
  for any two sizes.

  What Lean computes that a count per HTLC does not show:

  * The 910 and the 1,424 hold from the second HTLC on. A TLV length below
    253 takes one byte and from 253 to 65,535 three, so with no HTLC the
    message is 1,418 bytes and with one it is 2,330: the first HTLC adds 912
    and the second 914 (`csLen_zero`, `csLen_one`, `csLen_two`).
  * With PTLCs the sender offered, the message is 1,432 + 1,178 b bytes from
    b = 2 on, not 1,424 + 1,178 b: the two claim lists, types 70 and 72, add
    a type byte and a three-byte length each (`csLen_sender_ptlcs`).

  Checked claims:

  * `csLen_htlcs`: for 2 to 101 HTLCs with 644-byte HTLC signatures and an
    854-byte commitment signature, the message is 1,424 + 910 n bytes.
  * `htlc_capacity`: such a message fits in 65,535 bytes exactly when n is at
    most 70.
  * `stateless_capacity`: with 5,777-byte HTLC signatures it fits exactly
    when n is at most 10, and from 2 on each HTLC adds 6,043 bytes.
  * `sender_ptlc_step`, `claim_step`, `sender_ptlc_capacity`: a PTLC the
    sender offered adds 912 bytes to the HTLC lists and 266 to the claim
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

/-- With no HTLC the message is 1,418 bytes. -/
theorem csLen_zero : csLen 854 644 0 0 0 = 1418 := by decide

/-- With one HTLC the message is 2,330 bytes. -/
theorem csLen_one : csLen 854 644 1 0 0 = 2330 := by decide

/-- With two HTLCs the message is 3,244 bytes. -/
theorem csLen_two : csLen 854 644 2 0 0 = 3244 := by decide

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

/-- For 2 to 101 HTLCs with 644-byte HTLC signatures and an 854-byte
commitment signature, the message is 1,424 bytes and 910 per HTLC. -/
theorem csLen_htlcs (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 101) :
    csLen 854 644 n 0 0 = 1424 + 910 * n := by
  rw [csLen_htlcs_general 854 644 n h1 (by omega) (by omega) (by omega)]
  have : tlvLen 50 854 = 858 := by decide
  omega

/-- From the second HTLC on, each HTLC adds 910 bytes. -/
theorem htlc_step (sc n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 100) :
    csLen sc 644 (n + 1) 0 0 = csLen sc 644 n 0 0 + 910 := by
  rw [csLen_htlcs_general sc 644 (n + 1) (by omega) (by omega) (by omega) (by omega),
    csLen_htlcs_general sc 644 n h1 (by omega) (by omega) (by omega)]
  ring

/-- A message of `n` HTLCs with 644-byte HTLC signatures and an 854-byte
commitment signature fits in 65,535 bytes exactly when `n` is at most 70. -/
theorem htlc_capacity (n : Nat) : csLen 854 644 n 0 0 ≤ 65535 ↔ n ≤ 70 := by
  constructor
  · intro h
    by_contra hn
    by_cases hn' : n ≤ 101
    · rw [csLen_htlcs n (by omega) hn'] at h; omega
    · have := le_csLen 854 644 n 0 0; omega
  · intro h
    by_cases h2 : 2 ≤ n
    · rw [csLen_htlcs n h2 (by omega)]; omega
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · decide
      · decide

/-- With stateless 5,777-byte HTLC signatures, from 2 to 11 HTLCs, each HTLC
adds 6,043 bytes to 1,424. -/
theorem csLen_stateless (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 11) :
    csLen 854 5777 n 0 0 = 1424 + 6043 * n := by
  rw [csLen_htlcs_general 854 5777 n h1 (by omega) (by omega) (by omega)]
  have : tlvLen 50 854 = 858 := by decide
  omega

/-- With stateless HTLC signatures the message fits in 65,535 bytes exactly
when there are at most 10 HTLCs. -/
theorem stateless_capacity (n : Nat) : csLen 854 5777 n 0 0 ≤ 65535 ↔ n ≤ 10 := by
  constructor
  · intro h
    by_contra hn
    by_cases hn' : n ≤ 11
    · rw [csLen_stateless n (by omega) hn'] at h; omega
    · have := le_csLen 854 5777 n 0 0; omega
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
pre-signatures, the message is 1,432 bytes and 1,178 per PTLC. -/
theorem csLen_sender_ptlcs (b : Nat) (h1 : 2 ≤ b) (h2 : b ≤ 101) :
    csLen 854 644 0 b b = 1432 + 1178 * b := by
  rw [csLen_sender_general 854 644 b b h1 (by omega) (by omega) (by omega) h1 (by omega)]
  have : tlvLen 50 854 = 858 := by decide
  omega

/-- From the second on, a PTLC the sender offered adds 912 bytes to the HTLC
lists. -/
theorem sender_ptlc_step (sc b c : Nat) (h1 : 2 ≤ b) (h2 : b ≤ 100) (h5 : 2 ≤ c)
    (h6 : c ≤ 400) :
    csLen sc 644 0 (b + 1) c = csLen sc 644 0 b c + 912 := by
  rw [csLen_sender_general sc 644 (b + 1) c (by omega) (by omega) (by omega) (by omega) h5 (by omega),
    csLen_sender_general sc 644 b c h1 (by omega) (by omega) (by omega) h5 (by omega)]
  ring

/-- From the second on, a claim pre-signature in each claim list adds 266
bytes. -/
theorem claim_step (sc b c : Nat) (h1 : 2 ≤ b) (h2 : b ≤ 101) (h5 : 2 ≤ c)
    (h6 : c ≤ 400) :
    csLen sc 644 0 b (c + 1) = csLen sc 644 0 b c + 266 := by
  rw [csLen_sender_general sc 644 b (c + 1) h1 (by omega) (by omega) (by omega) (by omega) (by omega),
    csLen_sender_general sc 644 b c h1 (by omega) (by omega) (by omega) h5 (by omega)]
  ring

/-- A message of `b` PTLCs the sender offered, with their claim
pre-signatures, fits in 65,535 bytes exactly when `b` is at most 54. -/
theorem sender_ptlc_capacity (b : Nat) : csLen 854 644 0 b b ≤ 65535 ↔ b ≤ 54 := by
  constructor
  · intro h
    by_contra hb
    by_cases hb' : b ≤ 101
    · rw [csLen_sender_ptlcs b (by omega) hb'] at h; omega
    · have := le_csLen 854 644 0 b b; omega
  · intro h
    by_cases h2 : 2 ≤ b
    · rw [csLen_sender_ptlcs b h2 (by omega)]; omega
    · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · decide
      · decide

end PqChain.Wire.CommitmentSigned
