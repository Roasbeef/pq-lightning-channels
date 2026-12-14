import PqChain.Shrincs.Closing
import PqChain.Script.Sizes
import PqChain.Wire.Sizes
/-!
  # SHRINCS sizes from the signer

  `PqChain.Script.Sizes` and `PqChain.Wire.Sizes` take the sizes of SHRINCS
  signatures as inputs: `shrincsStateful d`, `531 + ceil(d / 8) + 16 d`, for
  a stateful signature at depth `d`, and `shrincsStateless`, 5,777, for a
  stateless one. The spec states them and the Go package `pqsig` tests them
  against signatures it makes. This module proves them of the signatures
  btclean's model of btcd's signer makes (`LayoutKey.sign`), so the size
  figures rest on the transcription and not on a number copied from the
  spec.

  Checked claims:
  - `shrincsStateful_eq`: for depths up to 64, `shrincsStateful d` is the
    length btclean gives a stateful signature at depth `d`,
    `531 + leafIndexSize d + 16 d`.
  - `balanced_sig_length`: every stateful signature of a key whose layout is
    a balanced tree of depth `d` is `shrincsStateful d` bytes, so 854 at the
    funding key's depth 20 (`funding_sig_length`), 644 at the HTLC keys'
    depth 7 (`htlc_sig_length`) and 548 at depth 1 (`fixed_sig_length`).
  - `stateless_sig_length`: every stateless signature, of any layout, is
    `shrincsStateless` bytes.
  - `closing_commitment_sig_length`: with closing leaves, a commitment
    signature is at depth `d + 1`, so `shrincsStateful (d + 1)` bytes: 870
    at depth 20.
  - `htlc_capacity_signed`: a `commitment_signed` whose commitment signature
    and HTLC signatures are stateful signatures of the funding and HTLC keys
    fits in 65,535 bytes exactly when it carries at most 70 HTLCs, the
    figure of `htlc_capacity`, now with the sizes proved rather than
    assumed.
  - `htlc_capacity_closing`: with closing leaves the commitment signature is
    16 bytes longer, and the bound is still 70.
-/

namespace PqChain.Shrincs

open BtcLean.Shrincs PqChain.Script PqChain.Wire.CommitmentSigned

/-- `shrincsStateful d` is btclean's stateful length for depths up to 64. -/
theorem shrincsStateful_eq {d : Nat} (hd : d ≤ 64) :
    shrincsStateful d = 531 + leafIndexSize d + 16 * d := by
  simp only [shrincsStateful, leafIndexSize, ceilDiv, fxmssIndexBits]
  omega

/-- A balanced tree of depth `d ≥ 1` has leaf `n` at depth `d` and index `n`,
for every `n < 2 ^ d`. -/
theorem balanced_leaf {d n : Nat} (hd : 1 ≤ d) (hn : n < 2 ^ d) :
    (Layout.balanced d).leaf n = some (n, d) := by
  have h : ¬(d = 0 ∨ 2 ^ d - 1 < n) := by omega
  simp [Layout.leaf, Layout.depth, Layout.last, Layout.leafAt, h]

/-- **Stateful size, balanced.** Every stateful signature of a key whose
layout is a balanced tree of depth `d`, with `1 ≤ d ≤ 64`, is
`shrincsStateful d` bytes. -/
theorem balanced_sig_length {seed msg ctx sig : List UInt8} {mode : Mode} {k : LayoutKey}
    {d n : Nat} (hd1 : 1 ≤ d) (hd : d ≤ 64)
    (hk : LayoutKey.generate seed (.balanced d) mode = some k) (hn : n < 2 ^ d)
    (h : k.sign msg ctx (some n) = .ok sig) : sig.length = shrincsStateful d := by
  rw [sign_length_stateful hk (balanced_leaf hd1 hn) h, shrincsStateful_eq hd]

/-- The commitment signature, at the funding key's depth 20, is 854 bytes. -/
theorem funding_sig_length {seed msg ctx sig : List UInt8} {mode : Mode} {k : LayoutKey}
    {n : Nat} (hk : LayoutKey.generate seed (.balanced 20) mode = some k) (hn : n < 2 ^ 20)
    (h : k.sign msg ctx (some n) = .ok sig) : sig.length = 854 :=
  (balanced_sig_length (by norm_num) (by norm_num) hk hn h).trans (by decide)

/-- An HTLC signature, at the HTLC keys' depth 7, is 644 bytes. -/
theorem htlc_sig_length {seed msg ctx sig : List UInt8} {mode : Mode} {k : LayoutKey}
    {n : Nat} (hk : LayoutKey.generate seed (.balanced 7) mode = some k) (hn : n < 2 ^ 7)
    (h : k.sign msg ctx (some n) = .ok sig) : sig.length = 644 :=
  (balanced_sig_length (by norm_num) (by norm_num) hk hn h).trans (by decide)

/-- A signature of a key of depth 1 is 548 bytes. -/
theorem fixed_sig_length {seed msg ctx sig : List UInt8} {mode : Mode} {k : LayoutKey}
    {n : Nat} (hk : LayoutKey.generate seed (.balanced 1) mode = some k) (hn : n < 2 ^ 1)
    (h : k.sign msg ctx (some n) = .ok sig) : sig.length = 548 :=
  (balanced_sig_length (by norm_num) (by norm_num) hk hn h).trans (by decide)

/-- **Stateless size.** Every stateless signature, of any layout and mode,
is `shrincsStateless` bytes. -/
theorem stateless_sig_length {msg ctx sig : List UInt8} {k : LayoutKey}
    (h : k.sign msg ctx none = .ok sig) : sig.length = shrincsStateless := by
  unfold LayoutKey.sign at h
  split at h
  · cases h
  simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h; exact signStateless_length k msg ctx
  · cases h

/-- **Stateful size, closing leaves.** A commitment signature of a key with
closing leaves is at depth `d + 1`, so `shrincsStateful (d + 1)` bytes. -/
theorem closing_commitment_sig_length {seed msg ctx sig : List UInt8} {k : LayoutKey}
    {d c n : Nat} (hd : d ≤ 30) (hk : closingKey seed d c = some k) (hn : n < 2 ^ d)
    (h : k.sign msg ctx (some n) = .ok sig) : sig.length = shrincsStateful (d + 1) := by
  have hleaf : (closingLayout d c).leaf n = some (n, d + 1) := by
    rw [Layout.leaf]; split
    · rename_i h'; simp [closingLayout, Layout.depth, Layout.last] at h'; omega
    · rw [commitment_leafAt d c n hn]
  rw [sign_length_stateful hk hleaf h, shrincsStateful_eq (by omega)]

/-- **HTLC capacity, from signed sizes.** When the commitment signature is a
stateful signature of a funding key of depth 20 and every HTLC signature a
stateful signature of an HTLC key of depth 7, `commitment_signed` fits in
65,535 bytes exactly when it carries at most 70 HTLCs. -/
theorem htlc_capacity_signed {seed seed' msg msg' ctx ctx' sc sh : List UInt8} {mode mode' : Mode}
    {kf kh : LayoutKey} {m j n : Nat}
    (hkf : LayoutKey.generate seed (.balanced 20) mode = some kf) (hm : m < 2 ^ 20)
    (hsc : kf.sign msg ctx (some m) = .ok sc)
    (hkh : LayoutKey.generate seed' (.balanced 7) mode' = some kh) (hj : j < 2 ^ 7)
    (hsh : kh.sign msg' ctx' (some j) = .ok sh) :
    csLen sc.length sh.length n 0 0 ≤ 65535 ↔ n ≤ 70 := by
  rw [funding_sig_length hkf hm hsc, htlc_sig_length hkh hj hsh]
  exact htlc_capacity n

/-- With closing leaves, a commitment signature of 870 bytes and HTLC
signatures of 644, from 2 to 101 HTLCs, `commitment_signed` is
`1,440 + 910 n` bytes. -/
theorem csLen_htlcs_closing (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 101) :
    csLen 870 644 n 0 0 = 1440 + 910 * n := by
  rw [csLen_htlcs_general 870 644 n h1 (by omega) (by omega) (by omega)]
  have : tlvLen 50 870 = 874 := by decide
  omega

/-- **HTLC capacity, with closing leaves.** When the commitment signature is
a commitment signature of a key with closing leaves and 20 levels of
commitment leaves, and every HTLC signature a stateful signature of an HTLC
key of depth 7, `commitment_signed` still fits exactly when it carries at
most 70 HTLCs. -/
theorem htlc_capacity_closing {seed seed' msg msg' ctx ctx' sc sh : List UInt8} {mode' : Mode}
    {kf kh : LayoutKey} {c m j n : Nat}
    (hkf : closingKey seed 20 c = some kf) (hm : m < 2 ^ 20)
    (hsc : kf.sign msg ctx (some m) = .ok sc)
    (hkh : LayoutKey.generate seed' (.balanced 7) mode' = some kh) (hj : j < 2 ^ 7)
    (hsh : kh.sign msg' ctx' (some j) = .ok sh) :
    csLen sc.length sh.length n 0 0 ≤ 65535 ↔ n ≤ 70 := by
  rw [closing_commitment_sig_length (by norm_num) hkf hm hsc, htlc_sig_length hkh hj hsh,
    show shrincsStateful (20 + 1) = 870 by decide]
  constructor
  · intro h
    by_contra hn
    by_cases hn' : n ≤ 101
    · rw [csLen_htlcs_closing n (by omega) hn'] at h; omega
    · have := le_csLen 870 644 n 0 0; omega
  · intro h
    by_cases h2 : 2 ≤ n
    · rw [csLen_htlcs_closing n h2 (by omega)]; omega
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · decide
      · decide

end PqChain.Shrincs
