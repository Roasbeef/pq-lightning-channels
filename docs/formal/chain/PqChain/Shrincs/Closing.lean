import BtcLean.Crypto.Shrincs.Layout.Correct
/-!
  # Closing leaves: the channel facts the proposal relies on

  The proposal of issue 37 (`pqsig/closing.go`, pull request 38) gives a
  channel's SHRINCS key closing leaves beside its commitment leaves, in the
  layout `Join(Balanced(d), Unbalanced(c - 1))` of btcd's typed `Tree` API:

  ```text
               root
             /      \
    commitment     closing
    leaves, a      leaves, an
    balanced       unbalanced
    tree           chain
  ```

  The spec has not adopted it: rule LF3 still takes the closing leaves from
  the top of a balanced tree. This module transcribes what `pqsig` does with
  the layout and proves the facts the proposal rests on, over btclean's
  model of btcd's layouts (`BtcLean/Crypto/Shrincs/Layout`):

  - `closingLayout d c` is `closingTree(d, c)`. The commitment leaves are the
    first `2 ^ d` state counters and closing leaf `i` is counter `2 ^ d + i`.
  - `checkLeaf` is `pqsig`'s `checkLeaf`: a stateful signature names its
    leaf in its first byte (the height, `255 - depth`) and in the
    `ceil(depth / 8)` bytes after `R` (the index), and the check compares
    them with the leaf the verifier expects.
  - `verifyCommitment` is `VerifyWithClosing` and `verifyClosing` is
    `VerifyClosing`, each for a stateful signature (the stateless path names
    no leaf, and both functions accept a stateless signature when they
    allow one). The signature check after `checkLeaf` is the reference's
    `shrincsVerify` under `pqsig`'s context string.

  The verifier of the base layer does not see the layout. These checks are
  what the two nodes of a channel run off chain, on `commitment_signed` and
  on the closing signatures, against a layout they agreed on.

  Checked claims:
  - `commitment_leafAt`, `closing_leafAt_chain`, `closing_leafAt_last`: leaf
    `n` of the commitment leaves is at depth `d + 1` and index `n`, so it
    still signs commitment number `n`; closing leaf `i` is at depth `i + 2`
    and index `2 ^ (i + 1) + 1`, and the last one, `c - 1`, at depth `c` and
    index `2 ^ (c - 1)`.
  - `closingLayout_valid`: for `1 ≤ d ≤ 30` and `1 ≤ c ≤ 64`, the bounds
    `pqsig` enforces, btcd's constructors accept the layout.
  - `checkLeaf_unique`: two leaves whose `checkLeaf` the same signature
    passes, at depths up to 64, are the same leaf.
  - `closing_ne_commitment`: no closing leaf is at a commitment leaf's
    position.
  - `verifyClosing_not_commitment`, `verifyCommitment_not_closing`: a stateful
    signature that `VerifyClosing` accepts for a closing leaf is refused by
    `VerifyWithClosing` for the same layout at every height, and the
    reverse, for any digests. Both functions check `closingTree`'s bounds
    first (`bounds`), so the theorems need no hypothesis on `d` and `c`.
  - `checkLeaf_sign`: a stateful signature by the leaf at `(index, depth)`
    passes `checkLeaf depth index`, from btclean's `sign_header`.
  - `closing_sig_verifies`, `commitment_sig_verifies`: the signatures a key
    with closing leaves makes, at a commitment leaf or a closing leaf, pass
    `verifyCommitment` and `verifyClosing` (an instance of btclean's
    `shrincsVerify_sign`, with `checkLeaf` added).
  - `wrong_layout_accepts`: the reason both functions take the layout. A
    closing signature of a key with `d = 2` and two closing leaves passes
    `checkLeaf` for commitment number 3 of a key believed to be a balanced
    tree of depth 2.
-/

namespace PqChain.Shrincs

open BtcLean.Shrincs

/-- `pqsig.Context`, the context string of every SHRINCS signature `pqsig`
makes. -/
def pqsigContext : List UInt8 :=
  "pq-lightning-channels/commitment_signed/v0".toList.map fun ch => ch.toNat.toUInt8

/-- The context string is 42 bytes, under SHRINCS's limit of 255. -/
theorem pqsigContext_length : pqsigContext.length = 42 := by
  simp [pqsigContext]

/-- `closingTree(d, c)`: commitment leaves in a balanced tree of depth `d`
beside `c` closing leaves in an unbalanced chain. -/
def closingLayout (d c : Nat) : Layout := .join (.balanced d) (.unbalanced (c - 1))

/-- `pqsig`'s `checkLeaf`: the signature is long enough to hold a leaf
index, its first byte is the height of a leaf at `depth`, and its index
bytes, `ceil(depth / 8)` of them after the 16 bytes of `R`, read big-endian,
are `index`. -/
def checkLeaf (depth index : Nat) (sig : List UInt8) : Bool :=
  let idxSize := (depth + 7) / 8
  decide (17 + idxSize ≤ sig.length) && sig.head? == some (UInt8.ofNat (255 - depth)) &&
    fromBytesBE (slice sig 17 (17 + idxSize)) == index

/-- `closingTree`'s bounds, which `VerifyWithClosing` and `VerifyClosing`
check first: `1 ≤ d ≤ 30` levels of commitment leaves and `1 ≤ c ≤ 64`
closing leaves. -/
def bounds (d c : Nat) : Bool := decide (1 ≤ d ∧ d ≤ 30 ∧ 1 ≤ c ∧ c ≤ 64)

/-- `VerifyWithClosing` for a stateful signature: the layout is within
`closingTree`'s bounds, commitment number `height` has a commitment leaf,
the signature names it, and it verifies. -/
def verifyCommitment (pub : List UInt8) (d c height : Nat) (digest sig : List UInt8) : Bool :=
  bounds d c && decide (height ≤ 2 ^ d - 1) &&
    match (closingLayout d c).leaf height with
    | some (index, depth) => checkLeaf depth index sig && shrincsVerify digest sig pqsigContext pub
    | none => false

/-- `VerifyClosing` for a stateful signature: the layout is within
`closingTree`'s bounds, closing leaf `i` exists, the signature names it, and
it verifies. -/
def verifyClosing (pub : List UInt8) (d c i : Nat) (digest sig : List UInt8) : Bool :=
  bounds d c && decide (i < c) &&
    match (closingLayout d c).leaf (2 ^ d + i) with
    | some (index, depth) => checkLeaf depth index sig && shrincsVerify digest sig pqsigContext pub
    | none => false

/-- Leaf `n` of the commitment leaves is at depth `d + 1` and index `n`. -/
theorem commitment_leafAt (d c n : Nat) (hn : n < 2 ^ d) :
    (closingLayout d c).leafAt n 0 0 = (n, d + 1) := by
  simp [closingLayout, Layout.leafAt, Layout.last, show n ≤ 2 ^ d - 1 by omega]
  omega

/-- Closing leaf `i`, below the last, is at depth `i + 2` and index
`2 ^ (i + 1) + 1`. -/
theorem closing_leafAt_chain (d c i : Nat) (hi : i + 1 < c) :
    (closingLayout d c).leafAt (2 ^ d + i) 0 0 = (2 ^ (i + 1) + 1, i + 2) := by
  have := Nat.two_pow_pos d
  simp only [closingLayout, Layout.leafAt, Layout.last, show ¬(2 ^ d + i ≤ 2 ^ d - 1) by omega,
    ↓reduceIte, show 2 ^ d + i - (2 ^ d - 1) - 1 = i by omega, show i ≠ c - 1 by omega]
  simp only [Prod.mk.injEq]; constructor <;> ring

/-- The last closing leaf, `c - 1`, is at depth `c` and index `2 ^ (c - 1)`. -/
theorem closing_leafAt_last (d c : Nat) (hc : 1 ≤ c) :
    (closingLayout d c).leafAt (2 ^ d + (c - 1)) 0 0 = (2 ^ (c - 1), c) := by
  have := Nat.two_pow_pos d
  simp only [closingLayout, Layout.leafAt, Layout.last,
    show ¬(2 ^ d + (c - 1) ≤ 2 ^ d - 1) by omega, ↓reduceIte,
    show 2 ^ d + (c - 1) - (2 ^ d - 1) - 1 = c - 1 by omega]
  simp only [Prod.mk.injEq]; constructor <;> [ring; omega]

/-- For the bounds `pqsig` enforces, `1 ≤ d ≤ 30` and `1 ≤ c ≤ 64`, btcd's
constructors accept the layout. -/
theorem closingLayout_valid (d c : Nat) (hd : d ≤ 30) (hc1 : 1 ≤ c) (hc : c ≤ 64) :
    (closingLayout d c).valid = true := by
  have h30 : 2 ^ d ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hd
  have h64 : (2 : Nat) ^ 30 < 2 ^ 64 := by norm_num
  simp only [closingLayout, Layout.valid, Layout.depth, Layout.last, Layout.serialize,
    bxmssMaxDepth, fxmssHeight, fxmssIndexBits, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨decide_eq_true (by omega), by omega⟩, decide_eq_true (by omega)⟩,
    decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩, decide_eq_true (by simp)⟩

/-- The leaf a stateful signature names in its first byte and index bytes is
one leaf: two leaves at depths up to 64 whose `checkLeaf` the same signature
passes are equal. -/
theorem checkLeaf_unique {d1 i1 d2 i2 : Nat} {sig : List UInt8} (hd1 : d1 ≤ 64) (hd2 : d2 ≤ 64)
    (h1 : checkLeaf d1 i1 sig = true) (h2 : checkLeaf d2 i2 sig = true) : d1 = d2 ∧ i1 = i2 := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  have hd : d1 = d2 := by
    have := h1.1.2.symm.trans h2.1.2
    simp only [Option.some.injEq] at this
    have := congrArg UInt8.toNat this
    simp only [UInt8.toNat_ofNat'] at this
    omega
  subst hd
  exact ⟨rfl, h1.2.symm.trans h2.2⟩

/-- No closing leaf is at a commitment leaf's position: a commitment leaf is
under the root's left child and a closing leaf under its right child. -/
theorem closing_ne_commitment (d c n i : Nat) (hn : n < 2 ^ d) (hi : i < c) :
    (closingLayout d c).leafAt n 0 0 ≠ (closingLayout d c).leafAt (2 ^ d + i) 0 0 := by
  rw [commitment_leafAt d c n hn]
  by_cases hlast : i + 1 < c
  · rw [closing_leafAt_chain d c i hlast]
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : d = i + 1 := by omega
    subst this
    omega
  · rw [show i = c - 1 by omega, closing_leafAt_last d c (by omega)]
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [show c - 1 = d by omega] at h1
    omega

/-- Every leaf of a closing layout with `d ≤ 30` and `c ≤ 64` is at depth at
most 64. -/
theorem leafAt_depth_le (d c ctr : Nat) (hd : d ≤ 30) (hc1 : 1 ≤ c) (hc : c ≤ 64)
    (hctr : ctr ≤ (closingLayout d c).last) : ((closingLayout d c).leafAt ctr 0 0).2 ≤ 64 := by
  obtain ⟨E, j, heq, hE, -⟩ := Layout.leafAt_spec _ (closingLayout_valid d c hd hc1 hc) ctr 0 0 hctr
  rw [heq]
  simp only [closingLayout, Layout.depth] at hE ⊢
  omega

/-- **A closing signature is not a commitment signature.** A stateful
signature that `VerifyClosing` accepts for closing leaf `i` (so for a layout
within `closingTree`'s bounds) is refused by `VerifyWithClosing` for the same
layout at every height, whatever digest either is given. -/
theorem verifyClosing_not_commitment {pub digest digest' sig : List UInt8} {d c i : Nat}
    (h : verifyClosing pub d c i digest sig = true) (height : Nat) :
    verifyCommitment pub d c height digest' sig = false := by
  have hpos := Nat.two_pow_pos d
  simp only [verifyClosing, bounds, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd1, hd, hc1, hc⟩, hi⟩, h⟩ := h
  have hb : bounds d c = true := by simp only [bounds, decide_eq_true_eq]; omega
  have hcl : (closingLayout d c).leaf (2 ^ d + i) =
      some ((closingLayout d c).leafAt (2 ^ d + i) 0 0) := by
    simp [Layout.leaf, closingLayout, Layout.depth, Layout.last]; omega
  rw [hcl] at h
  simp only [Bool.and_eq_true] at h
  unfold verifyCommitment
  by_cases hh : height ≤ 2 ^ d - 1
  · have hcm : (closingLayout d c).leaf height =
        some ((closingLayout d c).leafAt height 0 0) := by
      simp [Layout.leaf, closingLayout, Layout.depth, Layout.last]; omega
    rw [hcm]
    simp only [hb, decide_eq_true hh, Bool.true_and, Bool.and_eq_false_iff]
    left
    cases hck : checkLeaf ((closingLayout d c).leafAt height 0 0).2
        ((closingLayout d c).leafAt height 0 0).1 sig
    · rfl
    · exfalso
      have hdc := leafAt_depth_le d c (2 ^ d + i) hd hc1 hc
        (by simp [closingLayout, Layout.last]; omega)
      have hdm := leafAt_depth_le d c height hd hc1 hc
        (by simp [closingLayout, Layout.last]; omega)
      obtain ⟨e1, e2⟩ := checkLeaf_unique hdm hdc hck h.1
      exact closing_ne_commitment d c height i (by omega) hi (Prod.ext e2 e1)
  · simp [hh]

/-- **A commitment signature is not a closing signature.** A stateful
signature that `VerifyWithClosing` accepts for some height is refused by
`VerifyClosing` for the same layout and every closing leaf, whatever digest
either is given. -/
theorem verifyCommitment_not_closing {pub digest digest' sig : List UInt8} {d c height : Nat}
    (h : verifyCommitment pub d c height digest sig = true) (i : Nat) :
    verifyClosing pub d c i digest' sig = false := by
  cases hcl : verifyClosing pub d c i digest' sig
  · rfl
  · have := verifyClosing_not_commitment (digest' := digest) hcl height
    rw [h] at this
    cases this

/-- A key with closing leaves, as `GenerateKeyWithClosing` makes it. -/
def closingKey (seed : List UInt8) (d c : Nat) : Option LayoutKey :=
  LayoutKey.generate seed (closingLayout d c) .both

/-- A stateful signature by the leaf at `(index, depth)`, with `depth ≤ 64`
and `index < 2 ^ depth`, passes `checkLeaf depth index`: the check reads back
the height and index the signer wrote. -/
theorem checkLeaf_sign {seed digest ctx sig : List UInt8} {t : Layout} {mode : Mode}
    {k : LayoutKey} {ctr index depth : Nat} (hk : LayoutKey.generate seed t mode = some k)
    (hleaf : t.leaf ctr = some (index, depth)) (h : k.sign digest ctx (some ctr) = .ok sig)
    (hd : depth ≤ 64) (hi : index < 2 ^ depth) : checkLeaf depth index sig = true := by
  obtain ⟨r, rest, rfl, hr⟩ := sign_header hk hleaf h
  have hsz : leafIndexSize depth = (depth + 7) / 8 := by
    simp only [leafIndexSize, ceilDiv, fxmssIndexBits]; omega
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.length_append, toBytesBE_length, hr, hsz]; omega
  · simp [toBytesBE, fxmssHeight]
  · rw [slice_eq_of_eq_append (a := toBytesBE 1 (fxmssHeight - depth) ++ r) rfl
      (by simp [hr]) (by simp [hsz]), fromBytesBE_toBytesBE, Nat.mod_eq_of_lt]
    calc index < 2 ^ depth := hi
      _ ≤ 2 ^ (8 * leafIndexSize depth) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 ^ leafIndexSize depth := by rw [Nat.pow_mul]

/-- **Commitment signatures verify.** For `1 ≤ d ≤ 30` and `1 ≤ c ≤ 64`, a
signature by a key with closing leaves at commitment leaf `n` passes
`VerifyWithClosing` for height `n`. -/
theorem commitment_sig_verifies {seed digest sig : List UInt8} {d c n : Nat} {k : LayoutKey}
    (hd1 : 1 ≤ d) (hd : d ≤ 30) (hc1 : 1 ≤ c) (hc : c ≤ 64) (hk : closingKey seed d c = some k)
    (hn : n < 2 ^ d) (h : k.sign digest pqsigContext (some n) = .ok sig) :
    verifyCommitment k.pubkey d c n digest sig = true := by
  have hb : bounds d c = true := by simp only [bounds, decide_eq_true_eq]; omega
  have hleaf : (closingLayout d c).leaf n = some (n, d + 1) := by
    rw [Layout.leaf]; split
    · rename_i h'; simp [closingLayout, Layout.depth, Layout.last] at h'; omega
    · rw [commitment_leafAt d c n hn]
  simp only [verifyCommitment, hb, show n ≤ 2 ^ d - 1 by omega, decide_true, hleaf, Bool.true_and,
    Bool.and_eq_true]
  exact ⟨checkLeaf_sign hk hleaf h (by omega)
    (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))),
    shrincsVerify_sign hk h⟩

/-- **Closing signatures verify.** For `1 ≤ d ≤ 30` and `1 ≤ c ≤ 64`, a
signature by a key with closing leaves at counter `2 ^ d + i`, `i < c`,
passes `VerifyClosing` for closing leaf `i`. -/
theorem closing_sig_verifies {seed digest sig : List UInt8} {d c i : Nat} {k : LayoutKey}
    (hd1 : 1 ≤ d) (hd : d ≤ 30) (hc : c ≤ 64) (hk : closingKey seed d c = some k) (hi : i < c)
    (h : k.sign digest pqsigContext (some (2 ^ d + i)) = .ok sig) :
    verifyClosing k.pubkey d c i digest sig = true := by
  have hb : bounds d c = true := by simp only [bounds, decide_eq_true_eq]; omega
  have hpos := Nat.two_pow_pos d
  have hl : (closingLayout d c).leaf (2 ^ d + i) =
      some ((closingLayout d c).leafAt (2 ^ d + i) 0 0) := by
    simp [Layout.leaf, closingLayout, Layout.depth, Layout.last]; omega
  have hpos' : ∀ k, 0 < 2 ^ k := Nat.two_pow_pos
  by_cases hlast : i + 1 < c
  · rw [closing_leafAt_chain d c i hlast] at hl
    simp only [verifyClosing, hb, decide_eq_true hi, hl, Bool.true_and, Bool.and_eq_true]
    refine ⟨checkLeaf_sign hk hl h (by omega) ?_, shrincsVerify_sign hk h⟩
    calc 2 ^ (i + 1) + 1 < 2 ^ (i + 1) + 2 ^ (i + 1) := by have := hpos' i; rw [pow_succ]; omega
      _ = 2 ^ (i + 2) := by ring
  · rw [show i = c - 1 by omega, closing_leafAt_last d c (by omega)] at hl
    rw [show i = c - 1 by omega] at h ⊢
    simp only [verifyClosing, hb, decide_eq_true (show c - 1 < c by omega), hl, Bool.true_and,
      Bool.and_eq_true]
    refine ⟨checkLeaf_sign hk hl h (by omega) ?_, shrincsVerify_sign hk h⟩
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **Why both functions take the layout.** A signature by closing leaf 0
of a key with commitment leaves of depth 2 and two closing leaves passes
`checkLeaf` for leaf 3 of a balanced tree of depth 2, the leaf that signs
commitment number 3 in a key of depth 2 without closing leaves: closing leaf
`d - 2` sits where a balanced tree of depth `d` has a leaf, so the bytes
`checkLeaf` reads name different leaves in different layouts. -/
theorem wrong_layout_accepts {seed digest sig : List UInt8} {k : LayoutKey}
    (hk : closingKey seed 2 2 = some k)
    (h : k.sign digest pqsigContext (some (2 ^ 2 + 0)) = .ok sig) :
    (Layout.balanced 2).leaf 3 = some (3, 2) ∧ checkLeaf 2 3 sig = true := by
  have hl : (closingLayout 2 2).leaf (2 ^ 2 + 0) = some (3, 2) := by decide
  exact ⟨by decide, checkLeaf_sign hk hl h (by norm_num) (by norm_num)⟩

end PqChain.Shrincs
