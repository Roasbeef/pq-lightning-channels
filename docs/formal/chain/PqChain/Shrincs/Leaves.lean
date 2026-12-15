import PqChain.Shrincs.Closing
import PqChannels.Leaf.Counter
/-!
  # Which one-time leaf a SHRINCS signature uses

  A stateful SHRINCS key is a tree of one-time WOTS+C leaves, and the rule
  every signer must keep (rule LF2 for the funding key) is that no leaf
  signs two different messages. The ledger model of `docs/formal/lean`
  states that rule over commitment numbers (`ledger_no_leaf_reuse`), and
  the counter model over abstract counters (`PqChannels.Leaf.no_leaf_reuse`).
  Neither knows what a leaf is. This module says what a leaf is in
  btclean's model of btcd's signer, and proves that the map from a state
  counter to a leaf is injective, so a log with no counter used for two
  messages has no leaf used for two messages.

  **A leaf is the input of its one-time secret.** `LayoutKey.signStateful`
  derives the WOTS+C chain secrets of the leaf at `(index, depth)` as
  `wotsCSecret k.leafSeed k.pkSeed k.layout.shape k.layout.depth
  (fxmssHeight - depth) index chain`. `LeafId` is those arguments other than
  the chain, so two stateful signatures with the same `LeafId` use the same
  one-time secret, and two with different `LeafId`s use different inputs to
  it. `LayoutKey.leafId k ctr` is the leaf that counter `ctr` selects, or
  `none` when the counter selects no leaf and `LayoutKey.sign` falls back to
  the stateless path, which uses no one-time leaf.

  | Name | What it says |
  |---|---|
  | `Layouts.depth_le` | the depth of a valid layout is at most `fxmssHeight` |
  | `Layouts.leafAt_injective`, `Layouts.leaf_injective` | two counters a valid layout maps to the same leaf position are equal |
  | `generate_valid` | a generated key's layout is valid |
  | `leafId_injective` | two counters of a generated key with the same `LeafId` are equal |
  | `sign_leafId` | with a counter that selects a leaf, `LayoutKey.sign` is `signStateful` at that leaf |
  | `NoReuseOn` | no leaf of a log signs two different messages |
  | `noReuse_leafLog` | a log of counters with no counter used for two messages gives a log of leaves with no leaf used for two messages |

  Nothing here is about the security of SHRINCS: that a reused leaf lets
  someone forge is the reason for the rule, and is not modelled.
-/

namespace PqChain.Shrincs

open BtcLean.Shrincs

namespace Layouts

open BtcLean.Shrincs.Layout

/-- The depth of a valid layout is at most `fxmssHeight`, so the height
`fxmssHeight - depth` of each of its leaves determines the depth. -/
theorem depth_le (t : BtcLean.Shrincs.Layout) (hv : t.valid = true) :
    t.depth ≤ fxmssHeight := by
  cases t with
  | unbalanced d =>
    simp only [valid, decide_eq_true_eq] at hv
    simp only [depth, fxmssHeight]; omega
  | balanced d =>
    have : d ≤ 64 := by simp only [valid, bxmssMaxDepth] at hv; exact of_decide_eq_true hv
    simp only [depth, fxmssHeight]; omega
  | join l r =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨⟨-, -⟩, hmax⟩, -⟩, -⟩, -⟩ := hv
    simp only [depth]; omega

/-- **Distinct counters select distinct leaves.** In a valid layout whose
root is at `(i0, d0)`, two counters up to the last that `leafAt` maps to the
same position are equal. -/
theorem leafAt_injective (t : BtcLean.Shrincs.Layout) (hv : t.valid = true) (c₁ c₂ i0 d0 : Nat)
    (h₁ : c₁ ≤ t.last) (h₂ : c₂ ≤ t.last) (h : t.leafAt c₁ i0 d0 = t.leafAt c₂ i0 d0) :
    c₁ = c₂ := by
  induction t generalizing c₁ c₂ i0 d0 with
  | balanced d =>
    simp only [leafAt, Prod.mk.injEq] at h
    omega
  | unbalanced d =>
    simp only [last] at h₁ h₂
    by_cases e₁ : c₁ = d <;> by_cases e₂ : c₂ = d
    · omega
    · simp only [leafAt, e₁, e₂, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨hi, hd⟩ := h
      have : d = c₂ + 1 := by omega
      subst this
      generalize i0 * 2 ^ (c₂ + 1) = x at hi
      omega
    · simp only [leafAt, e₁, e₂, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨hi, hd⟩ := h
      have : d = c₁ + 1 := by omega
      subst this
      generalize i0 * 2 ^ (c₁ + 1) = x at hi
      omega
    · simp only [leafAt, e₁, e₂, ↓reduceIte, Prod.mk.injEq] at h
      omega
  | join l r ihl ihr =>
    have hv' := hv
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv'
    obtain ⟨⟨⟨⟨⟨hl, hr⟩, -⟩, -⟩, -⟩, -⟩ := hv'
    simp only [last] at h₁ h₂
    -- A counter of the left subtree and one of the right meet at the same
    -- depth only at indices that differ in the bit below the join.
    have cross : ∀ a b, a ≤ l.last → ¬ b ≤ l.last → b ≤ l.last + r.last + 1 →
        l.leafAt a (2 * i0) (d0 + 1) ≠ r.leafAt (b - l.last - 1) (2 * i0 + 1) (d0 + 1) := by
      intro a b ha hb hb' heq
      obtain ⟨E, j, e1, -, -, hj, -, -⟩ := leafAt_spec l hl a (2 * i0) (d0 + 1) ha
      obtain ⟨E', j', e2, -, -, hj', -, -⟩ :=
        leafAt_spec r hr (b - l.last - 1) (2 * i0 + 1) (d0 + 1) (by omega)
      rw [e1, e2, Prod.mk.injEq] at heq
      obtain ⟨hi, hd⟩ := heq
      have hE : E' = E := by omega
      subst hE
      have : (2 * i0 + 1) * 2 ^ E' = 2 * i0 * 2 ^ E' + 2 ^ E' := by ring
      rw [this] at hi
      generalize 2 * i0 * 2 ^ E' = x at hi
      omega
    by_cases a₁ : c₁ ≤ l.last <;> by_cases a₂ : c₂ ≤ l.last
    · simp only [leafAt, a₁, a₂, ↓reduceIte] at h
      exact ihl hl _ _ _ _ a₁ a₂ h
    · simp only [leafAt, a₁, a₂, ↓reduceIte] at h
      exact absurd h (cross c₁ c₂ a₁ a₂ h₂)
    · simp only [leafAt, a₁, a₂, ↓reduceIte] at h
      exact absurd h.symm (cross c₂ c₁ a₂ a₁ h₁)
    · simp only [leafAt, a₁, a₂, ↓reduceIte] at h
      have := ihr hr _ _ _ _ (by omega) (by omega) h
      omega

/-- **Distinct counters select distinct leaves**, for `Layout.leaf`. -/
theorem leaf_injective {t : BtcLean.Shrincs.Layout} (hv : t.valid = true) {c₁ c₂ : Nat}
    {p : Nat × Nat} (h₁ : t.leaf c₁ = some p) (h₂ : t.leaf c₂ = some p) : c₁ = c₂ := by
  simp only [leaf] at h₁ h₂
  split at h₁
  · cases h₁
  split at h₂
  · cases h₂
  rename_i n₁ n₂
  exact leafAt_injective t hv c₁ c₂ 0 0 (by omega) (by omega)
    ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)

/-- The leaf a counter selects is at most as deep as the layout. -/
theorem leaf_depth_le {t : BtcLean.Shrincs.Layout} (hv : t.valid = true) {c index depth : Nat}
    (h : t.leaf c = some (index, depth)) : depth ≤ t.depth := by
  simp only [leaf] at h
  split at h
  · cases h
  rename_i hn
  obtain ⟨E, j, e, hE, -⟩ := leafAt_spec t hv c 0 0 (by omega)
  rw [e] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  omega

end Layouts

/-- The inputs of a stateful leaf's one-time secret, other than the chain:
the arguments `LayoutKey.signStateful` passes to `wotsCSecret`. Two stateful
signatures with the same `LeafId` use the same one-time secret. -/
structure LeafId where
  /-- The seed of the WOTS+C chain secrets, `layoutLeafSeed`. -/
  leafSeed : List UInt8
  /-- `pk_seed`. -/
  pkSeed : List UInt8
  /-- The layout's structure flag. -/
  shape : Nat
  /-- The layout's depth. -/
  treeDepth : Nat
  /-- The leaf's height, `fxmssHeight` less its depth. -/
  height : Nat
  /-- The leaf's index at its depth. -/
  index : Nat
  deriving DecidableEq, Repr

/-- The leaf that counter `ctr` of a key selects, or `none` when the counter
selects no leaf (the layout has none, or the counter is past the last). -/
def leafId (k : LayoutKey) (ctr : Nat) : Option LeafId :=
  (k.layout.leaf ctr).map fun p =>
    ⟨k.leafSeed, k.pkSeed, k.layout.shape, k.layout.depth, fxmssHeight - p.2, p.1⟩

/-- `LayoutKey.generate` returns a key only for a valid layout, and the key
holds that layout. -/
theorem generate_valid {seed : List UInt8} {t : BtcLean.Shrincs.Layout} {mode : Mode}
    {k : LayoutKey} (h : LayoutKey.generate seed t mode = some k) :
    k.layout = t ∧ t.valid = true := by
  unfold LayoutKey.generate at h
  split at h
  · cases h
  · rename_i hn
    cases h
    refine ⟨rfl, ?_⟩
    cases hv : t.valid
    · exact absurd (Or.inr hv) hn
    · rfl

/-- **Distinct counters of a key use distinct one-time leaves.** For a key
whose layout is valid, two counters with the same `LeafId` are equal. -/
theorem leafId_injective {k : LayoutKey} (hv : k.layout.valid = true) {c₁ c₂ : Nat}
    {x : LeafId} (h₁ : leafId k c₁ = some x) (h₂ : leafId k c₂ = some x) : c₁ = c₂ := by
  simp only [leafId, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨⟨i₁, d₁⟩, e₁, rfl⟩ := h₁
  obtain ⟨⟨i₂, d₂⟩, e₂, he⟩ := h₂
  simp only [LeafId.mk.injEq] at he
  have hd₁ := Layouts.leaf_depth_le hv e₁
  have hd₂ := Layouts.leaf_depth_le hv e₂
  have hdep := Layouts.depth_le k.layout hv
  have : (i₂, d₂) = (i₁, d₁) := by
    simp only [fxmssHeight] at he hdep
    simp only [Prod.mk.injEq]; omega
  rw [this] at e₂
  exact Layouts.leaf_injective hv e₁ e₂

/-- **A counter that selects a leaf signs with that leaf.** For a key that
signs on the stateful path and a context of at most 255 bytes, the signature
`LayoutKey.sign` makes at a counter that selects the leaf at
`(index, depth)` is `signStateful` at that leaf, whose chain secrets are
derived from the fields of `leafId`. -/
theorem sign_leafId {k : LayoutKey} {message ctx : List UInt8} {ctr index depth : Nat}
    (hctx : ctx.length ≤ 255) (hm : k.mode.stateful = true)
    (hl : k.layout.leaf ctr = some (index, depth)) :
    k.sign message ctx (some ctr) = k.signStateful message ctx index depth ∧
      leafId k ctr =
        some ⟨k.leafSeed, k.pkSeed, k.layout.shape, k.layout.depth, fxmssHeight - depth, index⟩ := by
  refine ⟨?_, by simp [leafId, hl]⟩
  unfold LayoutKey.sign
  simp [show ¬ 255 < ctx.length by omega, hm, hl]

/-- No leaf of a log signs two different messages. Over leaves numbered by
`Nat` this is `PqChannels.Leaf.NoReuse` (`noReuseOn_nat`). -/
def NoReuseOn {L D : Type} (log : List (L × D)) : Prop :=
  ∀ x d d', (x, d) ∈ log → (x, d') ∈ log → d = d'

/-- `NoReuseOn` over leaves numbered by `Nat` is the ledger model's
`NoReuse`, by definition. -/
theorem noReuseOn_nat {D : Type} (log : List (Nat × D)) :
    NoReuseOn log ↔ PqChannels.Leaf.NoReuse log := Iff.rfl

/-- The leaves a key's counters select, each with the message signed there.
An entry whose counter selects no leaf signs statelessly and is dropped. -/
def leafLog {D : Type} (k : LayoutKey) (log : List (Nat × D)) : List (LeafId × D) :=
  log.filterMap fun e => (leafId k e.1).map (·, e.2)

/-- An entry of a leaf log comes from an entry of the counter log whose
counter selects that leaf. -/
theorem mem_leafLog {D : Type} {k : LayoutKey} {log : List (Nat × D)} {x : LeafId} {d : D} :
    (x, d) ∈ leafLog k log ↔ ∃ c, (c, d) ∈ log ∧ leafId k c = some x := by
  simp only [leafLog, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, d'⟩, hm, x', hx, rfl, rfl⟩
    exact ⟨c, hm, hx⟩
  · rintro ⟨c, hm, hx⟩
    exact ⟨(c, d), hm, x, hx, rfl, rfl⟩

/-- **From counters to leaves.** If no counter of a log signs two different
messages, no one-time leaf the counters select does either. -/
theorem noReuse_leafLog {D : Type} {k : LayoutKey} (hv : k.layout.valid = true)
    {log : List (Nat × D)} (h : PqChannels.Leaf.NoReuse log) : NoReuseOn (leafLog k log) := by
  intro x d d' h₁ h₂
  obtain ⟨c₁, m₁, e₁⟩ := mem_leafLog.1 h₁
  obtain ⟨c₂, m₂, e₂⟩ := mem_leafLog.1 h₂
  rw [leafId_injective hv e₁ e₂] at m₁
  exact h c₂ d d' m₁ m₂

end PqChain.Shrincs
