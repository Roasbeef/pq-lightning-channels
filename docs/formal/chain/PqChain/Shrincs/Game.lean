import PqChain.Shrincs.Signer
/-!
  # The funding signer and the hypothesis of the VCVio game

  `docs/formal/vcvio` bounds a channel adversary's advantage against
  SHRINCS in `PqVcv.Channel.Shrincs.channel_shrincs`. Its signing oracle for
  the stateful path is VCVio's synchronized oracle, which answers only the
  first request at each leaf. `PqVcv.Shrincs.Ledger.history_of_noReuse`
  says why that oracle covers a channel node: replay the node's log of
  released `(leaf, digest)` pairs, oldest first, through the oracle; if the
  log satisfies `NoReuse`, every released pair is the oracle's first
  request at its leaf, and every retransmission is a copy of its answer.
  `NoReuse` is the hypothesis there, and nothing in that package proves it
  of a signer.

  **The two packages are matched by hand.** `docs/formal/vcvio` builds on
  Lean v4.36.0 with VCVio, and this package on v4.34.1 with btclean, so
  neither can import the other, and no definition can be shared between
  them as a Lean term. `PqVcv.Shrincs.Ledger.NoReuse` restates the ledger
  model's `PqChannels.Leaf.NoReuse` with the same definition:

  ```text
  ∀ n d d', (n, d) ∈ log → (n, d') ∈ log → d = d'
  ```

  `noReuse_def` states that text of the predicate this package uses, by
  `Iff.rfl`, so the two definitions can be compared word for word. The
  comparison is by reading; no tool checks it.

  | Theorem | Statement |
  |---|---|
  | `noReuse_def` | the predicate, in the words of both definitions |
  | `game_hypothesis` | **the funding signer's log of `(counter, message)` pairs satisfies `NoReuse`**, newest first and oldest first, in every reachable state of the ledger |
  | `released_first` | in that log, oldest first, every entry is the first at its counter: the synchronized oracle's one answer there (the content of `history_of_noReuse`, restated without VCVio) |
  | `balanced_counter`, `closing_counter` | the counter is the leaf index of the game's tree: in a balanced tree of depth `d`, and in `pqsig`'s closing layout, commitment counter `n` selects the leaf at index `n` |

  What the game calls a digest is here the bytes the signer signs,
  `Funding.msg` of the ledger's digest, and what it calls a leaf is the
  commitment number. The game's tree is a balanced FXMSS tree of depth `d`
  (`PqVcv.Shrincs.Stateful.scheme d K`); `balanced_counter` shows that its
  leaf `n` is the leaf the signer uses for commitment `n`. With `pqsig`'s
  closing layout the commitment leaves are one level deeper, under the
  join, and their indices are still `n` (`closing_counter`); the game does
  not model that layout or the closing leaves.
-/

namespace PqChain.Shrincs.Game

open BtcLean.Shrincs PqChannels.Ledger PqChain.Shrincs.Signer

/-- **The predicate of both packages.** `PqChannels.Leaf.NoReuse`, which
`PqVcv.Shrincs.Ledger.NoReuse` restates, is exactly this. -/
theorem noReuse_def {D : Type} (log : List (Nat × D)) :
    PqChannels.Leaf.NoReuse log ↔ ∀ n d d', (n, d) ∈ log → (n, d') ∈ log → d = d' := Iff.rfl

/-- The funding signer's log as the game sees it: each signature's counter
and the bytes it signs, newest first. -/
def gameLog (log : List Entry) : List (Nat × List UInt8) :=
  log.map fun e => (e.counter, e.message)

/-- **The game's hypothesis holds of the funding signer.** In every state
the ledger reaches, under any peer messages and with a restart at any
point, the signer's log of `(counter, message)` pairs satisfies `NoReuse`,
and so does its reverse, the order in which `history_of_noReuse` replays
it. -/
theorem game_hypothesis (F : Funding) {l : Ledger} {log : List Entry} (h : F.Reach l log) :
    PqChannels.Leaf.NoReuse (gameLog log) ∧ PqChannels.Leaf.NoReuse (gameLog log).reverse := by
  have hn : PqChannels.Leaf.NoReuse (gameLog log) := by
    intro n m m' h₁ h₂
    simp only [gameLog, List.mem_map, Prod.mk.injEq] at h₁ h₂
    obtain ⟨e, he, rfl, rfl⟩ := h₁
    obtain ⟨e', he', hc, rfl⟩ := h₂
    rw [F.same_counter h he he' hc.symm]
  exact ⟨hn, fun n d d' h₁ h₂ => hn n d d' (List.mem_reverse.1 h₁) (List.mem_reverse.1 h₂)⟩

/-- The message of the first entry at counter `n`, if there is one. -/
def firstAt {D : Type} (log : List (Nat × D)) (n : Nat) : Option D :=
  (log.find? fun e => e.1 = n).map Prod.snd

/-- Under `NoReuse`, the first entry at a counter is every entry there. -/
theorem firstAt_of_noReuse {D : Type} {log : List (Nat × D)}
    (hnr : PqChannels.Leaf.NoReuse log) {n : Nat} {d : D} (hm : (n, d) ∈ log) :
    firstAt log n = some d := by
  unfold firstAt
  cases hf : log.find? (fun e => e.1 = n) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ hm)
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hen : e.1 = n := by simpa using List.find?_some hf
    obtain ⟨m, d'⟩ := e
    simp only at hen
    subst hen
    simp [hnr m d d' hm he]

/-- **Every released signature is the first request at its counter.** Read
oldest first, as the synchronized oracle receives them, the first entry of
the funding signer's log at each counter is every entry there. So the
oracle's one answer at that leaf, to its first request, is the signature on
every message the node released at that counter. -/
theorem released_first (F : Funding) {l : Ledger} {log : List Entry} (h : F.Reach l log)
    {n : Nat} {m : List UInt8} (hm : (n, m) ∈ (gameLog log).reverse) :
    firstAt (gameLog log).reverse n = some m :=
  firstAt_of_noReuse (game_hypothesis F h).2 hm

/-- In a balanced tree of positive depth `d`, counter `n` below `2 ^ d`
selects the leaf at index `n` and depth `d`: the game's leaf `n`. -/
theorem balanced_counter (d n : Nat) (hd : d ≠ 0) (hn : n < 2 ^ d) :
    (Layout.balanced d).leaf n = some (n, d) := by
  have hn' : ¬ ((Layout.balanced d).depth = 0 ∨ (Layout.balanced d).last < n) := by
    simp only [Layout.depth, Layout.last]; omega
  simp only [Layout.leaf, hn', ↓reduceIte, Layout.leafAt, Nat.zero_mul, Nat.zero_add]

/-- In `pqsig`'s closing layout, commitment counter `n` below `2 ^ d`
selects the leaf at index `n`, one level below the commitment subtree's
root. -/
theorem closing_counter (d c n : Nat) (hn : n < 2 ^ d) :
    (closingLayout d c).leaf n = some (n, d + 1) := by
  have hn' : ¬ ((closingLayout d c).depth = 0 ∨ (closingLayout d c).last < n) := by
    simp only [closingLayout, Layout.depth, Layout.last]; omega
  simp only [Layout.leaf, hn', ↓reduceIte, commitment_leafAt d c n hn]

end PqChain.Shrincs.Game
