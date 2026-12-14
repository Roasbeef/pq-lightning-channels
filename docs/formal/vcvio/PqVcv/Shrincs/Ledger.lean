import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability

/-!
# From the ledger's no-leaf-reuse property to the synchronized game

The reductions of `PqVcv.Shrincs.Stateful` hold in VCVio's synchronized
game, whose signing oracle answers only the first request at each epoch and
records it in a `SyncSignatureAlg.History`. A channel node signs many
`commitment_signed` messages, and retransmits some of them. This module
states why the game's oracle covers every signature the node releases.

The Lean model of the ledger (`docs/formal/lean`, Lake package
`pqchannels`) proves `PqChannels.Ledger.ledger_no_leaf_reuse`: every log of
released signatures that a reachable ledger produces satisfies
`PqChannels.Leaf.NoReuse`, that no leaf appears in it with two different
digests. The leaf is the commitment number. That package builds on a
different Lean toolchain and cannot be imported here, so `NoReuse` is
restated below with the same definition, and the property is taken as a
hypothesis. The two definitions are compared by hand; nothing checks them
against each other.

`history_of_noReuse` is the step: replay the log, oldest entry first,
through the oracle's `record`. Under `NoReuse`, every released pair `(n, d)`
is the first request at leaf `n`, so the oracle's one answer at `n` is the
signature on `d`, and every retransmission is a copy of it. An adversary
that watches the channel therefore sees nothing the game's oracle does not
give it.
-/

namespace PqVcv.Shrincs.Ledger

open SyncSignatureAlg

variable {D S : Type}

/-- No leaf in the log signed two different digests. The same definition as
`PqChannels.Leaf.NoReuse` in `docs/formal/lean`. -/
def NoReuse (log : List (ℕ × D)) : Prop :=
  ∀ n d d', (n, d) ∈ log → (n, d') ∈ log → d = d'

/-- The digest of the first entry at leaf `n`, if there is one. -/
def firstAt (log : List (ℕ × D)) (n : ℕ) : Option D :=
  (log.find? (fun e => e.1 = n)).map Prod.snd

/-- The history the synchronized oracle builds from requests in order, with
`sign n d` the answer to the request for `d` at leaf `n`. -/
def replay (sign : ℕ → D → Option S) (h : History ℕ D S) (log : List (ℕ × D)) :
    History ℕ D S :=
  log.foldl (fun h e => record h e.1 e.2 (sign e.1 e.2)) h

/-- Replaying requests keeps a used leaf as it is and records the first
request at an unused one. -/
theorem replay_apply (sign : ℕ → D → Option S) (log : List (ℕ × D)) :
    ∀ (h : History ℕ D S) (n : ℕ), replay sign h log n =
      match h n with
      | some e => some e
      | none => (firstAt log n).map fun d => (d, sign n d) := by
  induction log with
  | nil =>
    intro h n
    cases hn : h n <;> simp [replay, firstAt, hn]
  | cons e rest ih =>
    intro h n
    obtain ⟨m, d⟩ := e
    simp only [replay, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hmn : m = n
    · subst hmn
      cases hn : h m with
      | none => rw [record_unused _ _ _ _ hn]; simp [firstAt]
      | some e => simp [record, hn]
    · have hrec : record h m d (sign m d) n = h n := record_other _ _ _ _ _ (Ne.symm hmn)
      rw [hrec]
      cases hn : h n with
      | none => simp [firstAt, hmn]
      | some e => rfl

/-- Under `NoReuse`, the first entry at a leaf is every entry at that leaf. -/
theorem firstAt_of_noReuse {log : List (ℕ × D)} (hnr : NoReuse log) {n : ℕ} {d : D}
    (hm : (n, d) ∈ log) : firstAt log n = some d := by
  unfold firstAt
  cases hf : log.find? (fun e => e.1 = n) with
  | none =>
    exact absurd hf (by
      rw [List.find?_eq_none]; intro h; exact h _ hm (by simp))
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hen : e.1 = n := by simpa using List.find?_some hf
    obtain ⟨m, d'⟩ := e
    simp only at hen
    subst hen
    simp [hnr m d d' hm he]

/-- **Released signatures are oracle answers.** Replay a log of released
`(leaf, digest)` pairs, oldest first, through the synchronized oracle from
the empty history. If the log satisfies `NoReuse`, as the ledger's
`ledger_no_leaf_reuse` proves of every log a reachable ledger produces,
then every released pair `(n, d)` is the oracle's recorded first request at
leaf `n`, answered by the signature on `d`. -/
theorem history_of_noReuse (sign : ℕ → D → Option S) {log : List (ℕ × D)}
    (hnr : NoReuse log) {n : ℕ} {d : D} (hm : (n, d) ∈ log) :
    replay sign emptyHistory log n = some (d, sign n d) := by
  rw [replay_apply]
  simp [emptyHistory, firstAt_of_noReuse hnr hm]

/-- `NoReuse` does not depend on the order of the log, so the ledger's log,
newest first, and its reverse, oldest first, satisfy it together. -/
theorem noReuse_reverse {log : List (ℕ × D)} : NoReuse log.reverse ↔ NoReuse log := by
  simp [NoReuse]

/-- `NoReuse` is needed: two digests at one leaf leave the second without an
answer from the oracle. -/
theorem replay_reuse (sign : ℕ → D → Option S) (n : ℕ) (d d' : D) (hdd : d ≠ d') :
    replay sign emptyHistory [(n, d), (n, d')] n ≠ some (d', sign n d') := by
  rw [replay_apply]
  simp [emptyHistory, firstAt, hdd]

end PqVcv.Shrincs.Ledger
