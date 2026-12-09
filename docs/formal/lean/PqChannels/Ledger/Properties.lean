import PqChannels.Ledger.Invariants
import PqChannels.Leaf.Counter

/-!
# Properties of every run of one node

Theorems about transitions and traces, built on the invariant `WF`: statuses
only move forward, a step writes exactly when the persisted state changes, a
node takes a new commitment only on a verified signature, and no commitment
number is signed with two digests.

All of them are about one node. The peer is any sequence of messages. Nothing
here is about two nodes at once, so P2 (agreement between the nodes), P6 (one
holder), P7 (liveness) and P8 (honest runs do not fail) are not stated.
-/

namespace PqChannels.Ledger

open PqChannels.Leaf (NoReuse)

/-- One step never lowers a height and never moves a status backwards. -/
theorem step_monotone {l l' : Ledger} {op : Op} {s : Step} (hw : WF l)
    (ht : Trans l op l' s) :
    l.loc.height ≤ l'.loc.height ∧ l.rem.height ≤ l'.rem.height ∧
    ∀ k, Status.Le (l.loc.table.status k) (l'.loc.table.status k) ∧
      Status.Le (l.rem.table.status k) (l'.rem.table.status k) := by
  have same : l'.loc = l.loc → l'.rem = l.rem →
      l.loc.height ≤ l'.loc.height ∧ l.rem.height ≤ l'.rem.height ∧
      ∀ k, Status.Le (l.loc.table.status k) (l'.loc.table.status k) ∧
        Status.Le (l.rem.table.status k) (l'.rem.table.status k) := by
    intro h₁ h₂
    rw [h₁, h₂]
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun k => ⟨.refl _, .refl _⟩⟩
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases ht with
  | propose => exact same rfl rfl
  | sign => exact same rfl rfl
  | request => exact same rfl rfl
  | yieldTurn => exact same rfl rfl
  | ignore => exact same rfl rfl
  | takeTurn => exact same rfl rfl
  | follow => exact same rfl rfl
  | restart => exact same rfl rfl
  | answer us m htn hm =>
    dsimp only at htn
    subst htn
    have sh := shape_of_valid hw.1 hw.2.2
    exact ⟨Nat.le_succ _, Nat.le_refl _, fun k => ⟨sh.le k, .refl _⟩⟩
  | finish us m htn hm =>
    dsimp only at htn
    subst htn
    have sh := shape_of_valid hw.1 hw.2.1
    exact ⟨Nat.le_succ _, Nat.le_refl _, fun k => ⟨sh.le k, .refl _⟩⟩
  | revokedBy us p htn =>
    dsimp only at htn
    subst htn
    obtain ⟨hc, hrl, hv, hpc, _⟩ := hw
    dsimp only at hrl hv hc hpc
    subst hrl
    have sh := shape_of_valid hc hv
    refine ⟨Nat.le_refl _, ?_, fun k => ⟨.refl _, ?_⟩⟩
    · show rem.height ≤ p.commitment.height
      rw [hpc]; exact Nat.le_succ _
    · show Status.Le _ (p.commitment.table.status k)
      rw [hpc]; exact sh.le k
  | handed p htn =>
    dsimp only at htn
    subst htn
    obtain ⟨hc, hh, _, hle, hpc, _⟩ := hw
    dsimp only at hh hc hpc hle
    refine ⟨Nat.le_refl _, ?_, fun k => ⟨.refl _, ?_⟩⟩
    · show rem.height ≤ p.commitment.height
      rw [hpc]; exact Nat.le_succ _
    · show Status.Le _ (p.commitment.table.status k)
      rw [hpc]; exact hle k

/-- `Steps l l'`: some sequence of inputs takes `l` to `l'`. -/
inductive Steps : Ledger → Ledger → Prop
  | refl (l : Ledger) : Steps l l
  | step {l m n : Ledger} {s : Step} (op : Op) :
      Steps l m → m.exec op = .ok (n, s) → Steps l n

theorem reachable_steps {l l' : Ledger} (h : Reachable l)
    (hs : Steps l l') : Reachable l' := by
  induction hs with
  | refl => exact h
  | step op _ he ih => exact .step op ih he

/-- **Statuses only move forward.** Along any run from a reachable state, in
each of the node's two commitments, an HTLC's status only moves from absent to
live to fulfilled or failed, and the heights never fall. -/
theorem statuses_monotone {l l' : Ledger} (h : Reachable l)
    (hs : Steps l l') :
    l.loc.height ≤ l'.loc.height ∧ l.rem.height ≤ l'.rem.height ∧
    ∀ k, Status.Le (l.loc.table.status k) (l'.loc.table.status k) ∧
      Status.Le (l.rem.table.status k) (l'.rem.table.status k) := by
  induction hs with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, fun k => ⟨.refl _, .refl _⟩⟩
  | step op hs' he ih =>
    have hm := step_monotone (wf_reachable (reachable_steps h hs'))
      (exec_trans he)
    exact ⟨Nat.le_trans ih.1 hm.1, Nat.le_trans ih.2.1 hm.2.1, fun k =>
      ⟨(ih.2.2 k).1.trans (hm.2.2 k).1, (ih.2.2 k).2.trans (hm.2.2 k).2⟩⟩

theorem Status.Le.fulfilled {b : Status} (h : Status.Le .fulfilled b) :
    b = .fulfilled := by
  unfold Status.Le at h
  cases b <;> simp_all

theorem Status.Le.failed {b : Status} (h : Status.Le .failed b) :
    b = .failed := by
  unfold Status.Le at h
  cases b <;> simp_all

/-- **A settled HTLC is never failed later, and a failed one is never
settled.** Once an HTLC is fulfilled or failed in one of the node's
commitments, it has that status in the same commitment in every later
state. -/
theorem ended_is_final {l l' : Ledger} (h : Reachable l) (hs : Steps l l')
    (k : HtlcKey) :
    (l.loc.table.status k = .fulfilled → l'.loc.table.status k = .fulfilled) ∧
    (l.loc.table.status k = .failed → l'.loc.table.status k = .failed) ∧
    (l.rem.table.status k = .fulfilled → l'.rem.table.status k = .fulfilled) ∧
    (l.rem.table.status k = .failed → l'.rem.table.status k = .failed) := by
  have hm := (statuses_monotone h hs).2.2 k
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact Status.Le.fulfilled (e ▸ hm.1)
  · exact Status.Le.failed (e ▸ hm.1)
  · exact Status.Le.fulfilled (e ▸ hm.2)
  · exact Status.Le.failed (e ▸ hm.2)

/-- **Persist discipline.** A step either writes exactly the new persisted
state, or writes nothing and leaves the persisted state as it was. So the
disk of a driver that carries out every write is `restore` of its ledger,
which is what `Op.reconnect` restarts from. -/
theorem persist_discipline {l l' : Ledger} {op : Op} {s : Step}
    (h : l.exec op = .ok (l', s)) :
    s.persist = some l'.restore ∨
      (s.persist = none ∧ l'.restore = l.restore) := by
  have ht := exec_trans h
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases ht with
  | propose _ us u hop htn hu =>
    dsimp only at htn
    rcases htn with ⟨rfl, rfl⟩ | rfl <;> exact Or.inr ⟨rfl, rfl⟩
  | sign => exact Or.inl rfl
  | request htn => dsimp only at htn; subst htn; exact Or.inr ⟨rfl, rfl⟩
  | yieldTurn htn => dsimp only at htn; subst htn; exact Or.inr ⟨rfl, rfl⟩
  | ignore => exact Or.inr ⟨rfl, rfl⟩
  | takeTurn htn => dsimp only at htn; subst htn; exact Or.inr ⟨rfl, rfl⟩
  | follow us u htn hu =>
    dsimp only at htn
    rcases htn with ⟨⟨b, rfl⟩, rfl⟩ | rfl <;> exact Or.inr ⟨rfl, rfl⟩
  | answer => exact Or.inl rfl
  | finish => exact Or.inl rfl
  | revokedBy => exact Or.inl rfl
  | handed => exact Or.inl rfl
  | restart peer t msgs htn =>
    right
    refine ⟨rfl, ?_⟩
    cases turn <;> dsimp only at htn
    case signed => rw [htn.1]
    case revoked => rw [htn.1]
    case answered => rw [htn.1]
    all_goals rcases htn.1 with rfl | rfl <;> rfl

/-- **Both halves or neither (P3, for one node).** A step that changes the
node's own commitment is the receipt of a `commitment_signed` whose `verified`
bit is set, for the node's next height, over the digest the node computes;
and the new commitment is at that height. The `verified` bit stands for both
halves of the real signature. -/
theorem both_halves {l l' : Ledger} {op : Op} {s : Step}
    (h : l.exec op = .ok (l', s)) (hne : l'.loc ≠ l.loc) :
    ∃ m, op = .receive (.commitSig m) ∧ m.verified = true ∧
      m.height = l.loc.height + 1 ∧ l'.loc.height = m.height := by
  have ht := exec_trans h
  cases ht with
  | answer us m htn hm => exact ⟨m, rfl, hm.2.2, hm.1, hm.1.symm⟩
  | finish us m htn hm => exact ⟨m, rfl, hm.2.2, hm.1, hm.1.symm⟩
  | _ => exact absurd rfl hne

/-- The node's in-flight record as a leaf and a digest: the commitment number
it signed, which is the leaf index, and what it signed. -/
def pendingOf (l : Ledger) : Option (Nat × Digest) :=
  match l.turn with
  | .signed _ p => some (p.commitment.height, p.digest)
  | .answered p => some (p.commitment.height, p.digest)
  | _ => none

/-- The leaf and digest of each `commitment_signed` in a list of messages. -/
def released (msgs : List Msg) : List (Nat × Digest) :=
  (sigsOf msgs).map fun m => (m.height, m.digest)

/-- A reachable ledger together with every signature it has released, from the
`Step.send` of each transition and from each reconnection plan. -/
inductive ReachLog : Ledger → List (Nat × Digest) → Prop
  | new (lesser : Bool) : ReachLog (Ledger.new lesser) []
  | step {l l' : Ledger} {s : Step} {g : List (Nat × Digest)} (op : Op) :
      ReachLog l g → l.exec op = .ok (l', s) →
      ReachLog l' (released s.send ++ g)

/-- The ledger accounts for a log: every released signature is for a
commitment the peer has reached, or is the in-flight record. -/
def Cov (l : Ledger) (g : List (Nat × Digest)) : Prop :=
  ∀ n d, (n, d) ∈ g → n ≤ l.rem.height ∨ pendingOf l = some (n, d)

theorem pendingOf_next {l : Ledger} (hw : WF l) {n : Nat} {d : Digest}
    (h : pendingOf l = some (n, d)) : n = l.rem.height + 1 := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases turn <;> simp only [pendingOf] at h <;> try (cases h; done)
  · cases h
    exact congrArg Commitment.height hw.2.2.2.1
  · cases h
    exact congrArg Commitment.height hw.2.2.2.2.1

theorem cov_trans {l l' : Ledger} {op : Op} {s : Step}
    {g : List (Nat × Digest)} (hw : WF l) (ht : Trans l op l' s)
    (hc : Cov l g) : Cov l' g := by
  have keep : l'.rem = l.rem → pendingOf l' = pendingOf l → Cov l' g := by
    intro h₁ h₂ n d hm
    rw [h₁, h₂]; exact hc n d hm
  have fresh : l'.rem = l.rem → pendingOf l = none → Cov l' g := by
    intro h₁ h₂ n d hm
    rw [h₁]
    rcases hc n d hm with hle | hp
    · exact Or.inl hle
    · rw [h₂] at hp; cases hp
  have revoke : ∀ p : InFlight, l'.rem = p.commitment →
      pendingOf l = some (p.commitment.height, p.digest) → Cov l' g := by
    intro p h₁ h₂ n d hm
    have hn := pendingOf_next hw h₂
    left
    rw [h₁]
    rcases hc n d hm with hle | hp
    · omega
    · rw [h₂] at hp
      cases hp
      exact Nat.le_refl _
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases ht with
  | propose _ us u hop htn hu =>
    dsimp only at htn
    rcases htn with ⟨rfl, rfl⟩ | rfl <;> exact keep rfl rfl
  | sign us htn => dsimp only at htn; subst htn; exact fresh rfl rfl
  | request htn => dsimp only at htn; subst htn; exact keep rfl rfl
  | yieldTurn htn => dsimp only at htn; subst htn; exact keep rfl rfl
  | ignore => exact hc
  | takeTurn htn => dsimp only at htn; subst htn; exact keep rfl rfl
  | follow us u htn hu =>
    dsimp only at htn
    rcases htn with ⟨⟨b, rfl⟩, rfl⟩ | rfl <;> exact keep rfl rfl
  | answer us m htn hm => dsimp only at htn; subst htn; exact fresh rfl rfl
  | finish us m htn hm => dsimp only at htn; subst htn; exact fresh rfl rfl
  | revokedBy us p htn => dsimp only at htn; subst htn; exact revoke p rfl rfl
  | handed p htn => dsimp only at htn; subst htn; exact revoke p rfl rfl
  | restart peer t msgs htn =>
    cases turn <;> dsimp only at htn
    case signed => rw [htn.1]; exact hc
    case revoked => rw [htn.1]; exact hc
    case answered => rw [htn.1]; exact hc
    all_goals rcases htn.1 with rfl | rfl <;> exact keep rfl rfl

/-- Every signature a step releases is the in-flight record of the state the
step leads to, which `persist_discipline` says is written by the same step or
was on disk already. -/
theorem released_is_pending {l l' : Ledger} {op : Op} {s : Step}
    (ht : Trans l op l' s) :
    ∀ e ∈ released s.send, pendingOf l' = some e := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases ht with
  | sign us htn => intro e he; simp [released, sigsOf, Ledger.persisted] at he; subst he; rfl
  | answer us m htn hm =>
    intro e he; simp [released, sigsOf, Ledger.persisted] at he; subst he; rfl
  | restart peer t msgs htn =>
    intro e he
    simp only [released, List.mem_map] at he
    obtain ⟨m, hm, rfl⟩ := he
    cases turn <;> dsimp only at htn
    case signed => rw [htn.2 m hm]; simp only [htn.1]; rfl
    case answered => rw [htn.2 m hm]; simp only [htn.1]; rfl
    all_goals (rw [htn.2] at hm; cases hm)
  | _ => intro e he; simp [released, sigsOf, Ledger.persisted] at he

theorem reachLog_inv {l : Ledger} {g : List (Nat × Digest)}
    (h : ReachLog l g) : WF l ∧ Cov l g ∧ NoReuse g := by
  induction h with
  | new lesser =>
    refine ⟨wf_new lesser, ?_, ?_⟩
    · intro n d hm; cases hm
    · intro n d d' hm; cases hm
  | @step l l' s g op _ he ih =>
    obtain ⟨hw, hc, hn⟩ := ih
    have ht := exec_trans he
    have hw' := wf_trans hw ht
    have hc' := cov_trans hw ht hc
    have hp := released_is_pending ht
    refine ⟨hw', ?_, ?_⟩
    · intro n d hm
      rcases List.mem_append.1 hm with hm | hm
      · exact Or.inr (hp _ hm)
      · exact hc' n d hm
    · have cross : ∀ n d d', (n, d) ∈ released s.send → (n, d') ∈ g →
          d = d' := by
        intro n d d' h₁ h₂
        have hpn := hp _ h₁
        rcases hc' n d' h₂ with hle | hp'
        · have := pendingOf_next hw' hpn
          omega
        · rw [hpn] at hp'
          cases hp'
          rfl
      intro n d d' h₁ h₂
      rcases List.mem_append.1 h₁ with h₁ | h₁ <;>
        rcases List.mem_append.1 h₂ with h₂ | h₂
      · have := (hp _ h₁).symm.trans (hp _ h₂)
        cases this
        rfl
      · exact cross n d d' h₁ h₂
      · exact (cross n d' d h₂ h₁).symm
      · exact hn n d d' h₁ h₂

/-- **No leaf signs twice (P4), and the digest part of exact replay (P5), for
one node.** Over every run of a node, under any peer messages and with a
restart from disk at any point, no two `commitment_signed` messages the node
sends, retransmissions included, carry the same commitment number and
different digests. The commitment number is the leaf index. -/
theorem ledger_no_leaf_reuse {l : Ledger} {g : List (Nat × Digest)}
    (h : ReachLog l g) : NoReuse g :=
  (reachLog_inv h).2.2

end PqChannels.Ledger
