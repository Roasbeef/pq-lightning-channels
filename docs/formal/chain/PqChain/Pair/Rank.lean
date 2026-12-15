import PqChain.Pair.Props

/-!
  # How far a node is from the turn

  `rank n w` measures how far node `n` is from holding the turn in a world
  of the invariant, as a pair ordered lexicographically: the first
  component is the phase, the second the number of messages left in that
  phase. `helper n c` is the step that moves `n` closer from a phase `c`.

  | Phase | `n`'s peer | `n` | The step that moves on |
  |---|---|---|---|
  | 10 | waits for its own `yield` or revocation to arrive | waits | the peer receives |
  | 9 | `HoldIdle` | `WaitIdle false` | `n` asks for the turn |
  | 8 | `HoldIdle` | `WaitIdle true` | the peer receives the `update_noop` |
  | 7 | `Building` | any | the peer signs |
  | 6 | `Signed` | before its answer | `n` receives the next update or the signature |
  | 5 | `Signed` | `Answered` | the peer receives the next message |
  | 4 | `Revoked` | `Answered` | the peer receives the signature |
  | 3 | waits | `Answered` | `n` receives the revocation |
  | 2 | waits | `WaitIdle true`, a `yield` in flight | `n` receives it |

  `progress` proves that, while the connection stays up, no step makes the
  rank of a node that does not hold the turn larger unless the node takes
  the turn, and the step `helper` names makes it smaller. `helper_enabled`
  proves that step can be taken. `PqChain.Pair.Live` puts these together
  under a fairness hypothesis.
-/

namespace PqChain.Pair

open PqChannels.Ledger

/-- The rank, from the peer's phase and `n`'s phase, and the messages in
flight to the peer and to `n`. -/
def rankOf : Turn → Turn → List Msg → List Msg → Nat × Nat
  | .holdIdle, .waitIdle false, _, _ => (9, 0)
  | .holdIdle, .waitIdle true, _, _ => (8, 0)
  | .building _, _, _, _ => (7, 0)
  | .signed _ _, .answered _, qp, _ => (5, qp.length)
  | .signed _ _, _, _, qn => (6, qn.length)
  | .revoked _, _, _, _ => (4, 0)
  | .waitIdle _, .answered _, _, _ => (3, 0)
  | .answered _, .waitIdle _, _, _ => (10, 0)
  | .waitIdle _, .waitIdle _, _, qn => if qn.head? = some .yield then (2, 0) else (10, 0)
  | _, _, _, _ => (0, 0)

/-- **The distance of node `n` from the turn.** -/
def rank (n : Side) (w : World) : Nat × Nat :=
  rankOf (w.node n.other).turn (w.node n).turn (w.inbox n.other) (w.inbox n)

@[simp] theorem rankOf_idle (r : Bool) (qp qn : List Msg) :
    rankOf .holdIdle (.waitIdle r) qp qn = if r then (8, 0) else (9, 0) := by cases r <;> rfl
@[simp] theorem rankOf_building (us : List Update) (t : Turn) (qp qn : List Msg) :
    rankOf (.building us) t qp qn = (7, 0) := rfl
@[simp] theorem rankOf_answered (us : List Update) (p q : InFlight) (qp qn : List Msg) :
    rankOf (.signed us p) (.answered q) qp qn = (5, qp.length) := rfl
@[simp] theorem rankOf_signed_wait (us : List Update) (p : InFlight) (r : Bool) (qp qn : List Msg) :
    rankOf (.signed us p) (.waitIdle r) qp qn = (6, qn.length) := rfl
@[simp] theorem rankOf_signed_following (us vs : List Update) (p : InFlight) (qp qn : List Msg) :
    rankOf (.signed us p) (.following vs) qp qn = (6, qn.length) := rfl
@[simp] theorem rankOf_revoked (us : List Update) (t : Turn) (qp qn : List Msg) :
    rankOf (.revoked us) t qp qn = (4, 0) := by cases t <;> rfl
@[simp] theorem rankOf_finished (r : Bool) (q : InFlight) (qp qn : List Msg) :
    rankOf (.waitIdle r) (.answered q) qp qn = (3, 0) := rfl
@[simp] theorem rankOf_finished' (r : Bool) (q : InFlight) (qp qn : List Msg) :
    rankOf (.answered q) (.waitIdle r) qp qn = (10, 0) := rfl
@[simp] theorem rankOf_wait (r r' : Bool) (qp qn : List Msg) :
    rankOf (.waitIdle r) (.waitIdle r') qp qn =
      if qn.head? = some .yield then (2, 0) else (10, 0) := rfl

/-- The step that moves node `n` on from phase `c`. -/
def helper (n : Side) : Nat → Side × Kind
  | 9 => (n, .cmd .requestTurn)
  | 7 => (n.other, .cmd .sign)
  | 6 => (n, .recv)
  | 3 => (n, .recv)
  | 2 => (n, .recv)
  | _ => (n.other, .recv)

/-- The strict lexicographic order on ranks. -/
def RLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- The lexicographic order on ranks. -/
def RLe (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- **What a step does to the ranks**: for each node that does not hold
the turn, either it takes the turn, or its rank does not grow, and it
shrinks if the step is the one `helper` names. -/
def Progress (w : World) (a : Side × Kind) (w' : World) : Prop :=
  ∀ n, (w.node n).turn.holds = false → (w'.node n).turn.holds = true ∨
    (RLe (rank n w') (rank n w) ∧ (a = helper n (rank n w).1 → RLt (rank n w') (rank n w)))

@[simp] theorem Side.other_x : Side.other .x = .y := rfl
@[simp] theorem Side.other_y : Side.other .y = .x := rfl

@[simp] theorem World.node_x (w : World) : w.node .x = w.x := rfl
@[simp] theorem World.node_y (w : World) : w.node .y = w.y := rfl
@[simp] theorem World.inbox_x (w : World) : w.inbox .x = w.toX := rfl
@[simp] theorem World.inbox_y (w : World) : w.inbox .y = w.toY := rfl

@[simp] theorem hold_holds (us : List Update) : (hold us).holds = true := by
  cases us <;> rfl

theorem rank_swap (n : Side) (w : World) : rank n w.swap = rank n.other w := by
  cases n <;> rfl

theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

theorem helper_swap {n s : Side} {c : Nat} {k : Kind} (h : helper n c = (s, k)) :
    helper n.other c = (s.other, k) := by
  unfold helper at *
  split <;> (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [Side.other_other])

/-- `Progress` does not depend on which node is called `x`. -/
theorem Progress.swap {w w' : World} {s : Side} {k : Kind} (h : Progress w (s, k) w') :
    Progress w.swap (s.other, k) w'.swap := by
  intro n hn
  have := h n.other (by cases n <;> simpa using hn)
  rw [rank_swap, rank_swap]
  rcases this with h1 | ⟨h1, h2⟩
  · left; cases n <;> simpa using h1
  · refine Or.inr ⟨h1, fun ha => h2 ?_⟩
    have := helper_swap ha.symm
    rw [Side.other_other] at this
    exact this.symm

theorem RLe.refl (a : Nat × Nat) : RLe a a := Or.inr ⟨rfl, Nat.le_refl _⟩

theorem RLt.le {a b : Nat × Nat} (h : RLt a b) : RLe a b := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Nat.le_of_lt h2⟩

theorem RLe.trans {a b c : Nat × Nat} (h1 : RLe a b) (h2 : RLe b c) : RLe a c := by
  unfold RLe at *; omega

theorem RLe.lt_or_eq {a b : Nat × Nat} (h : RLe a b) : RLt a b ∨ a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold RLe RLt at *
  simp only [Prod.mk.injEq] at *
  omega

theorem RLt.irrefl (a : Nat × Nat) : ¬ RLt a a := by unfold RLt; omega

theorem RLt.wf : WellFounded RLt := by
  have h := (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf
  refine Subrelation.wf (fun {a b} hab => ?_) h
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases hab with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · simp only at h1 h2
    subst h1
    exact Prod.Lex.right _ h2

end PqChain.Pair
