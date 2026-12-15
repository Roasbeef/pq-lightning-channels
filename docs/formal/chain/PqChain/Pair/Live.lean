import PqChain.Pair.Enable

/-!
  # Liveness: a node that wants the turn gets it (P7)

  A behaviour is an infinite run of the two-node world from a reachable
  world: at each instant either nothing happens or one step is taken.
  `Fair` is the fairness hypothesis, named and stated once. Under it,
  `liveness` proves that the node `n` holds the turn at some instant after
  any instant, so it holds the turn infinitely often.

  `Fair` asks for five things, each the weak fairness of a step or a bound
  on the adversary:

  * each node eventually receives a message that stays in flight to it
    while the connection is up;
  * a holder that is building a turn eventually signs it;
  * node `n` wants the turn: when it may request the turn and keeps being
    able to, it eventually does;
  * a connection that stays down eventually comes back;
  * the connection is cut, or a node crashes, only finitely often.

  The TLA+ model's `TurnLiveness` (`tla/README.md`) states `wants[n] ~>
  Holder(n) ∨ failed`, with each node's protocol process (receive, sign,
  send `update_noop` when it wants the turn) and the reconnection weakly
  fair, the user not fair, and at most `MaxFaults` cuts and crashes; TLC
  checks it with one HTLC per node. `Fair` is stronger in two ways: it
  asks for weak fairness of each step separately (receive, sign) rather
  than of each node's whole protocol process, and node `n` wants the turn
  for the whole behaviour, where TLA+'s `wants` is set once by an unfair
  user step. The bound on faults is replaced by "finitely many". The
  conclusion is that `n` holds the turn infinitely often; `failed` is
  dropped, since `never_fails` proves that an honest run never fails and
  this model has no corruption. `Fair` can be met, for example by a
  scheduler that takes the enabled steps in turn and never cuts, but no
  such behaviour is built in Lean. A holder that
  never stops adding updates is not ruled out by `Fair` and does not stop
  the argument: its pending `sign` stays enabled, and weak fairness of
  `sign` ends the turn. The fairness of `n`'s own request is what "wants
  the turn" means here; a node that never asks is not owed a turn.

  The proof is a ranking argument. After the last disconnection the
  connection comes back and stays up. From then on, while `n` does not
  hold the turn, no step raises `rank n` (`progress`), so the rank becomes
  constant; the step `helper` names is then enabled at every instant
  (`helper_enabled`), so fairness makes it happen, and it lowers the rank,
  a contradiction.
-/

namespace PqChain.Pair

open PqChannels.Ledger

/-- **A behaviour**: an infinite run of the world from a reachable world.
At instant `i`, `act i` is the step taken, or `none` when nothing happens. -/
structure Behaviour where
  /-- The world at each instant. -/
  w : Nat → World
  /-- The step taken at each instant. -/
  act : Nat → Option (Side × Kind)
  /-- The run starts in a reachable world. -/
  start : Reach (w 0)
  /-- Each instant stutters or takes the step it names. -/
  next : ∀ i, (act i = none ∧ w (i + 1) = w i) ∨ ∃ a, act i = some a ∧ Step (w i) a (w (i + 1))

/-- **Weak fairness of a step**: if it stays enabled from some instant on,
it is taken at some later instant. -/
def WeakFair (σ : Behaviour) (a : Side × Kind) : Prop :=
  ∀ i, (∀ j ≥ i, Enabled a (σ.w j)) → ∃ j ≥ i, σ.act j = some a

/-- **The fairness hypothesis of liveness**, for the node `n` that wants
the turn. -/
structure Fair (σ : Behaviour) (n : Side) : Prop where
  /-- Each node eventually receives a message that stays deliverable. -/
  recv : ∀ s, WeakFair σ (s, .recv)
  /-- A holder that can sign eventually does. -/
  sign : ∀ s, WeakFair σ (s, .cmd .sign)
  /-- Node `n` wants the turn: it requests it while it can. -/
  request : WeakFair σ (n, .cmd .requestTurn)
  /-- A connection that stays down eventually comes back. -/
  link : WeakFair σ (.x, .link)
  /-- The connection is cut only finitely often. -/
  cuts : ∃ N, ∀ i ≥ N, ∀ s, σ.act i ≠ some (s, .cut)

/-! ## Facts about single steps -/

/-- Every world of a behaviour is reachable. -/
theorem Behaviour.reach (σ : Behaviour) : ∀ i, Reach (σ.w i) := by
  intro i
  induction i with
  | zero => exact σ.start
  | succ i ih =>
    rcases σ.next i with ⟨-, he⟩ | ⟨a, -, hs⟩
    · rw [he]; exact ih
    · exact Reach.step a ih hs

/-- A step other than a cut keeps the connection up. -/
theorem step_up {w w' : World} {a : Side × Kind} (hs : Step w a w') (hup : w.up = true)
    (hk : a.2 ≠ .cut) : w'.up = true := by
  have key : ∀ {v v' : World} {k : Kind}, XStep v k v' → v.up = true → k ≠ .cut →
      v'.up = true := by
    intro v v' k h hu hk
    cases h with
    | cmd => exact hu
    | recv => exact hu
    | reject => exact hu
    | cut => exact (hk rfl).elim
    | link _ _ _ _ hdown => cases hu.symm.trans hdown
    | linkFail hdown => cases hu.symm.trans hdown
  obtain ⟨side, k⟩ := a
  cases side with
  | x => exact key hs hup hk
  | y => exact key (v := w.swap) (v' := w'.swap) hs hup hk

/-- A connection that is down can come back: both nodes reestablish, or
one cannot and the channel fails. -/
theorem link_enabled {w : World} (hdown : w.up = false) (hok : w.failed = false) :
    ∃ w', XStep w .link w' := by
  by_cases hx : ∃ p, w.x.exec (.reconnect (reest w.y)) = .ok p
  · by_cases hy : ∃ p, w.y.exec (.reconnect (reest w.x)) = .ok p
    · obtain ⟨⟨lx, sx⟩, hx⟩ := hx
      obtain ⟨⟨ly, sy⟩, hy⟩ := hy
      exact ⟨_, XStep.link w lx ly sx sy hdown hok hx hy⟩
    · exact ⟨_, XStep.linkFail w hdown hok (Or.inr fun p hp => hy ⟨p, hp⟩)⟩
  · exact ⟨_, XStep.linkFail w hdown hok (Or.inl fun p hp => hx ⟨p, hp⟩)⟩

/-- A reconnection that does not fail the channel brings the connection
up. -/
theorem link_up {w w' : World} (hs : XStep w .link w') (hok : w'.failed = false) :
    w'.up = true := by
  cases hs with
  | link => rfl
  | linkFail => cases hok

/-- Each helper step is one that `Fair` makes weakly fair. -/
theorem Fair.helper {σ : Behaviour} {n : Side} (hf : Fair σ n) (c : Nat) :
    WeakFair σ (helper n c) := by
  unfold PqChain.Pair.helper
  split
  · exact hf.request
  · exact hf.sign _
  · exact hf.recv _
  · exact hf.recv _
  · exact hf.recv _
  · exact hf.recv _

/-! ## The connection comes back and stays up -/

theorem Behaviour.eventually_up {σ : Behaviour} {n : Side} (hf : Fair σ n) (i : Nat) :
    ∃ j ≥ i, (σ.w j).up = true := by
  apply Classical.byContradiction
  intro h
  have hd : ∀ j ≥ i, (σ.w j).up = false := fun j hj => by
    cases hu : (σ.w j).up
    · rfl
    · exact (h ⟨j, hj, hu⟩).elim
  obtain ⟨j, hj, ha⟩ := hf.link i fun j hj =>
    Enabled.x (link_enabled (hd j hj) (never_fails (σ.reach j)))
  rcases σ.next j with ⟨hn, -⟩ | ⟨a, ha', hs⟩
  · rw [ha] at hn; cases hn
  · rw [ha] at ha'
    cases ha'
    have hu := link_up (w := σ.w j) hs (never_fails (σ.reach (j + 1)))
    rw [hd (j + 1) (by omega)] at hu
    cases hu

/-! ## Liveness -/

/-- **Liveness (P7)**: under `Fair`, node `n` holds the turn at some
instant after any instant. -/
theorem liveness {σ : Behaviour} {n : Side} (hf : Fair σ n) (i : Nat) :
    ∃ j ≥ i, ((σ.w j).node n).turn.holds = true := by
  obtain ⟨N, hN⟩ := hf.cuts
  obtain ⟨M, hM, hupM⟩ := σ.eventually_up hf (max i N)
  -- After `M` the connection stays up.
  have hupd : ∀ d, (σ.w (M + d)).up = true := by
    intro d
    induction d with
    | zero => exact hupM
    | succ d ih =>
      rcases σ.next (M + d) with ⟨-, he⟩ | ⟨a, ha, hs⟩
      · rw [← Nat.add_assoc, he]; exact ih
      · refine step_up hs ih fun hk => ?_
        obtain ⟨s, k⟩ := a
        simp only at hk
        subst hk
        exact hN (M + d) (by omega) s ha
  have hup : ∀ j ≥ M, (σ.w j).up = true := fun j hj => by
    have := hupd (j - M)
    rwa [Nat.add_sub_cancel' hj] at this
  apply Classical.byContradiction
  intro hex
  have hno : ∀ j ≥ M, ((σ.w j).node n).turn.holds = false := fun j hj => by
    cases hh : ((σ.w j).node n).turn.holds
    · rfl
    · exact (hex ⟨j, by omega, hh⟩).elim
  -- After `M` no step raises the rank, and the helper step lowers it.
  have hstep : ∀ j ≥ M, RLe (rank n (σ.w (j + 1))) (rank n (σ.w j)) ∧
      (σ.act j = some (helper n (rank n (σ.w j)).1) →
        RLt (rank n (σ.w (j + 1))) (rank n (σ.w j))) := by
    intro j hj
    rcases σ.next j with ⟨ha, he⟩ | ⟨a, ha, hs⟩
    · rw [he]
      exact ⟨RLe.refl _, fun h => by rw [ha] at h; cases h⟩
    · have hk : a.2 ≠ .cut := by
        obtain ⟨s, k⟩ := a
        intro hk
        simp only at hk
        subst hk
        exact hN j (by omega) s ha
      rcases progress (reach_inv (σ.reach j)) (hup j hj) hs hk n (hno j hj) with h | ⟨h1, h2⟩
      · rw [hno (j + 1) (by omega)] at h; cases h
      · refine ⟨h1, fun h => h2 ?_⟩
        rw [ha] at h
        exact Option.some.inj h
  have hmono : ∀ j ≥ M, ∀ d, RLe (rank n (σ.w (j + d))) (rank n (σ.w j)) := by
    intro j hj d
    induction d with
    | zero => exact RLe.refl _
    | succ d ih => exact RLe.trans (hstep (j + d) (by omega)).1 ih
  -- The rank becomes constant.
  have hconst : ∀ r, ∀ j ≥ M, rank n (σ.w j) = r →
      ∃ K ≥ j, ∀ j' ≥ K, rank n (σ.w j') = rank n (σ.w K) := by
    intro r
    induction r using RLt.wf.induction with
    | _ r ih =>
      intro j hj hr
      by_cases hall : ∀ j' ≥ j, rank n (σ.w j') = r
      · exact ⟨j, Nat.le_refl _, fun j' hj' => by rw [hall j' hj', hr]⟩
      · have : ∃ j' ≥ j, rank n (σ.w j') ≠ r :=
          Classical.byContradiction fun hne =>
            hall fun j' hj' => Classical.byContradiction fun h => hne ⟨j', hj', h⟩
        obtain ⟨j', hj', hne⟩ := this
        have hle := hmono j hj (j' - j)
        rw [Nat.add_sub_cancel' hj', hr] at hle
        rcases hle.lt_or_eq with hlt | heq
        · obtain ⟨K, hK, hK'⟩ := ih _ hlt j' (by omega) rfl
          exact ⟨K, by omega, hK'⟩
        · exact (hne heq).elim
  obtain ⟨K, hK, hK'⟩ := hconst _ M (Nat.le_refl _) rfl
  -- The helper step of the constant rank stays enabled, so it is taken.
  obtain ⟨j, hj, ha⟩ := hf.helper (rank n (σ.w K)).1 K fun j hj => by
    have h := helper_enabled (reach_inv (σ.reach j)) (hup j (by omega)) n (hno j (by omega))
    rwa [hK' j hj] at h
  have hlt := (hstep j (by omega)).2 (by rw [hK' j hj]; exact ha)
  rw [hK' j hj, hK' (j + 1) (by omega)] at hlt
  exact RLt.irrefl _ hlt

end PqChain.Pair
