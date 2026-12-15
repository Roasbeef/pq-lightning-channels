import PqChain.Pair.Advance

/-!
  # Progress of every step, and the helper step always enabled

  `progress` gathers the lemmas of `PqChain.Pair.Advance` into one: in a
  reachable world whose connection is up, every step but a disconnection
  makes `Progress`. `helper_enabled` proves that in such a world the step
  `helper` names for a node that does not hold the turn can be taken.
  Together they are the two facts the liveness argument of
  `PqChain.Pair.Live` needs about single steps.
-/

namespace PqChain.Pair

open PqChannels.Ledger

/-! ## Every step but a disconnection makes progress -/

theorem conf_prog_x {w w' : World} {k : Kind} (hc : Conf w) (hup : w.up = true)
    (hs : XStep w k w') (hk : k ≠ .cut) : Progress w (.x, k) w' := by
  cases hc with
  | building b C vs rest r tx ty up hv hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact building_prog_x hq hs hk
  | yielding b C r tx ty up hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact yielding_prog_x hq hs hk
  | signed b C vs rest r tx ty up hne hv hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact signed_prog_x hne hq hs hk
  | answered b C us tx ty up hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact answered_prog_x hq hs hk
  | revoked b C us tx ty up hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact revoked_prog_x hq hs hk
  | finished b C us r tx ty up hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact finished_prog_x hq hs hk

theorem conf_prog_y {w w' : World} {k : Kind} (hc : Conf w) (hup : w.up = true)
    (hs : XStep w.swap k w') (hk : k ≠ .cut) : Progress w (.y, k) w'.swap := by
  cases hc with
  | building b C vs rest r tx ty up hv hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact building_prog_y hv hq hs hk
  | yielding b C r tx ty up hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact yielding_prog_y hq hs hk
  | signed b C vs rest r tx ty up hne hv hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact signed_prog_y hne hv hq hs hk
  | answered b C us tx ty up hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact answered_prog_y hq hs hk
  | revoked b C us tx ty up hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact revoked_prog_y hq hs hk
  | finished b C us r tx ty up hq =>
    rcases hq with hd | ⟨-, hq⟩
    · exact (up_of_down hd hup).elim
    · subst hup; exact finished_prog_y hq hs hk

/-- **Every step but a disconnection makes progress**, in any world of the
invariant whose connection is up. -/
theorem progress {w w' : World} {a : Side × Kind} (hi : Inv w) (hup : w.up = true)
    (hs : Step w a w') (hk : a.2 ≠ .cut) : Progress w a w' := by
  obtain ⟨side, k⟩ := a
  cases side with
  | x =>
    have hs : XStep w k w' := hs
    rcases hi with hc | hc
    · exact conf_prog_x hc hup hs hk
    · have hs' : XStep w.swap.swap k w' := by simpa using hs
      simpa using (conf_prog_y hc hup hs' hk).swap
  | y =>
    have hs : XStep w.swap k w'.swap := hs
    rcases hi with hc | hc
    · simpa using conf_prog_y hc hup hs hk
    · simpa using (conf_prog_x hc hup hs hk).swap

/-! ## The helper step is enabled -/

/-- A step can be taken. -/
def Enabled (a : Side × Kind) (w : World) : Prop := ∃ w', Step w a w'

theorem Enabled.x {w : World} {k : Kind} (h : ∃ w', XStep w k w') : Enabled (.x, k) w := h

theorem Enabled.y {w : World} {k : Kind} (h : ∃ w', XStep w.swap k w') : Enabled (.y, k) w := by
  obtain ⟨w', h⟩ := h
  refine ⟨w'.swap, ?_⟩
  show XStep w.swap k w'.swap.swap
  rw [World.swap_swap]
  exact h

/-- Whether a step can be taken does not depend on which node is called
`x`. -/
theorem Enabled.swap {w : World} {s : Side} {k : Kind} (h : Enabled (s, k) w.swap) :
    Enabled (s.other, k) w := by
  obtain ⟨w', h⟩ := h
  cases s with
  | x => exact Enabled.y ⟨w', h⟩
  | y =>
    have h : XStep w k w'.swap := by simpa [Step] using h
    exact Enabled.x ⟨_, h⟩

/-- A node with a message in flight to it can receive it: it accepts it or
rejects it. -/
theorem recv_enabled {w : World} (hup : w.up = true) (hok : w.failed = false)
    (hne : w.toX ≠ []) : ∃ w', XStep w .recv w' := by
  obtain ⟨m, rest, hq⟩ : ∃ m rest, w.toX = m :: rest := by
    cases h : w.toX with
    | nil => exact (hne h).elim
    | cons m rest => exact ⟨m, rest, rfl⟩
  cases he : w.x.exec (.receive m) with
  | error e => exact ⟨_, XStep.reject w m rest e hup hok hq he⟩
  | ok p =>
    obtain ⟨l, s⟩ := p
    exact ⟨_, XStep.recv w m rest l s hup hok hq he⟩

theorem cmd_enabled {w : World} {c : Cmd} (hup : w.up = true) (hok : w.failed = false)
    (h : ∃ p, w.x.exec c.op = .ok p) : ∃ w', XStep w (.cmd c) w' := by
  obtain ⟨⟨l, s⟩, h⟩ := h
  exact ⟨_, XStep.cmd w c l s hup hok h⟩

/-- A holder that is building its turn can sign it. -/
theorem sign_enabled {w : World} (hup : w.up = true) (hok : w.failed = false)
    {us : List Update} (ht : w.x.turn = .building us) : ∃ w', XStep w (.cmd .sign) w' :=
  cmd_enabled hup hok (by simp only [Cmd.op, Ledger.exec, Ledger.sign, ht]; exact ⟨_, rfl⟩)

/-- A follower with no request outstanding can request the turn. -/
theorem request_enabled {w : World} (hup : w.up = true) (hok : w.failed = false)
    (ht : w.x.turn = .waitIdle false) : ∃ w', XStep w (.cmd .requestTurn) w' :=
  cmd_enabled hup hok (by
    simp only [Cmd.op, Ledger.exec, Ledger.requestTurn, ht]; exact ⟨_, rfl⟩)

theorem conf_enabled {w : World} (hc : Conf w) (hup : w.up = true) (n : Side)
    (hn : (w.node n).turn.holds = false) : Enabled (helper n (rank n w).1) w := by
  cases hc with
  | building b C vs rest r tx ty up hv hq =>
    rcases hq with hd | ⟨-, hty, hnq⟩
    · exact (up_of_down hd hup).elim
    subst hup
    cases n with
    | x => simp at hn
    | y =>
      rw [rank_building]
      by_cases he : vs ++ rest = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he
        cases r
        · exact Enabled.y (request_enabled rfl rfl rfl)
        · have htx : tx = [.noop] := hnq.2.2 rfl rfl
          subst htx
          exact Enabled.x (recv_enabled rfl rfl (by simp))
      · simp only [he, ↓reduceIte]
        exact Enabled.x (sign_enabled rfl rfl (hold_ne _ he))
  | yielding b C r tx ty up hq =>
    rcases hq with hd | ⟨-, rfl, rfl⟩
    · exact (up_of_down hd hup).elim
    subst hup
    cases n with
    | x => exact Enabled.y (recv_enabled rfl rfl (by simp))
    | y => exact Enabled.y (recv_enabled rfl rfl (by simp))
  | signed b C vs rest r tx ty up hne hv hq =>
    rcases hq with hd | ⟨-, rfl, -⟩
    · exact (up_of_down hd hup).elim
    subst hup
    cases n with
    | x => simp [Turn.holds] at hn
    | y =>
      rw [rank_signed]
      exact Enabled.y (recv_enabled rfl rfl (by simp))
  | answered b C us tx ty up hq =>
    rcases hq with hd | ⟨-, rfl, htx⟩
    · exact (up_of_down hd hup).elim
    subst hup
    cases n with
    | x => simp [Turn.holds] at hn
    | y =>
      rw [rank_answered]
      exact Enabled.x (recv_enabled rfl rfl (by rcases htx with rfl | rfl <;> simp))
  | revoked b C us tx ty up hq =>
    rcases hq with hd | ⟨-, rfl, rfl⟩
    · exact (up_of_down hd hup).elim
    subst hup
    cases n with
    | x => simp [Turn.holds] at hn
    | y =>
      rw [rank_revoked]
      exact Enabled.x (recv_enabled rfl rfl (by simp))
  | finished b C us r tx ty up hq =>
    rcases hq with hd | ⟨-, rfl, rfl⟩
    · exact (up_of_down hd hup).elim
    subst hup
    cases n with
    | x =>
      rw [rank_finished_x]
      exact Enabled.y (recv_enabled rfl rfl (by simp))
    | y =>
      rw [rank_finished_y]
      exact Enabled.y (recv_enabled rfl rfl (by simp))

/-- **The helper step is enabled**: in a world of the invariant whose
connection is up, the step `helper` names for a node that does not hold
the turn can be taken. -/
theorem helper_enabled {w : World} (hi : Inv w) (hup : w.up = true) (n : Side)
    (hn : (w.node n).turn.holds = false) : Enabled (helper n (rank n w).1) w := by
  rcases hi with hc | hc
  · exact conf_enabled hc hup n hn
  · have h := conf_enabled hc hup n.other (by cases n <;> simpa using hn)
    rw [rank_swap, Side.other_other] at h
    have e := helper_swap (n := n) (c := (rank n w).1) (s := (helper n (rank n w).1).1)
      (k := (helper n (rank n w).1).2) rfl
    rw [e] at h
    have := Enabled.swap h
    rwa [Side.other_other] at this

end PqChain.Pair
