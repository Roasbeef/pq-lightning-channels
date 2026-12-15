import PqChain.Pair.Preserve

/-!
  # The turn protocol's properties between two nodes

  The properties of section 10 of `docs/spec/01-turn-protocol.md`, stated
  over every reachable world of `PqChain.Pair.World` and proved from the
  invariant `reach_inv`. They mean what the TLA+ model's invariants of the
  same names mean (`tla/TurnProtocol.tla`), with the TLA+ model's absolute
  tables read as the ledger's tables in each node's own view, so that one
  node's table is the other's `Table.flip`.

  | Spec | TLA+ | Here | Statement |
  |---|---|---|---|
  | P2 | `Agreement` | `agreement` | when both nodes rest, both current commitments are the same commitment seen from each side, and each node's view of the peer's commitment is the peer's commitment |
  | P6 | `TurnExclusive` | `one_holder` | the two nodes never hold the turn at once |
  | P8 | `HonestNeverFails` | `never_fails`, `step_never_fails` | no reachable world has failed, so no honest node rejects a message of the other or fails to reestablish |

  `views_agree_pair` holds at every moment, not only at rest: whenever the
  two nodes hold a commitment of the same owner and height, they hold the
  same commitment. `rest_heights` says that at rest all four commitments
  have one height, so a turn advances both by one.

  Unlike TLC's runs, these hold for every number of HTLCs, every number of
  turns and every number of disconnections. What the model leaves out is
  listed in `PqChain.Pair.World`; the main omission against the TLA+ model
  is that no step corrupts a signature, so P8 is the statement that an
  honest run never fails, not that only a corruption fails one.
-/

namespace PqChain.Pair

open PqChannels.Ledger

theorem Conf.failed {w : World} (h : Conf w) : w.failed = false := by
  cases h <;> rfl

theorem Inv.failed {w : World} (h : Inv w) : w.failed = false := by
  rcases h with h | h
  · exact h.failed
  · simpa using h.failed

/-- **P8: honest runs do not fail.** No reachable world has a node that
failed the channel. -/
theorem never_fails {w : World} (h : Reach w) : w.failed = false := (reach_inv h).failed

/-- **P8, step by step**: from a reachable world, no step, by either node or
by the link, fails the channel. So neither node ever rejects a message of
the other (rules U4 to U7, C2, C6 to C8, R1 to R3, N5), and neither fails
its `channel_reestablish` checks (E3 to E7). -/
theorem step_never_fails {w w' : World} {a : Side × Kind} (h : Reach w) (hs : Step w a w') :
    w'.failed = false := never_fails (.step a h hs)

@[simp] theorem fol_holds (vs : List Update) (r : Bool) : (fol vs r).holds = false := by
  cases vs <;> rfl

theorem Conf.one_holder {w : World} (h : Conf w) : ¬ (w.x.turn.holds ∧ w.y.turn.holds) := by
  cases h <;> simp only [fol_holds] <;> simp [Turn.holds]

/-- **P6: one holder.** The two nodes never hold the turn at once. -/
theorem one_holder {w : World} (h : Reach w) : ¬ (w.x.turn.holds ∧ w.y.turn.holds) := by
  rcases reach_inv h with h | h
  · exact h.one_holder
  · intro ⟨h1, h2⟩; exact h.one_holder ⟨h2, h1⟩

/-- The two nodes agree on each commitment they both hold: `x`'s current
commitment is `y`'s view of it whenever the heights match, and `y`'s
current commitment is `x`'s view of it whenever the heights match. -/
def ViewsAgree (w : World) : Prop :=
  (w.y.rem.height = w.x.loc.height → w.y.rem = w.x.loc.flip) ∧
    (w.x.rem.height = w.y.loc.height → w.x.rem = w.y.loc.flip)

theorem Conf.views {w : World} (h : Conf w) : ViewsAgree w := by
  cases h <;> simp [ViewsAgree, next]

theorem ViewsAgree.swap {w : World} (h : ViewsAgree w) : ViewsAgree w.swap := ⟨h.2, h.1⟩

/-- **The nodes agree on every commitment of the same owner and height that
they both hold**, at every moment of every run, inside a turn as well as
between turns. -/
theorem views_agree_pair {w : World} (h : Reach w) : ViewsAgree w := by
  rcases reach_inv h with h | h
  · exact h.views
  · simpa using h.views.swap

theorem Conf.agreement {w : World} (h : Conf w) (hx : w.x.turn.rests) (hy : w.y.turn.rests) :
    w.y.loc = w.x.loc.flip ∧ w.x.rem = w.y.loc.flip ∧ w.y.rem = w.x.loc.flip ∧
      w.x.loc.height = w.x.rem.height := by
  cases h with
  | signed => simp [Turn.rests] at hx
  | answered => simp [Turn.rests] at hy
  | revoked => simp [Turn.rests] at hy
  | finished => simp [Turn.rests] at hy
  | _ => simp

/-- **P2: agreement.** When both nodes are in a resting phase (`HoldIdle` or
`WaitIdle`), both current commitments are the same commitment seen from
each side, and each node's view of the peer's commitment is the peer's
current commitment. -/
theorem agreement {w : World} (h : Reach w) (hx : w.x.turn.rests) (hy : w.y.turn.rests) :
    w.y.loc = w.x.loc.flip ∧ w.x.rem = w.y.loc.flip ∧ w.y.rem = w.x.loc.flip := by
  rcases reach_inv h with h | h
  · obtain ⟨a, b, c, -⟩ := h.agreement hx hy
    exact ⟨a, b, c⟩
  · obtain ⟨a, b, c, -⟩ := h.agreement hy hx
    simp only [World.swap_x, World.swap_y] at a b c
    exact ⟨by rw [a]; simp, c, b⟩

/-- **At rest, all four commitments have one height**: a turn that ends
advances both nodes' commitments by one. -/
theorem rest_heights {w : World} (h : Reach w) (hx : w.x.turn.rests) (hy : w.y.turn.rests) :
    w.x.loc.height = w.x.rem.height ∧ w.y.loc.height = w.x.loc.height ∧
      w.y.rem.height = w.x.loc.height := by
  obtain ⟨a, b, c⟩ := agreement h hx hy
  refine ⟨?_, by rw [a]; rfl, by rw [c]; rfl⟩
  rw [b, a]; rfl

end PqChain.Pair
