import PqChain.Pair.Relink

/-!
  # Every reachable world, by its shape

  `Conf w` lists the configurations of two nodes and their queues that a
  new channel can reach, with `x` as the node whose turn it is (or whose
  turn just ended). `Inv w` is `Conf w` or `Conf w.swap`. The theorem
  `reach_inv` proves `Inv` of every reachable world: it holds of a new
  channel, and every step keeps it.

  The six shapes, in the order a turn goes through them. `b` is the
  holder's `lesser` flag, `C` its current commitment, `us` the turn's
  updates, split into those the follower has (`vs`) and those in flight
  (`rest`), and `r` a node's request flag.

  | Shape | Holder `x` | Follower `y` | In flight to `y` | In flight to `x` |
  |---|---|---|---|---|
  | `building` | `HoldIdle` or `Building us` | `WaitIdle r` or `Following vs` | the updates `rest` | nothing, or the follower's `update_noop` |
  | `yielding` | `WaitIdle r` | `WaitIdle true` | `yield`, and the old holder's `update_noop` if `r` | nothing |
  | `signed` | `Signed us` | `WaitIdle r` or `Following vs` | the updates `rest`, then `commitment_signed` | nothing, or `update_noop` |
  | `answered` | `Signed us` | `Answered` | nothing | `update_noop` perhaps, then `revoke_and_ack` and `commitment_signed` |
  | `revoked` | `Revoked us` | `Answered` | nothing | `commitment_signed` |
  | `finished` | `WaitIdle r` | `Answered` | `revoke_and_ack`, and `update_noop` if `r` | nothing |

  In every shape the channel has not failed. While the connection is down
  both queues are empty and the ledgers keep the shape they had. The
  turn's updates satisfy the ledger's check on the holder's table
  (`Valid`), and a node's `update_noop` is in flight only while its
  request is outstanding.

  These are the states inside a turn. `PqChain.Flow.Machine`'s `update`
  step stands for a whole turn, from `building` with no update to the next
  `building` with the nodes' roles exchanged; here each of the turn's
  messages is a step, and every configuration between them is a state.
-/

namespace PqChain.Pair

open PqChannels.Ledger

/-- The follower's `update_noop` in flight to the holder: at most one, only
while its request is outstanding, and always while a request is
outstanding and the holder has not started a turn, since an idle holder
answers it. -/
def NoopQ (vs us : List Update) (r : Bool) (q : List Msg) : Prop :=
  (q = [] ∨ q = [.noop]) ∧ (q = [.noop] → vs = [] → r = true) ∧
    (r = true → us = [] → q = [.noop])

/-- The queues of a world whose connection is down. -/
def Down (up : Bool) (tx ty : List Msg) : Prop := up = false ∧ tx = [] ∧ ty = []

/-- **The configurations a new channel reaches**, with `x` as the holder. -/
inductive Conf : World → Prop
  /-- The holder builds its turn. -/
  | building (b : Bool) (C : Commitment) (vs rest : List Update) (r : Bool)
      (tx ty : List Msg) (up : Bool) (hv : Valid .local C.table (vs ++ rest))
      (hq : Down up tx ty ∨ up = true ∧ ty = rest.map .update ∧ NoopQ vs (vs ++ rest) r tx) :
      Conf ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, up, false⟩
  /-- The holder has yielded an idle turn. -/
  | yielding (b : Bool) (C : Commitment) (r : Bool) (tx ty : List Msg) (up : Bool)
      (hq : Down up tx ty ∨ up = true ∧ tx = [] ∧ ty = .yield :: (if r then [.noop] else [])) :
      Conf ⟨⟨b, C, C, .waitIdle r⟩, ⟨!b, C.flip, C.flip, .waitIdle true⟩, tx, ty, up, false⟩
  /-- The holder has signed. -/
  | signed (b : Bool) (C : Commitment) (vs rest : List Update) (r : Bool)
      (tx ty : List Msg) (up : Bool) (hne : vs ++ rest ≠ [])
      (hv : Valid .local C.table (vs ++ rest))
      (hq : Down up tx ty ∨ up = true ∧
        ty = rest.map .update ++ [.commitSig (sent C (vs ++ rest) b).sig] ∧
        NoopQ vs (vs ++ rest) r tx) :
      Conf ⟨⟨b, C, C, .signed (vs ++ rest) (sent C (vs ++ rest) b)⟩,
        ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, up, false⟩
  /-- The follower has revoked and answered. -/
  | answered (b : Bool) (C : Commitment) (us : List Update) (tx ty : List Msg) (up : Bool)
      (hq : Down up tx ty ∨ up = true ∧ ty = [] ∧
        (tx = [.revokeAndAck C.height, .commitSig (answer C us b).sig] ∨
          tx = [.noop, .revokeAndAck C.height, .commitSig (answer C us b).sig])) :
      Conf ⟨⟨b, C, C, .signed us (sent C us b)⟩,
        ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩
  /-- The holder has the follower's revocation. -/
  | revoked (b : Bool) (C : Commitment) (us : List Update) (tx ty : List Msg) (up : Bool)
      (hq : Down up tx ty ∨ up = true ∧ ty = [] ∧ tx = [.commitSig (answer C us b).sig]) :
      Conf ⟨⟨b, C, next C us, .revoked us⟩,
        ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩
  /-- The holder has accepted the answer and revoked: its turn is over. -/
  | finished (b : Bool) (C : Commitment) (us : List Update) (r : Bool) (tx ty : List Msg)
      (up : Bool)
      (hq : Down up tx ty ∨ up = true ∧ tx = [] ∧
        ty = .revokeAndAck C.height :: (if r then [.noop] else [])) :
      Conf ⟨⟨b, next C us, next C us, .waitIdle r⟩,
        ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩

/-- **The invariant**: a configuration of `Conf`, with either node as the
holder. -/
def Inv (w : World) : Prop := Conf w ∨ Conf w.swap

theorem Inv.swap {w : World} (h : Inv w) : Inv w.swap := by
  rcases h with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-! ## Building a configuration from its fields -/

theorem Conf.building' {w : World} (b : Bool) (C : Commitment) (vs rest : List Update)
    (r : Bool) (hx : w.x = ⟨b, C, C, hold (vs ++ rest)⟩)
    (hy : w.y = ⟨!b, C.flip, C.flip, fol vs r⟩) (hf : w.failed = false)
    (hv : Valid .local C.table (vs ++ rest))
    (hq : Down w.up w.toX w.toY ∨
      w.up = true ∧ w.toY = rest.map .update ∧ NoopQ vs (vs ++ rest) r w.toX) : Conf w := by
  obtain ⟨x, y, tx, ty, up, f⟩ := w
  simp only at hx hy hf hq
  subst hx hy hf
  exact Conf.building b C vs rest r tx ty up hv hq

theorem Conf.signed' {w : World} (b : Bool) (C : Commitment) (vs rest : List Update)
    (r : Bool) (hx : w.x = ⟨b, C, C, .signed (vs ++ rest) (sent C (vs ++ rest) b)⟩)
    (hy : w.y = ⟨!b, C.flip, C.flip, fol vs r⟩) (hf : w.failed = false)
    (hne : vs ++ rest ≠ []) (hv : Valid .local C.table (vs ++ rest))
    (hq : Down w.up w.toX w.toY ∨ w.up = true ∧
      w.toY = rest.map .update ++ [.commitSig (sent C (vs ++ rest) b).sig] ∧
      NoopQ vs (vs ++ rest) r w.toX) : Conf w := by
  obtain ⟨x, y, tx, ty, up, f⟩ := w
  simp only at hx hy hf hq
  subst hx hy hf
  exact Conf.signed b C vs rest r tx ty up hne hv hq

theorem Conf.yielding' {w : World} (b : Bool) (C : Commitment) (r : Bool)
    (hx : w.x = ⟨b, C, C, .waitIdle r⟩) (hy : w.y = ⟨!b, C.flip, C.flip, .waitIdle true⟩)
    (hf : w.failed = false)
    (hq : Down w.up w.toX w.toY ∨ w.up = true ∧ w.toX = [] ∧
      w.toY = .yield :: (if r then [.noop] else [])) : Conf w := by
  obtain ⟨x, y, tx, ty, up, f⟩ := w
  simp only at hx hy hf hq
  subst hx hy hf
  exact Conf.yielding b C r tx ty up hq

theorem Conf.answered' {w : World} (b : Bool) (C : Commitment) (us : List Update)
    (hx : w.x = ⟨b, C, C, .signed us (sent C us b)⟩)
    (hy : w.y = ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩)
    (hf : w.failed = false)
    (hq : Down w.up w.toX w.toY ∨ w.up = true ∧ w.toY = [] ∧
      (w.toX = [.revokeAndAck C.height, .commitSig (answer C us b).sig] ∨
        w.toX = [.noop, .revokeAndAck C.height, .commitSig (answer C us b).sig])) : Conf w := by
  obtain ⟨x, y, tx, ty, up, f⟩ := w
  simp only at hx hy hf hq
  subst hx hy hf
  exact Conf.answered b C us tx ty up hq

theorem Conf.revoked' {w : World} (b : Bool) (C : Commitment) (us : List Update)
    (hx : w.x = ⟨b, C, next C us, .revoked us⟩)
    (hy : w.y = ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩)
    (hf : w.failed = false)
    (hq : Down w.up w.toX w.toY ∨ w.up = true ∧ w.toY = [] ∧
      w.toX = [.commitSig (answer C us b).sig]) : Conf w := by
  obtain ⟨x, y, tx, ty, up, f⟩ := w
  simp only at hx hy hf hq
  subst hx hy hf
  exact Conf.revoked b C us tx ty up hq

theorem Conf.finished' {w : World} (b : Bool) (C : Commitment) (us : List Update) (r : Bool)
    (hx : w.x = ⟨b, next C us, next C us, .waitIdle r⟩)
    (hy : w.y = ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩)
    (hf : w.failed = false)
    (hq : Down w.up w.toX w.toY ∨ w.up = true ∧ w.toX = [] ∧
      w.toY = .revokeAndAck C.height :: (if r then [.noop] else [])) : Conf w := by
  obtain ⟨x, y, tx, ty, up, f⟩ := w
  simp only at hx hy hf hq
  subst hx hy hf
  exact Conf.finished b C us r tx ty up hq

/-- A world in which `x` has just taken an idle turn, with `y`'s request
flag `r` and `y`'s `update_noop` in flight when `r` is set. -/
theorem Conf.idle {w : World} (b : Bool) (C : Commitment) (r : Bool)
    (hx : w.x = ⟨b, C, C, .holdIdle⟩) (hy : w.y = ⟨!b, C.flip, C.flip, .waitIdle r⟩)
    (hf : w.failed = false) (hup : w.up = true) (hty : w.toY = [])
    (htx : w.toX = if r then [.noop] else []) : Conf w := by
  refine Conf.building' b C [] [] r hx hy hf .nil (Or.inr ⟨hup, hty, ?_, ?_, ?_⟩)
  · cases r <;> simp [htx]
  · intro h _; cases r <;> simp_all
  · intro h _; simp_all

/-! ## Local commands of the holder and of the follower -/

theorem hold_eq {us us' : List Update}
    (h : hold us = .holdIdle ∧ us' = [] ∨ hold us = .building us') : us' = us := by
  cases us with
  | nil => rcases h with ⟨-, rfl⟩ | h <;> first | rfl | cases h
  | cons u us => rcases h with ⟨h, -⟩ | h <;> cases h; rfl

/-- The only command a follower can run is a request for the turn. -/
theorem cmd_follower {l l' : Ledger} {s : PqChannels.Ledger.Step} (c : Cmd)
    (h : l.exec c.op = .ok (l', s)) (hn : ∀ us, l.turn ≠ .holdIdle ∧ l.turn ≠ .building us) :
    l.turn = .waitIdle false ∧ l' = { l with turn := .waitIdle true } ∧ s.send = [.noop] := by
  rcases cmd_cases c h with ⟨us, u, ht, -⟩ | ⟨us, ht, -⟩ | h
  · rcases ht with ⟨ht, -⟩ | ht
    · exact absurd ht (hn []).1
    · exact absurd ht (hn us).2
  · exact absurd ht (hn us).2
  · exact h

/-- The only command the holder can run once it has signed is none. -/
theorem cmd_none {l l' : Ledger} {s : PqChannels.Ledger.Step} (c : Cmd)
    (h : l.exec c.op = .ok (l', s))
    (hn : ∀ us, l.turn ≠ .holdIdle ∧ l.turn ≠ .building us ∧ l.turn ≠ .waitIdle false) :
    False := by
  have := cmd_follower c h (fun us => ⟨(hn us).1, (hn us).2.1⟩)
  exact (hn []).2.2 this.1

end PqChain.Pair
