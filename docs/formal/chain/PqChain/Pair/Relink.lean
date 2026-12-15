import PqChain.Pair.Deliver

/-!
  # Reconnection in each phase of a turn

  What each node does at `link`, in each configuration the two-node
  invariant allows: it restarts from its disk, takes the other node's
  `channel_reestablish` (rule E2), and follows the reconnection table of
  rules E3 to E7 as the ledger model's `Restored.reestablish` states it.
  Each lemma computes both nodes' results, and each says that the check
  succeeds, so `linkFail` never applies.

  | Before the cut | After `link` |
  |---|---|
  | between turns, or a turn not yet signed | the lesser node holds the turn, the other waits (rule E7) |
  | the holder has signed | the holder replays the turn's updates and its `commitment_signed` (E3); the follower waits |
  | the follower has answered | the follower resends its `revoke_and_ack` and `commitment_signed` (E5) |
  | the holder has the follower's revocation | the follower resends its `commitment_signed` (E5) |
  | the holder has finished | the holder resends its `revoke_and_ack` (E6) |
-/

namespace PqChain.Pair

open PqChannels.Ledger

/-- A node whose disk holds no turn, with both commitments `C`, at
`link` with a peer whose disk holds no turn either: the lesser node holds
the turn (rule E7). -/
theorem relink_rest (b b' : Bool) (C : Commitment) (t t' : Turn) (L : Commitment)
    (ht : (⟨b, C, C, t⟩ : Ledger).restore.turn = .atRest)
    (ht' : (⟨b', L, L, t'⟩ : Ledger).restore.turn = .atRest) (hL : L.height = C.height) :
    (⟨b, C, C, t⟩ : Ledger).exec (.reconnect (reest ⟨b', L, L, t'⟩)) =
      .ok (⟨b, C, C, if b then .holdIdle else .waitIdle false⟩, ⟨none, []⟩) := by
  have e1 : (⟨b, C, C, t⟩ : Ledger).restore = ⟨b, C, C, .atRest⟩ := by
    simp only [Ledger.restore] at ht ⊢; rw [ht]
  have e2 : (⟨b', L, L, t'⟩ : Ledger).restore = ⟨b', L, L, .atRest⟩ := by
    simp only [Ledger.restore] at ht' ⊢; rw [ht']
  have hne : (C.height == C.height - 1) = false ∨ C.height = 0 := by
    rcases Nat.eq_zero_or_pos C.height with h | h
    · exact Or.inr h
    · left; simp; omega
  simp only [Ledger.exec, reest, e1, e2]
  rcases hne with h | h
  · cases b <;> simp [Restored.channelReestablish, Restored.reestablish, Restored.pending, hL, h,
      SyncPlan.messages]
  · cases b <;> simp [Restored.channelReestablish, Restored.reestablish, Restored.pending, hL, h,
      SyncPlan.messages]

/-- The holder's disk holds no turn before it signs. -/
theorem hold_restore (b : Bool) (L : Commitment) (us : List Update) :
    (⟨b, L, L, hold us⟩ : Ledger).restore.turn = .atRest := by
  cases us <;> rfl

/-- The follower's disk holds no turn while the holder's signature is in
flight. -/
theorem fol_restore (b r : Bool) (L : Commitment) (vs : List Update) :
    (⟨b, L, L, fol vs r⟩ : Ledger).restore.turn = .atRest := by
  cases vs <;> rfl

/-- The holder has signed: at `link` it replays the turn (rule E3). -/
theorem relink_signed_holder (b r : Bool) (C : Commitment) (us vs : List Update) :
    (⟨b, C, C, .signed us (sent C us b)⟩ : Ledger).exec
        (.reconnect (reest ⟨!b, C.flip, C.flip, fol vs r⟩)) =
      .ok (⟨b, C, C, .signed us (sent C us b)⟩,
        ⟨none, us.map .update ++ [.commitSig (sent C us b).sig]⟩) := by
  have e := fol_restore (!b) r C.flip vs
  simp only [Ledger.restore] at e
  simp [Ledger.exec, reest, Ledger.restore, e, Restored.channelReestablish,
    Restored.reestablish, Restored.pending, SyncPlan.messages, sent, mkPending, next]

/-- The holder has signed: at `link` the follower waits for the replay. -/
theorem relink_signed_follower (b r : Bool) (C : Commitment) (us vs : List Update) :
    (⟨!b, C.flip, C.flip, fol vs r⟩ : Ledger).exec
        (.reconnect (reest ⟨b, C, C, .signed us (sent C us b)⟩)) =
      .ok (⟨!b, C.flip, C.flip, .waitIdle false⟩, ⟨none, []⟩) := by
  have e := fol_restore (!b) r C.flip vs
  simp only [Ledger.restore] at e
  simp [Ledger.exec, reest, Ledger.restore, e, Restored.channelReestablish,
    Restored.reestablish, Restored.pending, SyncPlan.messages, sent, mkPending, next]

/-- The follower has answered: at `link` the holder waits. -/
theorem relink_answered_holder (b : Bool) (C : Commitment) (us : List Update) :
    (⟨b, C, C, .signed us (sent C us b)⟩ : Ledger).exec
        (.reconnect (reest ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩)) =
      .ok (⟨b, C, C, .signed us (sent C us b)⟩, ⟨none, []⟩) := by
  simp [Ledger.exec, reest, Ledger.restore, Restored.channelReestablish,
    Restored.reestablish, Restored.pending, SyncPlan.messages, sent, mkPending, next]

/-- The follower has answered: at `link` it resends its revocation and its
`commitment_signed` (rule E5). -/
theorem relink_answered_follower (b : Bool) (C : Commitment) (us : List Update) :
    (⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩ : Ledger).exec
        (.reconnect (reest ⟨b, C, C, .signed us (sent C us b)⟩)) =
      .ok (⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩,
        ⟨none, [.revokeAndAck C.height, .commitSig (answer C us b).sig]⟩) := by
  simp [Ledger.exec, reest, Ledger.restore, Restored.channelReestablish,
    Restored.reestablish, Restored.pending, SyncPlan.messages, sent, answer, mkPending, next]

/-- The holder has the follower's revocation: at `link` it waits. -/
theorem relink_revoked_holder (b : Bool) (C : Commitment) (us : List Update) :
    (⟨b, C, next C us, .revoked us⟩ : Ledger).exec
        (.reconnect (reest ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩)) =
      .ok (⟨b, C, next C us, .revoked us⟩, ⟨none, []⟩) := by
  simp [Ledger.exec, reest, Ledger.restore, Restored.channelReestablish,
    Restored.reestablish, Restored.pending, SyncPlan.messages, answer, mkPending, next]

/-- The holder has the follower's revocation: at `link` the follower
resends its `commitment_signed` (rule E5). -/
theorem relink_revoked_follower (b : Bool) (C : Commitment) (us : List Update) :
    (⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩ : Ledger).exec
        (.reconnect (reest ⟨b, C, next C us, .revoked us⟩)) =
      .ok (⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩,
        ⟨none, [.commitSig (answer C us b).sig]⟩) := by
  simp [Ledger.exec, reest, Ledger.restore, Restored.channelReestablish,
    Restored.reestablish, Restored.pending, SyncPlan.messages, answer, mkPending, next]

/-- The holder has finished: at `link` it resends its revocation (rule
E6). -/
theorem relink_finished_holder (b r : Bool) (C : Commitment) (us : List Update) :
    (⟨b, next C us, next C us, .waitIdle r⟩ : Ledger).exec
        (.reconnect (reest ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩)) =
      .ok (⟨b, next C us, next C us, .waitIdle false⟩, ⟨none, [.revokeAndAck C.height]⟩) := by
  simp [Ledger.exec, reest, Ledger.restore, Restored.channelReestablish,
    Restored.reestablish, Restored.pending, SyncPlan.messages, answer, mkPending, next]

/-- The holder has finished: at `link` the follower waits for the
revocation. -/
theorem relink_finished_follower (b r : Bool) (C : Commitment) (us : List Update) :
    (⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩ : Ledger).exec
        (.reconnect (reest ⟨b, next C us, next C us, .waitIdle r⟩)) =
      .ok (⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, ⟨none, []⟩) := by
  simp [Ledger.exec, reest, Ledger.restore, Restored.channelReestablish,
    Restored.reestablish, Restored.pending, SyncPlan.messages, answer, mkPending, next]

end PqChain.Pair
