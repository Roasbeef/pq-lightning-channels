import PqChain.Pair.Live

/-!
  # Every removal a node sends has the hash lock kind

  The ledger's `Update` carries a lock kind on every update, but only an
  add's lock kind means anything: `Table.apply1` keeps an entry's lock kind
  when it is removed, and `Ledger.remove` always writes `.hash`. On the
  wire, BOLT 2's `update_fulfill_htlc` and `update_fail_htlc` carry no lock
  kind. A codec can therefore give back exactly the update the sender had
  only if that update is `Normal`: an add, or a removal with lock kind
  `.hash`.

  `reach_normal` proves that every update in every reachable world is
  normal: in the nodes' turns and in flight. A node's own commands make
  normal updates, a received update is appended as it came, and a
  restart replays the updates it had.
-/

namespace PqChannels.Ledger

/-- An add, or a removal with lock kind `.hash`. -/
def Update.Normal (u : Update) : Prop := u.kind = .add ∨ u.lock = .hash

/-- Every update in a list is normal. -/
def Updates.Normal (us : List Update) : Prop := ∀ u ∈ us, u.Normal

/-- A message whose update, if it has one, is normal. -/
def Msg.Normal : Msg → Prop
  | .update u => u.Normal
  | _ => True

/-- A phase whose updates are normal. -/
def Turn.Normal : Turn → Prop
  | .building us => Updates.Normal us
  | .signed us _ => Updates.Normal us
  | .revoked us => Updates.Normal us
  | .following us => Updates.Normal us
  | _ => True

/-- A persisted phase whose updates are normal. -/
def Persisted.Normal : Persisted → Prop
  | .holderSigned us _ => Updates.Normal us
  | .holderRevoked us => Updates.Normal us
  | _ => True

/-- An input whose message, if it has one, is normal. -/
def Op.Normal : Op → Prop
  | .receive m => m.Normal
  | _ => True

end PqChannels.Ledger

namespace PqChain.Pair

open PqChannels.Ledger

/-- **The invariant**: the updates of both nodes' turns, and every message
in flight, are normal. -/
def World.Normal (w : World) : Prop :=
  w.x.turn.Normal ∧ w.y.turn.Normal ∧ (∀ m ∈ w.toX, m.Normal) ∧ ∀ m ∈ w.toY, m.Normal

theorem _root_.PqChannels.Ledger.Updates.Normal.append {us vs : List Update} (h : Updates.Normal us)
    (h' : Updates.Normal vs) : Updates.Normal (us ++ vs) := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact h u hu
  · exact h' u hu

theorem _root_.PqChannels.Ledger.Updates.Normal.single {u : Update} (h : u.Normal) : Updates.Normal [u] := by
  intro v hv
  rw [List.mem_singleton.1 hv]
  exact h

/-- A list of messages with no update in it is normal. -/
theorem noUpd_normal {ms : List Msg} (h : ∀ u, Msg.update u ∉ ms) : ∀ m ∈ ms, m.Normal := by
  intro m hm
  cases m <;> first | trivial | exact absurd hm (h _)

/-- What a restart resumes and replays is normal when what was persisted
is. The case split is that of `PqChannels.Ledger.reestablish_turn`. -/
theorem reestablish_normal {r : Restored} {peer : Reest} {l' : Ledger} {plan : SyncPlan}
    (hr : r.turn.Normal) (h : r.reestablish peer = .ok (l', plan)) :
    l'.turn.Normal ∧ ∀ m ∈ plan.messages, m.Normal := by
  obtain ⟨lesser, loc, rem, turn⟩ := r
  unfold Restored.reestablish at h
  cases turn with
  | atRest =>
    dsimp only [Restored.pending] at h
    repeat' split at h
    all_goals first
      | (exfalso; simp at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         cases lesser <;> exact ⟨trivial, noUpd_normal (by simp [SyncPlan.messages])⟩)
  | holderSigned us p =>
    dsimp only [Restored.pending] at h
    generalize (peer.nextRevocationNumber == loc.height) = synced at h
    generalize (peer.nextCommitmentNumber == p.commitment.height) = lacks at h
    generalize (peer.nextCommitmentNumber == p.commitment.height + 1) = has at h
    generalize peer.turnUnfinished = tu at h
    have hr : Updates.Normal us := hr
    cases synced <;> cases lacks <;> cases has <;> cases tu
    all_goals first
      | (simp at h; done)
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         refine ⟨hr, ?_⟩
         simp only [SyncPlan.messages, List.mem_append, List.mem_map, List.mem_singleton]
         rintro m (⟨u, hu, rfl⟩ | rfl)
         · exact hr u hu
         · trivial)
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨hr, by simp [SyncPlan.messages]⟩)
  | holderRevoked us =>
    dsimp only [Restored.pending] at h
    generalize (peer.nextRevocationNumber == loc.height) = synced at h
    generalize (peer.nextCommitmentNumber == rem.height + 1) = has at h
    generalize peer.turnUnfinished = tu at h
    have hr : Updates.Normal us := hr
    cases synced <;> cases has <;> cases tu
    all_goals first
      | (simp at h; done)
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨hr, by simp [SyncPlan.messages]⟩)
  | responderAnswered p =>
    dsimp only [Restored.pending] at h
    generalize (decide (loc.height > 0) &&
      peer.nextRevocationNumber == loc.height - 1) = owes at h
    generalize (peer.nextRevocationNumber == loc.height) = synced at h
    generalize (peer.nextCommitmentNumber == p.commitment.height) = lacks at h
    generalize (peer.nextCommitmentNumber == p.commitment.height + 1) = has at h
    generalize peer.turnUnfinished = tu at h
    cases owes <;> cases synced <;> cases lacks <;> cases has <;> cases tu
    all_goals first
      | (simp at h; done)
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨trivial, noUpd_normal (by simp [SyncPlan.messages])⟩)

theorem restore_normal {l : Ledger} (h : l.turn.Normal) : l.restore.turn.Normal := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases turn <;> first | trivial | exact h

/-- **One input keeps the updates normal**, and everything sent is
normal. -/
theorem exec_normal {l l' : Ledger} {op : Op} {s : PqChannels.Ledger.Step}
    (hl : l.turn.Normal) (hop : op.Normal) (h : l.exec op = .ok (l', s)) :
    l'.turn.Normal ∧ ∀ m ∈ s.send, m.Normal := by
  cases op with
  | add lock =>
    obtain ⟨lesser, loc, rem, turn⟩ := l
    cases turn <;> simp [Ledger.exec, Ledger.add, Ledger.holderUpdates] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals
      refine ⟨?_, ?_⟩
      · first
          | exact Updates.Normal.single (Or.inl rfl)
          | exact Updates.Normal.append hl (Updates.Normal.single (Or.inl rfl))
      · simp only [List.mem_singleton]; rintro m rfl; exact Or.inl rfl
  | fulfill id =>
    obtain ⟨lesser, loc, rem, turn⟩ := l
    cases turn <;> simp [Ledger.exec, Ledger.remove, Ledger.holderUpdates] at h
    all_goals
      split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, ?_⟩
        · first
            | exact Updates.Normal.single (Or.inr rfl)
            | exact Updates.Normal.append hl (Updates.Normal.single (Or.inr rfl))
        · simp only [List.mem_singleton]; rintro m rfl; exact Or.inr rfl
  | fail id =>
    obtain ⟨lesser, loc, rem, turn⟩ := l
    cases turn <;> simp [Ledger.exec, Ledger.remove, Ledger.holderUpdates] at h
    all_goals
      split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, ?_⟩
        · first
            | exact Updates.Normal.single (Or.inr rfl)
            | exact Updates.Normal.append hl (Updates.Normal.single (Or.inr rfl))
        · simp only [List.mem_singleton]; rintro m rfl; exact Or.inr rfl
  | reconnect peer =>
    simp only [Ledger.exec] at h
    split at h
    · cases h
    · rename_i l'' plan hre
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact reestablish_normal (restore_normal hl) hre
  | sign =>
    have ht := exec_trans h
    cases ht with
    | propose _ us u hop => rcases hop with h | h | h <;> cases h
    | sign us ht =>
      rw [ht] at hl
      refine ⟨hl, ?_⟩
      simp [Ledger.persisted, Msg.Normal]
  | requestTurn =>
    have ht := exec_trans h
    cases ht with
    | propose _ us u hop => rcases hop with h | h | h <;> cases h
    | request => exact ⟨trivial, by simp [Msg.Normal]⟩
  | receive m =>
    have ht := exec_trans h
    cases ht with
    | propose _ us u hop => rcases hop with h | h | h <;> cases h
    | yieldTurn => exact ⟨trivial, by simp [Msg.Normal]⟩
    | ignore => exact ⟨hl, by simp⟩
    | takeTurn => exact ⟨trivial, by simp⟩
    | follow us u ht' =>
      refine ⟨?_, by simp⟩
      show Updates.Normal (us ++ [u])
      refine Updates.Normal.append ?_ (Updates.Normal.single hop)
      rcases ht' with ⟨-, rfl⟩ | ht'
      · intro u hu; cases hu
      · rw [ht'] at hl; exact hl
    | answer => exact ⟨trivial, by simp [Ledger.persisted, Msg.Normal]⟩
    | finish => exact ⟨trivial, by simp [Ledger.persisted, Msg.Normal]⟩
    | revokedBy us p ht' =>
      rw [ht'] at hl
      exact ⟨hl, by simp [Ledger.persisted]⟩
    | handed => exact ⟨trivial, by simp [Ledger.persisted]⟩

/-- A step of `x` keeps the invariant. -/
theorem xstep_normal {w w' : World} {k : Kind} (hn : w.Normal) (hs : XStep w k w') :
    w'.Normal := by
  obtain ⟨hx, hy, htx, hty⟩ := hn
  cases hs with
  | cmd c l s _ _ h =>
    obtain ⟨hl, hm⟩ := exec_normal hx (by cases c <;> trivial) h
    refine ⟨hl, hy, htx, ?_⟩
    intro m hm'
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact hty m hm'
    · exact hm m hm'
  | recv m rest l s _ _ hq h =>
    have hmn : m.Normal := htx m (by rw [hq]; exact List.mem_cons_self ..)
    obtain ⟨hl, hm⟩ := exec_normal (op := .receive m) hx hmn h
    refine ⟨hl, hy, fun m' hm' => htx m' (by rw [hq]; exact List.mem_cons_of_mem _ hm'), ?_⟩
    intro m' hm'
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact hty m' hm'
    · exact hm m' hm'
  | reject m rest e _ _ hq h =>
    exact ⟨hx, hy, fun m' hm' => htx m' (by rw [hq]; exact List.mem_cons_of_mem _ hm'), hty⟩
  | cut => exact ⟨hx, hy, by simp, by simp⟩
  | link lx ly sx sy _ _ hlx hly =>
    obtain ⟨hlx', hmx⟩ := exec_normal (op := .reconnect _) hx trivial hlx
    obtain ⟨hly', hmy⟩ := exec_normal (op := .reconnect _) hy trivial hly
    exact ⟨hlx', hly', hmy, hmx⟩
  | linkFail => exact ⟨hx, hy, htx, hty⟩

theorem World.Normal.swap {w : World} (h : w.Normal) : w.swap.Normal :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- **Every update of every reachable world is normal.** -/
theorem reach_normal {w : World} (h : Reach w) : w.Normal := by
  induction h with
  | init => exact ⟨trivial, trivial, by simp [World.init], by simp [World.init]⟩
  | step a _ hs ih =>
    obtain ⟨side, k⟩ := a
    cases side with
    | x => exact xstep_normal ih hs
    | y => simpa using (xstep_normal ih.swap hs).swap

end PqChain.Pair
