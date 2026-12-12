import PqChannels.Ledger.Table

/-!
# The successful transitions, as a relation

`Trans l l' s` lists every way a ledger method succeeds: the phase it needs,
what it checked, the next ledger and the `Step`. `exec_trans` proves that
whenever the model's `exec` returns a ledger, the step is one of these. The
invariant proofs then go by cases on `Trans` and never unfold the methods
again.
-/

namespace PqChannels.Ledger

/-- The `commitment_signed` messages in a list of messages. -/
def sigsOf : List Msg → List CommitSig
  | [] => []
  | .commitSig m :: ms => m :: sigsOf ms
  | _ :: ms => sigsOf ms

theorem mem_sigsOf {m : CommitSig} {ms : List Msg} :
    m ∈ sigsOf ms ↔ Msg.commitSig m ∈ ms := by
  induction ms with
  | nil => simp [sigsOf]
  | cons x xs ih => cases x <;> simp [sigsOf, ih]

theorem sigsOf_nil {ms : List Msg} (h : ∀ m, Msg.commitSig m ∉ ms) :
    sigsOf ms = [] := by
  cases hs : sigsOf ms with
  | nil => rfl
  | cons m _ =>
    exact absurd (mem_sigsOf.1 (hs ▸ List.mem_cons_self)) (h m)

/-- What `Restored.reestablish` returns when it succeeds: the persisted
commitments, the phase of the persisted record, and a plan whose only
`commitment_signed` is the persisted in-flight one. -/
theorem reestablish_ok {r : Restored} {peer : Reest} {l' : Ledger}
    {plan : SyncPlan} (h : r.reestablish peer = .ok (l', plan)) :
    l'.lesser = r.lesser ∧ l'.loc = r.loc ∧ l'.rem = r.rem ∧
    match r.turn with
    | .holderSigned us p =>
      l'.turn = .signed us p ∧
        ∀ m, Msg.commitSig m ∈ plan.messages → m = p.sig
    | .holderRevoked us =>
      l'.turn = .revoked us ∧ ∀ m, Msg.commitSig m ∉ plan.messages
    | .responderAnswered p =>
      l'.turn = .answered p ∧
        ∀ m, Msg.commitSig m ∈ plan.messages → m = p.sig
    | .atRest =>
      (l'.turn = .waitIdle false ∨ l'.turn = .holdIdle) ∧
        ∀ m, Msg.commitSig m ∉ plan.messages := by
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
         cases lesser <;> simp [SyncPlan.messages])
  | holderSigned us p =>
    dsimp only [Restored.pending] at h
    generalize (peer.nextRevocationNumber == loc.height) = synced at h
    generalize (peer.nextCommitmentNumber == p.commitment.height) = lacks at h
    generalize (peer.nextCommitmentNumber == p.commitment.height + 1) = has
      at h
    generalize peer.turnUnfinished = tu at h
    cases synced <;> cases lacks <;> cases has <;> cases tu
    all_goals first
      | (simp at h; done)
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         simp [SyncPlan.messages, InFlight.sig])
  | holderRevoked us =>
    dsimp only [Restored.pending] at h
    generalize (peer.nextRevocationNumber == loc.height) = synced at h
    generalize (peer.nextCommitmentNumber == rem.height + 1) = has at h
    generalize peer.turnUnfinished = tu at h
    cases synced <;> cases has <;> cases tu
    all_goals first
      | (simp at h; done)
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         simp [SyncPlan.messages])
  | responderAnswered p =>
    dsimp only [Restored.pending] at h
    generalize (decide (loc.height > 0) &&
      peer.nextRevocationNumber == loc.height - 1) = owes at h
    generalize (peer.nextRevocationNumber == loc.height) = synced at h
    generalize (peer.nextCommitmentNumber == p.commitment.height) = lacks at h
    generalize (peer.nextCommitmentNumber == p.commitment.height + 1) = has
      at h
    generalize peer.turnUnfinished = tu at h
    cases owes <;> cases synced <;> cases lacks <;> cases has <;> cases tu
    all_goals first
      | (simp at h; done)
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         simp [SyncPlan.messages, InFlight.sig])


/-- The commitment a `commitment_signed` must be for, and the checks of rule
C7 on it. -/
def SigOk (l : Ledger) (m : CommitSig) (sender : Party) (us : List Update) :
    Prop :=
  m.height = l.loc.height + 1 ∧
  m.digest = (Commitment.mk (l.loc.height + 1)
    (l.loc.table.apply sender us)).digest .local l.lesser ∧
  m.verified = true

/-- The in-flight record for a commitment of the peer. -/
def mkPending (c : Commitment) (lesser : Bool) : InFlight :=
  ⟨c, c.digest .remote lesser⟩

/-- The in-flight record `Sign` builds. -/
def pendingSign (l : Ledger) (us : List Update) : InFlight :=
  mkPending ⟨l.rem.height + 1, l.rem.table.apply .local us⟩ l.lesser

/-- The node's next commitment after the updates of `sender`. -/
def nextLocal (l : Ledger) (sender : Party) (us : List Update) : Commitment :=
  ⟨l.loc.height + 1, l.loc.table.apply sender us⟩

/-- The in-flight record the answer to the holder's signature builds. -/
def pendingAnswer (l : Ledger) (us : List Update) : InFlight :=
  mkPending ⟨l.rem.height + 1, l.loc.table.apply .remote us⟩ l.lesser

/-- The ledger after `Sign`. -/
def afterSign (l : Ledger) (us : List Update) : Ledger :=
  { l with turn := .signed us (pendingSign l us) }

/-- The ledger after the holder's `commitment_signed` is accepted. -/
def afterAnswer (l : Ledger) (us : List Update) : Ledger :=
  { l with loc := nextLocal l .remote us, turn := .answered (pendingAnswer l us) }

/-- The ledger after the answer to the node's own signature is accepted. -/
def afterFinish (l : Ledger) (us : List Update) : Ledger :=
  { l with loc := nextLocal l .local us, turn := .waitIdle false }

/-- The ledger after a `revoke_and_ack` for in-flight commitment `p`. -/
def afterRevocation (l : Ledger) (p : InFlight) (t : Turn) : Ledger :=
  { l with rem := p.commitment, turn := t }

/-- Every successful transition of a ledger: the input, the phase it needs,
what was checked, the next ledger and the `Step`. -/
inductive Trans : Ledger → Op → Ledger → Step → Prop
  /-- `Add`, `Fulfill`, `Fail`: the holder appends an update. -/
  | propose (l : Ledger) (op : Op) (us : List Update) (u : Update)
      (hop : op = .add u.lock ∨ op = .fulfill u.id ∨ op = .fail u.id)
      (ht : l.turn = .holdIdle ∧ us = [] ∨ l.turn = .building us)
      (hu : OkUpd .local l.loc.table us u) :
      Trans l op { l with turn := .building (us ++ [u]) }
        ⟨none, [.update u]⟩
  /-- `Sign`: the holder signs the peer's next commitment. -/
  | sign (l : Ledger) (us : List Update) (ht : l.turn = .building us) :
      Trans l .sign (afterSign l us)
        ((afterSign l us).persisted [.commitSig (pendingSign l us).sig])
  /-- `RequestTurn`. -/
  | request (l : Ledger) (ht : l.turn = .waitIdle false) :
      Trans l .requestTurn { l with turn := .waitIdle true } ⟨none, [.noop]⟩
  /-- `update_noop` in HoldIdle: yield. -/
  | yieldTurn (l : Ledger) (ht : l.turn = .holdIdle) :
      Trans l (.receive .noop) { l with turn := .waitIdle false }
        ⟨none, [.yield]⟩
  /-- `update_noop` in any other phase: ignored. -/
  | ignore (l : Ledger) : Trans l (.receive .noop) l ⟨none, []⟩
  /-- `yield` after a request: take the turn. -/
  | takeTurn (l : Ledger) (ht : l.turn = .waitIdle true) :
      Trans l (.receive .yield) { l with turn := .holdIdle } ⟨none, []⟩
  /-- An update of the peer's turn. -/
  | follow (l : Ledger) (us : List Update) (u : Update)
      (ht : (∃ b, l.turn = .waitIdle b) ∧ us = [] ∨ l.turn = .following us)
      (hu : OkUpd .remote l.loc.table us u) :
      Trans l (.receive (.update u))
        { l with turn := .following (us ++ [u]) } ⟨none, []⟩
  /-- The holder's `commitment_signed`: accept, revoke and answer. -/
  | answer (l : Ledger) (us : List Update) (m : CommitSig)
      (ht : l.turn = .following us) (hm : SigOk l m .remote us) :
      Trans l (.receive (.commitSig m)) (afterAnswer l us)
        ((afterAnswer l us).persisted
          [.revokeAndAck l.loc.height, .commitSig (pendingAnswer l us).sig])
  /-- The answer to the holder's own `commitment_signed`: accept and revoke,
  which ends the turn. -/
  | finish (l : Ledger) (us : List Update) (m : CommitSig)
      (ht : l.turn = .revoked us) (hm : SigOk l m .local us) :
      Trans l (.receive (.commitSig m)) (afterFinish l us)
        ((afterFinish l us).persisted [.revokeAndAck l.loc.height])
  /-- `revoke_and_ack` in Signed. -/
  | revokedBy (l : Ledger) (us : List Update) (p : InFlight)
      (ht : l.turn = .signed us p) :
      Trans l (.receive (.revokeAndAck l.rem.height))
        (afterRevocation l p (.revoked us))
        ((afterRevocation l p (.revoked us)).persisted [])
  /-- `revoke_and_ack` in Answered: the turn is handed over. -/
  | handed (l : Ledger) (p : InFlight) (ht : l.turn = .answered p) :
      Trans l (.receive (.revokeAndAck l.rem.height))
        (afterRevocation l p .holdIdle)
        ((afterRevocation l p .holdIdle).persisted [])
  /-- A restart from disk and the peer's `channel_reestablish`. The
  commitments are kept, a persisted phase is resumed as it was, and the only
  `commitment_signed` sent is the persisted in-flight one. -/
  | restart (l : Ledger) (peer : Reest) (t : Turn) (msgs : List Msg)
      (ht : match l.turn with
        | .signed us p => t = .signed us p ∧ ∀ m ∈ sigsOf msgs, m = p.sig
        | .revoked us => t = .revoked us ∧ sigsOf msgs = []
        | .answered p => t = .answered p ∧ ∀ m ∈ sigsOf msgs, m = p.sig
        | _ => (t = .waitIdle false ∨ t = .holdIdle) ∧ sigsOf msgs = []) :
      Trans l (.reconnect peer) { l with turn := t } ⟨none, msgs⟩

theorem removable_ok {l : Ledger} {k : HtlcKey} {us : List Update}
    (h : l.removable k us = .ok ()) :
    l.loc.table.status k = .live ∧ l.rem.table.status k = .live ∧
      removedIn us k.id = false := by
  unfold Ledger.removable at h
  by_cases h₁ : l.loc.table.status k = .live
  · by_cases h₂ : l.rem.table.status k = .live
    · cases h₃ : removedIn us k.id
      · exact ⟨h₁, h₂, rfl⟩
      · simp [h₁, h₂, h₃] at h
    · simp [h₁, h₂] at h
  · simp [h₁] at h

theorem checkSig_ok {l : Ledger} {m : CommitSig} {p : Party}
    {us : List Update} {c : Commitment} (h : l.checkSig m p us = .ok c) :
    SigOk l m p us ∧ c = nextLocal l p us := by
  unfold Ledger.checkSig at h
  by_cases h₁ : m.height = l.loc.height + 1
  · by_cases h₂ : m.digest = (Commitment.mk (l.loc.height + 1)
        (l.loc.table.apply p us)).digest .local l.lesser
    · cases h₃ : m.verified
      · simp [h₁, h₂, h₃] at h
      · simp [h₁, h₂, h₃] at h
        exact ⟨⟨h₁, h₂, h₃⟩, h.symm⟩
    · simp [h₁, h₂] at h
  · simp [h₁] at h

theorem exec_remove {l l' : Ledger} {s : Step} {kind : UpdateKind} {id : Nat}
    (op : Op) (hop : op = .fulfill id ∨ op = .fail id) (hk : kind ≠ .add)
    (h : l.remove kind id = .ok (l', s)) : Trans l op l' s := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  unfold Ledger.remove at h
  have ok : ∀ us : List Update,
      Ledger.removable ⟨lesser, loc, rem, turn⟩ ⟨.remote, id⟩ us = .ok () →
      OkUpd .local loc.table us ⟨kind, id, .hash⟩ := by
    intro us hr
    have := removable_ok hr
    cases kind
    · exact absurd rfl hk
    · exact ⟨this.1, this.2.2⟩
    · exact ⟨this.1, this.2.2⟩
  cases turn <;> simp only [Ledger.holderUpdates] at h <;> try (cases h; done)
  · cases hr : Ledger.removable ⟨lesser, loc, rem, .holdIdle⟩ ⟨.remote, id⟩ []
    · simp [hr] at h
    · simp [hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Trans.propose _ op [] ⟨kind, id, .hash⟩ (Or.inr hop) (Or.inl ⟨rfl, rfl⟩)
        (ok _ hr)
  · rename_i us
    cases hr : Ledger.removable ⟨lesser, loc, rem, .building us⟩
      ⟨.remote, id⟩ us
    · simp [hr] at h
    · simp [hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Trans.propose _ op _ ⟨kind, id, .hash⟩ (Or.inr hop) (Or.inr rfl) (ok _ hr)

theorem exec_takeUpdate {l l' : Ledger} {s : Step} {us : List Update}
    {u : Update} (h : l.takeUpdate us u = .ok (l', s)) :
    OkUpd .remote l.loc.table us u ∧
      l' = { l with turn := .following (us ++ [u]) } ∧ s = ⟨none, []⟩ := by
  obtain ⟨kind, id, lock⟩ := u
  unfold Ledger.takeUpdate at h
  cases kind
  · by_cases hid : id = (l.loc.table.apply .remote us).nextId .remote
    · subst hid
      simp at h
      exact ⟨rfl, h.1.symm, h.2.symm⟩
    · simp [hid] at h
  · cases hr : Ledger.removable l ⟨.local, id⟩ us
    · simp [hr] at h
    · simp [hr] at h
      have := removable_ok hr
      exact ⟨⟨this.1, this.2.2⟩, h.1.symm, h.2.symm⟩
  · cases hr : Ledger.removable l ⟨.local, id⟩ us
    · simp [hr] at h
    · simp [hr] at h
      have := removable_ok hr
      exact ⟨⟨this.1, this.2.2⟩, h.1.symm, h.2.symm⟩

theorem exec_trans {l l' : Ledger} {s : Step} {op : Op}
    (h : l.exec op = .ok (l', s)) : Trans l op l' s := by
  cases op with
  | add lock =>
    obtain ⟨lesser, loc, rem, turn⟩ := l
    cases turn <;>
      simp [Ledger.exec, Ledger.add, Ledger.holderUpdates] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    · exact Trans.propose _ _ [] _ (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) rfl
    · exact Trans.propose _ _ _ _ (Or.inl rfl) (Or.inr rfl) rfl
  | fulfill id => exact exec_remove _ (Or.inl rfl) (by decide) h
  | fail id => exact exec_remove _ (Or.inr rfl) (by decide) h
  | sign =>
    obtain ⟨lesser, loc, rem, turn⟩ := l
    cases turn <;> simp [Ledger.exec, Ledger.sign] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Trans.sign _ _ rfl
  | requestTurn =>
    obtain ⟨lesser, loc, rem, turn⟩ := l
    cases turn <;> simp [Ledger.exec, Ledger.requestTurn] at h
    rename_i requested
    cases requested <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact Trans.request _ rfl
  | receive m =>
    cases m with
    | noop =>
      obtain ⟨lesser, loc, rem, turn⟩ := l
      cases turn <;>
        simp [Ledger.exec, Ledger.receive, Ledger.receiveNoop] at h
      all_goals obtain ⟨rfl, rfl⟩ := h
      all_goals first
        | exact Trans.ignore _
        | exact Trans.yieldTurn _ rfl
    | yield =>
      obtain ⟨lesser, loc, rem, turn⟩ := l
      cases turn <;>
        simp [Ledger.exec, Ledger.receive, Ledger.receiveYield] at h
      rename_i requested
      cases requested <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact Trans.takeTurn _ rfl
    | update u =>
      obtain ⟨lesser, loc, rem, turn⟩ := l
      cases turn <;>
        simp only [Ledger.exec, Ledger.receive, Ledger.receiveUpdate] at h <;>
        try (cases h; done)
      · obtain ⟨hu, rfl, rfl⟩ := exec_takeUpdate h
        exact Trans.follow _ [] _ (Or.inl ⟨⟨_, rfl⟩, rfl⟩) hu
      · obtain ⟨hu, rfl, rfl⟩ := exec_takeUpdate h
        exact Trans.follow _ _ _ (Or.inr rfl) hu
    | commitSig m =>
      obtain ⟨lesser, loc, rem, turn⟩ := l
      cases turn <;>
        simp only [Ledger.exec, Ledger.receive, Ledger.receiveSig] at h <;>
        try (cases h; done)
      · rename_i us
        cases hc : Ledger.checkSig ⟨lesser, loc, rem, .revoked us⟩ m .local us
        · simp [hc] at h
        · simp [hc] at h
          obtain ⟨hm, rfl⟩ := checkSig_ok hc
          obtain ⟨rfl, rfl⟩ := h
          exact Trans.finish _ _ m rfl hm
      · rename_i us
        cases hc : Ledger.checkSig ⟨lesser, loc, rem, .following us⟩ m
          .remote us
        · simp [hc] at h
        · simp [hc] at h
          obtain ⟨hm, rfl⟩ := checkSig_ok hc
          obtain ⟨rfl, rfl⟩ := h
          exact Trans.answer _ _ m rfl hm
    | revokeAndAck height =>
      obtain ⟨lesser, loc, rem, turn⟩ := l
      cases turn <;>
        simp [Ledger.exec, Ledger.receive, Ledger.receiveRevocation,
          Ledger.inFlight] at h
      all_goals by_cases hh : height = rem.height
      all_goals first
        | (simp [hh] at h; done)
        | (subst hh; simp at h; obtain ⟨rfl, rfl⟩ := h)
      · exact Trans.revokedBy ⟨lesser, loc, rem, _⟩ _ _ rfl
      · exact Trans.handed ⟨lesser, loc, rem, _⟩ _ rfl
    | reestablish m => simp [Ledger.exec, Ledger.receive] at h
  | reconnect peer =>
    simp only [Ledger.exec] at h
    cases hr : l.restore.reestablish peer with
    | error e => simp [hr] at h
    | ok res =>
      obtain ⟨l₂, plan⟩ := res
      simp [hr] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := reestablish_ok hr
      obtain ⟨lesser, loc, rem, turn⟩ := l
      obtain ⟨lesser₂, loc₂, rem₂, turn₂⟩ := l₂
      simp only [Ledger.restore] at h₁ h₂ h₃ h₄
      subst h₁ h₂ h₃
      refine Trans.restart _ peer turn₂ _ ?_
      cases turn <;> simp only at h₄ ⊢
      all_goals first
        | exact ⟨h₄.1, fun m hm => h₄.2 m (mem_sigsOf.1 hm)⟩
        | exact ⟨h₄.1, sigsOf_nil h₄.2⟩

end PqChannels.Ledger
