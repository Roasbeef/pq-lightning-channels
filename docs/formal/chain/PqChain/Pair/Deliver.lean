import PqChain.Pair.World

/-!
  # What each node does with each message of a turn

  The ledger model's methods, run on the ledgers the two-node invariant of
  `PqChain.Pair.Shape` describes. Each lemma computes one input exactly:
  the next ledger and the messages sent. They are the facts the invariant's
  proof uses, and each says that the input is accepted, so a `reject` step
  never applies to it.

  The ledgers are written by their fields. `b` is the holder's `lesser`
  flag, `C` the holder's current commitment, which at the start of a turn
  is both of its commitments, and `us` the turn's updates. The follower
  holds the same commitments seen from its side, `C.flip`.
-/

namespace PqChain.Pair

open PqChannels.Ledger

/-! ## The phases of a turn, by their data -/

/-- The holder's phase while it builds a turn: `HoldIdle` with no update,
`Building` otherwise. -/
def hold : List Update → Turn
  | [] => .holdIdle
  | u :: us => .building (u :: us)

/-- The follower's phase after it has received the updates `vs` of the
turn: `WaitIdle` before the first, with its request flag, `Following`
after. -/
def fol : List Update → Bool → Turn
  | [], r => .waitIdle r
  | v :: vs, _ => .following (v :: vs)

/-- The holder's next commitment after the turn's updates, in the holder's
view; the follower's next commitment is its flip. -/
def next (C : Commitment) (us : List Update) : Commitment :=
  ⟨C.height + 1, C.table.apply .local us⟩

/-- The holder's in-flight record after it signs: the follower's next
commitment, in the holder's view. -/
def sent (C : Commitment) (us : List Update) (b : Bool) : InFlight := mkPending (next C us) b

/-- The follower's in-flight record after it answers: the holder's next
commitment, in the follower's view. -/
def answer (C : Commitment) (us : List Update) (b : Bool) : InFlight :=
  mkPending (next C us).flip (!b)

theorem hold_snoc (us : List Update) (u : Update) : hold (us ++ [u]) = .building (us ++ [u]) := by
  cases us <;> rfl

theorem fol_snoc (vs : List Update) (u : Update) (r : Bool) :
    fol (vs ++ [u]) r = .following (vs ++ [u]) := by
  cases vs <;> rfl

theorem hold_ne (us : List Update) (h : us ≠ []) : hold us = .building us := by
  cases us with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem fol_ne (vs : List Update) (r : Bool) (h : vs ≠ []) : fol vs r = .following vs := by
  cases vs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-! ## Local commands -/

/-- **What a local command can do**, by the ledger's transition relation:
append an update while holding the turn, sign a turn that has updates, or
ask for the turn from `WaitIdle` without an outstanding request. -/
theorem cmd_cases {l l' : Ledger} {s : PqChannels.Ledger.Step} (c : Cmd)
    (h : l.exec c.op = .ok (l', s)) :
    (∃ us u, (l.turn = .holdIdle ∧ us = [] ∨ l.turn = .building us) ∧
      OkUpd .local l.loc.table us u ∧ l' = { l with turn := .building (us ++ [u]) } ∧
      s.send = [.update u]) ∨
    (∃ us, l.turn = .building us ∧ l' = afterSign l us ∧
      s.send = [.commitSig (pendingSign l us).sig]) ∨
    (l.turn = .waitIdle false ∧ l' = { l with turn := .waitIdle true } ∧ s.send = [.noop]) := by
  have ht := exec_trans h
  cases c <;> simp only [Cmd.op] at ht
  all_goals
    cases ht
    all_goals first
      | (rename_i ht hu hop; exact Or.inl ⟨_, _, ht, hu, rfl, rfl⟩)
      | (rename_i ht; exact Or.inr (Or.inl ⟨_, ht, rfl, rfl⟩))
      | (rename_i ht; exact Or.inr (Or.inr ⟨ht, rfl, rfl⟩))

/-- `cmd_cases` with which command gave each outcome. -/
theorem cmd_cases' {l l' : Ledger} {s : PqChannels.Ledger.Step} (c : Cmd)
    (h : l.exec c.op = .ok (l', s)) :
    (c ≠ .sign ∧ c ≠ .requestTurn ∧ ∃ us u, (l.turn = .holdIdle ∧ us = [] ∨ l.turn = .building us) ∧
      OkUpd .local l.loc.table us u ∧ l' = { l with turn := .building (us ++ [u]) } ∧
      s.send = [.update u]) ∨
    (c = .sign ∧ ∃ us, l.turn = .building us ∧ l' = afterSign l us ∧
      s.send = [.commitSig (pendingSign l us).sig]) ∨
    (c = .requestTurn ∧ l.turn = .waitIdle false ∧ l' = { l with turn := .waitIdle true } ∧
      s.send = [.noop]) := by
  have ht := exec_trans h
  cases c <;> simp only [Cmd.op] at ht
  all_goals
    cases ht
    all_goals first
      | (rename_i ht hu hop; exact Or.inl ⟨by first | (simp at hop; done) | simp, by first | (simp at hop; done) | simp, _, _, ht, hu, rfl, rfl⟩)
      | (rename_i ht; exact Or.inr (Or.inl ⟨rfl, _, ht, rfl, rfl⟩))
      | (rename_i ht; exact Or.inr (Or.inr ⟨rfl, ht, rfl, rfl⟩))

/-! ## Messages -/

/-- `update_noop` to an idle holder: it yields (rule N2). -/
theorem recv_noop_idle (b : Bool) (L R : Commitment) :
    (⟨b, L, R, .holdIdle⟩ : Ledger).exec (.receive .noop) =
      .ok (⟨b, L, R, .waitIdle false⟩, ⟨none, [.yield]⟩) := rfl

/-- `update_noop` to a node in any phase but `HoldIdle` is ignored (rule
N3). -/
theorem recv_noop_busy (l : Ledger) (h : l.turn ≠ .holdIdle) :
    l.exec (.receive .noop) = .ok (l, ⟨none, []⟩) := by
  obtain ⟨b, L, R, t⟩ := l
  cases t <;> first | exact absurd rfl h | rfl

/-- `yield` after a request: the node takes the turn (rule N5). -/
theorem recv_yield (b : Bool) (L R : Commitment) :
    (⟨b, L, R, .waitIdle true⟩ : Ledger).exec (.receive .yield) =
      .ok (⟨b, L, R, .holdIdle⟩, ⟨none, []⟩) := rfl

/-- **The follower accepts the holder's next update** (rules U4 to U7):
an update that passed the holder's check on its table passes the
follower's check on the flipped table. -/
theorem recv_update (b r : Bool) (C : Commitment) (vs : List Update) (u : Update)
    (hu : OkUpd .local C.table vs u) :
    (⟨!b, C.flip, C.flip, fol vs r⟩ : Ledger).exec (.receive (.update u)) =
      .ok (⟨!b, C.flip, C.flip, .following (vs ++ [u])⟩, ⟨none, []⟩) := by
  have hf := OkUpd.flip hu
  have key : (⟨!b, C.flip, C.flip, fol vs r⟩ : Ledger).takeUpdate vs u =
      .ok (⟨!b, C.flip, C.flip, .following (vs ++ [u])⟩, ⟨none, []⟩) := by
    obtain ⟨kind, id, lock⟩ := u
    unfold Ledger.takeUpdate
    cases kind <;> simp only [OkUpd, Commitment.flip_table] at hf ⊢
    · simp [hf]
    · simp only [Party.other] at hf; simp [Ledger.removable, hf.1, hf.2]
    · simp only [Party.other] at hf; simp [Ledger.removable, hf.1, hf.2]
  cases vs with
  | nil => exact key
  | cons v vs => exact key

/-- **The follower accepts the holder's `commitment_signed`** (rules C2,
C7, R1 and R2): it revokes its current commitment and signs the holder's
next one. -/
theorem recv_sig (b r : Bool) (C : Commitment) (us : List Update) (hne : us ≠ []) :
    (⟨!b, C.flip, C.flip, fol us r⟩ : Ledger).exec (.receive (.commitSig (sent C us b).sig)) =
      .ok (⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩,
        ⟨some ⟨!b, (next C us).flip, C.flip, .responderAnswered (answer C us b)⟩,
          [.revokeAndAck C.height, .commitSig (answer C us b).sig]⟩) := by
  have ht : C.table.flip.apply .remote us = (C.table.apply .local us).flip := by
    have := Table.flip_apply C.table .local us
    simp only [Party.other] at this
    exact this.symm
  have hd := Commitment.digest_flip (next C us) .remote b
  simp only [Party.other, next, Commitment.flip] at hd
  rw [fol_ne us r hne]
  simp [Ledger.exec, Ledger.receive, Ledger.receiveSig, Ledger.checkSig, ht, sent, mkPending,
    InFlight.sig, next, Commitment.flip, hd, answer, Ledger.persisted, Ledger.restore]

/-- **The holder accepts the follower's revocation** (rule R3) while its
signature is in flight. -/
theorem recv_rev_signed (b : Bool) (C : Commitment) (us : List Update) :
    (⟨b, C, C, .signed us (sent C us b)⟩ : Ledger).exec (.receive (.revokeAndAck C.height)) =
      .ok (⟨b, C, next C us, .revoked us⟩, ⟨some ⟨b, C, next C us, .holderRevoked us⟩, []⟩) := by
  simp [Ledger.exec, Ledger.receive, Ledger.receiveRevocation, Ledger.inFlight, sent,
    mkPending, Ledger.persisted, Ledger.restore]

/-- **The holder accepts the follower's `commitment_signed`** (rules C7
and R1): it revokes and the turn ends. -/
theorem recv_sig_revoked (b : Bool) (C : Commitment) (us : List Update) :
    (⟨b, C, next C us, .revoked us⟩ : Ledger).exec
        (.receive (.commitSig (answer C us b).sig)) =
      .ok (⟨b, next C us, next C us, .waitIdle false⟩,
        ⟨some ⟨b, next C us, next C us, .atRest⟩, [.revokeAndAck C.height]⟩) := by
  have hd := Commitment.digest_flip (next C us).flip .remote (!b)
  simp only [Party.other, Commitment.flip_flip, Bool.not_not, next] at hd
  simp [Ledger.exec, Ledger.receive, Ledger.receiveSig, Ledger.checkSig, answer, mkPending,
    InFlight.sig, next, hd, Ledger.persisted, Ledger.restore]

/-- **The follower accepts the holder's revocation** (rule R3), and the
turn is handed to it. -/
theorem recv_rev_answered (b : Bool) (C : Commitment) (us : List Update) :
    (⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩ : Ledger).exec
        (.receive (.revokeAndAck C.height)) =
      .ok (⟨!b, (next C us).flip, (next C us).flip, .holdIdle⟩,
        ⟨some ⟨!b, (next C us).flip, (next C us).flip, .atRest⟩, []⟩) := by
  simp [Ledger.exec, Ledger.receive, Ledger.receiveRevocation, Ledger.inFlight, answer,
    mkPending, Ledger.persisted, Ledger.restore]

end PqChain.Pair
