import PqChannels.Leaf.Counter

/-!
# Leaf reuse: the record model

This file models the discipline the Go code keeps, which has no counter. Leaf
`n` of a node's `pq_funding_key` signs the peer's commitment number `n`, so the
leaf index is the commitment number. What a node holds, in memory and on disk,
is the peer's current commitment number and at most one in-flight record: the
number and digest of the commitment it has signed, or is about to sign, and
holds no revocation for. Rule S2 of the turn protocol says the record is
written before the signature is released.

The steps are those of the Go code with the driver's write and send pulled
apart, so that a crash can fall between any two of them:

| Step | Go code |
|---|---|
| `prepare` | `Ledger.Sign`, and `receiveSig` in Following: the in-flight record is built in memory |
| `persist` | the driver writes `Step.Persist` |
| `release` | the driver calls `Seal`, which signs; also every retransmission |
| `revoke` | `receiveRevocation`: the peer's commitment number advances and the record is dropped |
| `crash` | a crash, a lost connection or a failed write: memory is rebuilt from disk |

`release` may repeat, because a retransmission signs the same number and
digest again. The switch `guarded` turns on the one condition under test: a
release needs the disk to hold the same record.

The model is looser than the Go code in two ways, which only strengthens the
theorem. Any step may follow any other, so a second `prepare` may come before
the write of a `revoke`, where the Go driver writes after every transition
that asks for it. And `revoke` needs no signature to have been released.
-/

namespace PqChannels.Leaf

variable {D : Type}

/-- What a node holds about its signing, in memory or on disk. -/
structure Store (D : Type) where
  /-- The peer's current commitment number. -/
  height : Nat
  /-- The in-flight record: the number and digest of the commitment signed
  for the peer and not yet revoked. -/
  pending : Option (Nat × D)

/-- A node: its memory, its disk and every signature it has released. -/
structure Node (D : Type) where
  /-- The state in memory, lost in a crash. -/
  mem : Store D
  /-- The state on disk. -/
  disk : Store D
  /-- Every signature released so far, as commitment number and digest. -/
  log : Log D

/-- A new channel: the peer's commitment number is 0 and nothing is in
flight. Leaf 0, which signs commitment 0 during funding, is outside the
model. -/
def Node.init : Node D := ⟨⟨0, none⟩, ⟨0, none⟩, []⟩

/-- One step of a node. -/
inductive RStep (guarded : Bool) : Node D → Node D → Prop
  /-- Build the in-flight record for the peer's next commitment. -/
  | prepare (s : Node D) (d : D) (h : s.mem.pending = none) :
      RStep guarded s
        { s with mem := ⟨s.mem.height, some (s.mem.height + 1, d)⟩ }
  /-- Write memory to disk. -/
  | persist (s : Node D) : RStep guarded s { s with disk := s.mem }
  /-- Sign the in-flight commitment and release the signature. -/
  | release (s : Node D) (n : Nat) (d : D) (h : s.mem.pending = some (n, d))
      (hd : guarded = true → s.disk.pending = some (n, d)) :
      RStep guarded s { s with log := (n, d) :: s.log }
  /-- Take the peer's revocation: its current commitment is now `n`. -/
  | revoke (s : Node D) (n : Nat) (d : D) (h : s.mem.pending = some (n, d)) :
      RStep guarded s { s with mem := ⟨n, none⟩ }
  /-- Lose memory and restart from disk. -/
  | crash (s : Node D) : RStep guarded s { s with mem := s.disk }

/-- The states some trace of steps reaches from a new channel. -/
inductive RReach (guarded : Bool) : Node D → Prop
  | init : RReach guarded Node.init
  | step {s t : Node D} : RReach guarded s → RStep guarded s t →
      RReach guarded t

/-- A store accounts for a log: every released signature is for a commitment
the peer has already reached, or is the store's in-flight record. -/
def Covers (st : Store D) (log : Log D) : Prop :=
  ∀ n d, (n, d) ∈ log → n ≤ st.height ∨ st.pending = some (n, d)

/-- The in-flight record of a store is for the peer's next commitment. -/
def Next (st : Store D) : Prop :=
  ∀ n d, st.pending = some (n, d) → n = st.height + 1

/-- The invariant of the guarded model. -/
structure Inv (s : Node D) : Prop where
  /-- Memory accounts for the log. -/
  memCovers : Covers s.mem s.log
  /-- The disk accounts for the log. -/
  diskCovers : Covers s.disk s.log
  /-- The in-flight record in memory is for the next commitment. -/
  memNext : Next s.mem
  /-- The in-flight record on disk is for the next commitment. -/
  diskNext : Next s.disk
  /-- No commitment number was signed with two digests. -/
  noReuse : NoReuse s.log

theorem inv_init : Inv (Node.init : Node D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro n d <;> simp [Node.init]

theorem inv_step {s t : Node D} (hs : Inv s) (st : RStep true s t) :
    Inv t := by
  obtain ⟨mc, dc, mn, dn, nr⟩ := hs
  cases st with
  | prepare d h =>
    refine ⟨?_, dc, ?_, dn, nr⟩
    · intro n e hm
      rcases mc n e hm with hle | hp
      · exact Or.inl hle
      · rw [h] at hp; cases hp
    · intro n e hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      exact hp.1.symm
  | persist => exact ⟨mc, mc, mn, mn, nr⟩
  | release n d h hd =>
    have hdisk := hd rfl
    refine ⟨?_, ?_, mn, dn, ?_⟩
    · intro m e hm
      rcases List.mem_cons.1 hm with heq | hm
      · cases heq; exact Or.inr h
      · exact mc m e hm
    · intro m e hm
      rcases List.mem_cons.1 hm with heq | hm
      · cases heq; exact Or.inr hdisk
      · exact dc m e hm
    · have old : ∀ m e, (m, e) ∈ s.log → m = n → e = d := by
        intro m e hm hmn
        subst hmn
        rcases dc m e hm with hle | hp
        · have := dn m d hdisk
          omega
        · rw [hdisk] at hp
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          exact hp.2.symm
      intro m e e' he he'
      rcases List.mem_cons.1 he with h1 | h1 <;>
        rcases List.mem_cons.1 he' with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1; exact (old _ _ h2 rfl).symm
      · cases h2; exact old _ _ h1 rfl
      · exact nr m e e' h1 h2
  | revoke n d h =>
    refine ⟨?_, dc, ?_, dn, nr⟩
    · intro m e hm
      have hn := mn n d h
      rcases mc m e hm with hle | hp
      · exact Or.inl (by show m ≤ n; omega)
      · rw [h] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        exact Or.inl (by show m ≤ n; omega)
    · intro m e hp
      cases hp
  | crash => exact ⟨dc, dc, dn, dn, nr⟩

theorem inv_reach {s : Node D} (h : RReach true s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ st ih => exact inv_step ih st

/-- **Leaf reuse, record model.** In every trace of prepare, persist, release,
revoke and crash steps of the persist-before-release model, in any order, no
commitment number, and so no leaf, is signed with two different digests. -/
theorem no_leaf_reuse_record {s : Node D} (h : RReach true s) :
    NoReuse s.log :=
  (inv_reach h).noReuse

/-- The guarded model can do what the protocol needs: prepare, write, release,
crash, release the same signature again, and take the revocation. -/
theorem guarded_turn (d : D) :
    RReach true (⟨⟨1, none⟩, ⟨0, some (1, d)⟩, [(1, d), (1, d)]⟩ : Node D) := by
  have h₁ : RReach true (⟨⟨0, some (1, d)⟩, ⟨0, none⟩, []⟩ : Node D) :=
    .step .init (.prepare Node.init d rfl)
  have h₂ : RReach true
      (⟨⟨0, some (1, d)⟩, ⟨0, some (1, d)⟩, []⟩ : Node D) :=
    .step h₁ (.persist _)
  have h₃ : RReach true
      (⟨⟨0, some (1, d)⟩, ⟨0, some (1, d)⟩, [(1, d)]⟩ : Node D) :=
    .step h₂ (.release _ 1 d rfl (fun _ => rfl))
  have h₄ : RReach true
      (⟨⟨0, some (1, d)⟩, ⟨0, some (1, d)⟩, [(1, d)]⟩ : Node D) :=
    .step h₃ (.crash _)
  have h₅ : RReach true
      (⟨⟨0, some (1, d)⟩, ⟨0, some (1, d)⟩, [(1, d), (1, d)]⟩ : Node D) :=
    .step h₄ (.release _ 1 d rfl (fun _ => rfl))
  exact .step h₅ (.revoke _ 1 d rfl)

/-- **The mutant.** With the persist-before-release condition dropped, the
trace prepare, release, crash, prepare, release signs commitment 1 with two
digests. This is the trace the TLA+ mutant `MutSignBeforePersist` finds. -/
theorem release_first_reuses (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    ∃ s : Node D, RReach false s ∧ ¬ NoReuse s.log := by
  refine ⟨⟨⟨0, some (1, d₂)⟩, ⟨0, none⟩, [(1, d₂), (1, d₁)]⟩, ?_, ?_⟩
  · have h₁ : RReach false (⟨⟨0, some (1, d₁)⟩, ⟨0, none⟩, []⟩ : Node D) :=
      .step .init (.prepare Node.init d₁ rfl)
    have h₂ : RReach false
        (⟨⟨0, some (1, d₁)⟩, ⟨0, none⟩, [(1, d₁)]⟩ : Node D) :=
      .step h₁ (.release _ 1 d₁ rfl (by simp))
    have h₃ : RReach false (⟨⟨0, none⟩, ⟨0, none⟩, [(1, d₁)]⟩ : Node D) :=
      .step h₂ (.crash _)
    have h₄ : RReach false
        (⟨⟨0, some (1, d₂)⟩, ⟨0, none⟩, [(1, d₁)]⟩ : Node D) :=
      .step h₃ (.prepare _ d₂ rfl)
    exact .step h₄ (.release _ 1 d₂ rfl (by simp))
  · intro h
    exact hne (h 1 d₁ d₂ (by simp) (by simp))

end PqChannels.Leaf
