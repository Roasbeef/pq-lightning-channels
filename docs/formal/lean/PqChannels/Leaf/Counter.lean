/-!
# Leaf reuse: the counter model

A stateful hash-based key is a tree of one-time leaves. A leaf that signs two
different digests gives away enough of its secret to forge, so the one rule a
signer must keep is that no leaf is used for two digests.

This file models the textbook discipline. The signer keeps the next unused
leaf in memory and a counter on disk. It may use leaf `n` only when the disk
counter is already above `n`, and after a crash it restarts from the disk
counter and so skips every leaf it had reserved. The model has three steps
(write a higher counter, sign, crash) that may happen in any order.

The file has three parts. `Step` is the model as a relation on plain states,
with one switch, `guarded`, that turns the persist-before-sign rule on or off.
`Signer` is the same state with its invariants as fields, so that a value of
the type cannot hold a reused leaf, and its operations are the only way to
build one. The theorems join the two: every state the guarded model reaches is
the erasure of a `Signer`, so no trace of the guarded model reuses a leaf, and
the unguarded model has a three-step trace that does.

This is not how the Go code keeps the rule. The Go signer holds no counter;
`Record.lean` models what it does, and the README compares the two.
-/

namespace PqChannels.Leaf

variable {D : Type}

/-- A log of released signatures, as leaf and digest pairs, newest first. -/
abbrev Log (D : Type) := List (Nat × D)

/-- No leaf in the log signed two different digests. -/
def NoReuse (log : Log D) : Prop :=
  ∀ n d d', (n, d) ∈ log → (n, d') ∈ log → d = d'

/-- The signer and its disk, with no invariant attached. -/
structure Raw (D : Type) where
  /-- The next unused leaf, held in memory and lost in a crash. -/
  next : Nat
  /-- The counter on disk. Leaves below it are reserved. -/
  disk : Nat
  /-- Every signature released so far. -/
  log : Log D

/-- A new key: no leaf used and none reserved. -/
def Raw.init : Raw D := ⟨0, 0, []⟩

/-- One step of the model. With `guarded = true` a signature needs the disk
counter to be above its leaf first. With `guarded = false` that one condition
is dropped and nothing else changes. -/
inductive Step (guarded : Bool) : Raw D → Raw D → Prop
  /-- Write a counter that is not below the one on disk. -/
  | persist (s : Raw D) (k : Nat) (h : s.disk ≤ k) :
      Step guarded s { s with disk := k }
  /-- Sign digest `d` with the next leaf. -/
  | sign (s : Raw D) (d : D) (h : guarded = true → s.next < s.disk) :
      Step guarded s
        { next := s.next + 1, disk := s.disk, log := (s.next, d) :: s.log }
  /-- Lose memory and restart from the disk counter. -/
  | crash (s : Raw D) : Step guarded s { s with next := s.disk }

/-- The states some trace of steps reaches from a new key. -/
inductive Reach (guarded : Bool) : Raw D → Prop
  | init : Reach guarded Raw.init
  | step {s t : Raw D} : Reach guarded s → Step guarded s t → Reach guarded t

/-- A signature made with one-time leaf `leaf`. The leaf is part of the type,
so a signature for one leaf cannot be passed off as one for another. -/
structure Sig (D : Type) (leaf : Nat) where
  /-- The digest the leaf signed. -/
  digest : D

/-- The signer with its invariants. `fresh` says the counter is above every
leaf issued, `reserved` says the disk counter covers the memory counter, and
`once` says no two log entries share a leaf. A `Signer` value with a reused
leaf cannot be built. -/
structure Signer (D : Type) where
  /-- The next unused leaf. -/
  next : Nat
  /-- The counter on disk. -/
  disk : Nat
  /-- Every signature released so far, each with its leaf. -/
  log : List ((n : Nat) × Sig D n)
  /-- The counter is above every leaf issued. -/
  fresh : ∀ e ∈ log, e.1 < next
  /-- The disk counter is not below the memory counter. -/
  reserved : next ≤ disk
  /-- No two entries of the log use the same leaf. -/
  once : log.Pairwise (fun a b => a.1 ≠ b.1)

namespace Signer

/-- A new key. -/
def init : Signer D :=
  ⟨0, 0, [], by simp, Nat.le_refl 0, List.Pairwise.nil⟩

/-- Write a higher counter. -/
def persist (s : Signer D) (k : Nat) (h : s.disk ≤ k) : Signer D :=
  { s with disk := k, reserved := Nat.le_trans s.reserved h }

/-- Sign with the next leaf. The proof `h` that the leaf is reserved on disk
is an argument: without it the call does not type check. -/
def sign (s : Signer D) (d : D) (h : s.next < s.disk) : Signer D where
  next := s.next + 1
  disk := s.disk
  log := ⟨s.next, ⟨d⟩⟩ :: s.log
  fresh := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (s.fresh e he)
  reserved := h
  once := List.pairwise_cons.2
    ⟨fun e he => Nat.ne_of_gt (s.fresh e he), s.once⟩

/-- Restart from disk. The new `fresh` proof is where `reserved` is used: the
disk counter is above every leaf issued only because no leaf was issued
before the disk covered it. -/
def crash (s : Signer D) : Signer D :=
  { s with
    next := s.disk
    reserved := Nat.le_refl _
    fresh := fun e he => Nat.lt_of_lt_of_le (s.fresh e he) s.reserved }

/-- Forget the proofs and the leaf index of each signature's type. -/
def erase (s : Signer D) : Raw D :=
  ⟨s.next, s.disk, s.log.map fun e => (e.1, e.2.digest)⟩

/-- Two entries of a signer's log with the same leaf are the same entry. -/
theorem same_leaf (s : Signer D) {a b : (n : Nat) × Sig D n}
    (ha : a ∈ s.log) (hb : b ∈ s.log) (h : a.1 = b.1) : a = b := by
  have key : ∀ (l : List ((n : Nat) × Sig D n)),
      l.Pairwise (fun a b => a.1 ≠ b.1) → a ∈ l → b ∈ l → a = b := by
    intro l hl
    induction hl with
    | nil => intro ha; cases ha
    | cons hx _ ih =>
      intro ha hb
      rcases List.mem_cons.1 ha with ea | ha'
      · rcases List.mem_cons.1 hb with eb | hb'
        · exact ea.trans eb.symm
        · exact absurd (ea ▸ h) (hx _ hb')
      · rcases List.mem_cons.1 hb with eb | hb'
        · exact absurd (eb ▸ h.symm) (hx _ ha')
        · exact ih ha' hb'
  exact key s.log s.once ha hb

/-- No `Signer` value holds a reused leaf. -/
theorem noReuse (s : Signer D) : NoReuse s.erase.log := by
  intro n d d' h h'
  simp only [erase, List.mem_map] at h h'
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := h'
  have hab : a.1 = b.1 :=
    (congrArg Prod.fst ea).trans (congrArg Prod.fst eb).symm
  have := s.same_leaf ha hb hab
  subst this
  exact (congrArg Prod.snd ea).symm.trans (congrArg Prod.snd eb)

end Signer

/-- Every state the guarded model reaches is the erasure of a `Signer`. -/
theorem reach_lifts {r : Raw D} (h : Reach true r) :
    ∃ s : Signer D, s.erase = r := by
  induction h with
  | init => exact ⟨Signer.init, rfl⟩
  | step _ st ih =>
    obtain ⟨s, rfl⟩ := ih
    cases st with
    | persist k hk => exact ⟨s.persist k hk, rfl⟩
    | sign d hd => exact ⟨s.sign d (hd rfl), rfl⟩
    | crash => exact ⟨s.crash, rfl⟩

/-- **Leaf reuse, counter model.** In every trace of persist, sign and crash
steps of the persist-before-sign model, in any order, no leaf signs two
different digests. -/
theorem no_leaf_reuse {r : Raw D} (h : Reach true r) : NoReuse r.log := by
  obtain ⟨s, rfl⟩ := reach_lifts h
  exact s.noReuse

/-- In the guarded model a leaf is in fact used at most once, for any
digest. -/
theorem leaf_used_once {r : Raw D} (h : Reach true r) :
    r.log.Pairwise (fun a b => a.1 ≠ b.1) := by
  obtain ⟨s, rfl⟩ := reach_lifts h
  exact List.pairwise_map.2 s.once

/-- The guarded model is not empty of signatures: after reserving two leaves
it signs two digests with leaves 0 and 1. -/
theorem guarded_signs (d₁ d₂ : D) :
    Reach true (⟨2, 2, [(1, d₂), (0, d₁)]⟩ : Raw D) := by
  have h₁ : Reach true (⟨0, 2, []⟩ : Raw D) :=
    .step .init (.persist Raw.init 2 (Nat.zero_le 2))
  have h₂ : Reach true (⟨1, 2, [(0, d₁)]⟩ : Raw D) :=
    .step h₁ (.sign _ d₁ (fun _ => (by decide : 0 < 2)))
  exact .step h₂ (.sign _ d₂ (fun _ => (by decide : 1 < 2)))

/-- **The mutant.** With the persist-before-sign condition dropped, the trace
sign, crash, sign uses leaf 0 for two digests. -/
theorem sign_first_reuses (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    ∃ r : Raw D, Reach false r ∧ ¬ NoReuse r.log := by
  refine ⟨⟨1, 0, [(0, d₂), (0, d₁)]⟩, ?_, ?_⟩
  · have h₁ : Reach false (⟨1, 0, [(0, d₁)]⟩ : Raw D) :=
      .step .init (.sign Raw.init d₁ (by simp))
    have h₂ : Reach false (⟨0, 0, [(0, d₁)]⟩ : Raw D) :=
      .step h₁ (.crash _)
    exact .step h₂ (.sign _ d₂ (by simp))
  · intro h
    exact hne (h 0 d₁ d₂ (by simp) (by simp))

end PqChannels.Leaf
