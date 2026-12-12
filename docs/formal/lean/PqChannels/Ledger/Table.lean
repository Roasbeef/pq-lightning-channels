import PqChannels.Ledger.Model

/-!
# What a turn's updates do to a table

The ledger checks each update of a turn when it is sent or received, and
applies the whole list to a table only later, when the turn is signed. This
file states the checks as a predicate on the list (`Valid`) and proves what
applying a valid list does (`Shape`): the sender's column grows by live
entries, and the other column keeps its length and changes only by a live
entry becoming fulfilled or failed.
-/

namespace PqChannels.Ledger

/-- A column with no absent entry. A Go table never stores `Absent`, and a
column like this is a Go map whose keys are exactly the ids below its
length. -/
def Clean (c : Col) : Prop := ∀ s ∈ c, s ≠ Status.absent

/-- Both columns of a table are clean. -/
def Table.Clean (t : Table) : Prop := ∀ p, PqChannels.Ledger.Clean (t.col p)

/-- The order in which a status may change: an absent HTLC may become
anything, a live one may stay live or end, and an ended one stays as it
ended. -/
def Status.Le (a b : Status) : Prop :=
  a = b ∨ a = .absent ∨ (a = .live ∧ b ≠ .absent)

theorem Status.Le.refl (a : Status) : Status.Le a a := Or.inl rfl

theorem Status.Le.trans {a b c : Status} (h₁ : Status.Le a b)
    (h₂ : Status.Le b c) : Status.Le a c := by
  unfold Status.Le at *
  cases a <;> cases b <;> cases c <;> simp_all

theorem Status.not_le_fulfilled_failed : ¬ Status.Le .fulfilled .failed := by
  simp [Status.Le]

theorem Status.not_le_failed_fulfilled : ¬ Status.Le .failed .fulfilled := by
  simp [Status.Le]

theorem Col.nextId_clean {c : Col} (h : Clean c) : c.nextId = c.length := by
  unfold Col.nextId
  rw [List.countP_eq_length]
  intro s hs
  simpa using h s hs

theorem Col.get_lt {c : Col} {i : Nat} (h : c.get i ≠ .absent) :
    i < c.length := by
  apply Decidable.byContradiction
  intro hn
  apply h
  simp [Col.get, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)]

theorem Col.get_ge {c : Col} {i : Nat} (h : c.length ≤ i) :
    c.get i = .absent := by
  simp [Col.get, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem Col.get_mem {c : Col} {i : Nat} (h : i < c.length) : c.get i ∈ c := by
  simp [Col.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem Col.get_append_left {c ext : Col} {i : Nat} (h : i < c.length) :
    (c ++ ext).get i = c.get i := by
  simp [Col.get, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem Col.put_length_self (c : Col) (s : Status) :
    c.put c.length s = c ++ [s] := by
  simp [Col.put]

theorem Col.put_length {c : Col} {i : Nat} (s : Status) (h : i < c.length) :
    (c.put i s).length = c.length := by
  simp [Col.put, h]

theorem Col.get_put {c : Col} {i : Nat} (s : Status) (h : i < c.length)
    (j : Nat) : (c.put i s).get j = if j = i then s else c.get j := by
  simp only [Col.put, h, ite_true, Col.get, List.getD_eq_getElem?_getD,
    List.getElem?_set]
  by_cases hj : j = i
  · subst hj; simp
  · have : ¬ i = j := fun e => hj e.symm
    simp [hj, this]

theorem Table.col_set_same (t : Table) (p : Party) (i : Nat) (s : Status) :
    (t.set ⟨p, i⟩ s).col p = (t.col p).put i s := by
  cases p <;> rfl

theorem Table.col_set_other (t : Table) (p : Party) (i : Nat) (s : Status) :
    (t.set ⟨p.other, i⟩ s).col p = t.col p := by
  cases p <;> rfl

theorem Table.col_set_other' (t : Table) (p : Party) (i : Nat) (s : Status) :
    (t.set ⟨p, i⟩ s).col p.other = t.col p.other := by
  cases p <;> rfl

theorem Table.col_setLock (t : Table) (k : HtlcKey) (x : LockKind)
    (p : Party) : (t.setLock k x).col p = t.col p := by
  obtain ⟨o, i⟩ := k
  cases o <;> cases p <;> rfl

theorem Table.status_setLock (t : Table) (k : HtlcKey) (x : LockKind)
    (k' : HtlcKey) : (t.setLock k x).status k' = t.status k' := by
  unfold Table.status
  rw [Table.col_setLock]

theorem Table.apply_snoc (t : Table) (p : Party) (us : List Update)
    (u : Update) : t.apply p (us ++ [u]) = Table.apply1 p (t.apply p us) u := by
  simp [Table.apply, List.foldl_append]

/-- The check the ledger makes on one update, given the base table of the
turn and the updates before it: an add takes the sender's next id (rules U2
and U5), and a removal names an HTLC of the other party that is live in the
base table and that the turn has not removed (rules U3 and U6). -/
def OkUpd (p : Party) (t : Table) (us : List Update) (u : Update) : Prop :=
  match u.kind with
  | .add => u.id = (t.apply p us).nextId p
  | _ => t.status ⟨p.other, u.id⟩ = .live ∧ removedIn us u.id = false

/-- A turn's updates, each of which passed its check when it was appended. -/
inductive Valid (p : Party) (t : Table) : List Update → Prop
  | nil : Valid p t []
  | snoc {us : List Update} {u : Update} :
      Valid p t us → OkUpd p t us u → Valid p t (us ++ [u])

/-- What applying a turn's updates does: `t'` is `t` after the updates `us`
of sender `p`. -/
structure Shape (p : Party) (t t' : Table) (us : List Update) : Prop where
  /-- The sender's column grows by live entries. -/
  own : ∃ ext : Col, t'.col p = t.col p ++ ext ∧ ∀ s ∈ ext, s = Status.live
  /-- The other column keeps its length. -/
  len : (t'.col p.other).length = (t.col p.other).length
  /-- An HTLC the turn does not remove keeps its status. -/
  kept : ∀ i, removedIn us i = false →
    (t'.col p.other).get i = (t.col p.other).get i
  /-- An HTLC of the other party keeps its status or goes from live to
  fulfilled or failed. -/
  ended : ∀ i, (t'.col p.other).get i = (t.col p.other).get i ∨
    ((t.col p.other).get i = .live ∧
      ((t'.col p.other).get i = .fulfilled ∨
        (t'.col p.other).get i = .failed))

/-- A lock kind is not part of the shape: setting one keeps it. -/
theorem Shape.setLock {p : Party} {t t' : Table} {us : List Update}
    (h : Shape p t t' us) (k : HtlcKey) (x : LockKind) :
    Shape p t (t'.setLock k x) us := by
  obtain ⟨own, len, kept, ended⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Table.col_setLock] <;> assumption

theorem removedIn_snoc (us : List Update) (u : Update) (i : Nat) :
    removedIn (us ++ [u]) i =
      (removedIn us i || (u.kind != .add && u.id == i)) := by
  simp [removedIn, List.any_append]

theorem shape_of_valid {p : Party} {t : Table} (hc : t.Clean)
    {us : List Update} (hv : Valid p t us) : Shape p t (t.apply p us) us := by
  induction hv with
  | nil =>
    exact ⟨⟨[], by simp [Table.apply], by simp⟩, rfl, fun _ _ => rfl,
      fun _ => Or.inl rfl⟩
  | @snoc us u _ hu ih =>
    obtain ⟨⟨ext, hext, hlive⟩, hlen, hkept, hended⟩ := ih
    rw [Table.apply_snoc]
    have removal : ∀ s : Status, (s = .fulfilled ∨ s = .failed) →
        t.status ⟨p.other, u.id⟩ = .live → removedIn us u.id = false →
        (u.kind != .add) = true →
        Shape p t ((t.apply p us).set ⟨p.other, u.id⟩ s) (us ++ [u]) := by
      intro s hs hl hr hk
      have hlt₀ : u.id < (t.col p.other).length :=
        Col.get_lt (by show (t.col p.other).get u.id ≠ _; rw [show
          (t.col p.other).get u.id = Status.live from hl]; decide)
      have hlt : u.id < ((t.apply p us).col p.other).length := by
        rw [hlen]; exact hlt₀
      have hcol : (((t.apply p us).set ⟨p.other, u.id⟩ s).col p.other) =
          ((t.apply p us).col p.other).put u.id s :=
        Table.col_set_same _ _ _ _
      refine ⟨⟨ext, ?_, hlive⟩, ?_, ?_, ?_⟩
      · rw [Table.col_set_other]; exact hext
      · rw [hcol, Col.put_length s hlt]; exact hlen
      · intro i hi
        rw [removedIn_snoc] at hi
        have hne : ¬ i = u.id := by
          intro e; subst e; simp [hk] at hi
        rw [hcol, Col.get_put s hlt]
        simp only [hne, ↓reduceIte]
        exact hkept i (by simpa using (Bool.or_eq_false_iff.1 hi).1)
      · intro i
        rw [hcol, Col.get_put s hlt]
        by_cases hi : i = u.id
        · subst hi
          simp only [↓reduceIte]
          exact Or.inr ⟨hl, hs⟩
        · simp only [hi, ↓reduceIte]; exact hended i
    unfold OkUpd at hu
    unfold Table.apply1
    cases hk : u.kind with
    | add =>
      rw [hk] at hu
      simp only
      apply Shape.setLock
      have hclean : Clean ((t.apply p us).col p) := by
        rw [hext]
        intro s hs
        rcases List.mem_append.1 hs with h | h
        · exact hc p s h
        · rw [hlive s h]; decide
      have hid : u.id = ((t.apply p us).col p).length := by
        rw [hu]; exact Col.nextId_clean hclean
      refine ⟨⟨ext ++ [.live], ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [Table.col_set_same, hid, Col.put_length_self, hext,
          List.append_assoc]
      · intro s hs
        rcases List.mem_append.1 hs with h | h
        · exact hlive s h
        · simpa using h
      · rw [Table.col_set_other']; exact hlen
      · intro i hi
        rw [Table.col_set_other']
        rw [removedIn_snoc] at hi
        exact hkept i (Bool.or_eq_false_iff.1 hi).1
      · intro i
        rw [Table.col_set_other']; exact hended i
    | fulfill =>
      rw [hk] at hu
      exact removal _ (Or.inl rfl) hu.1 hu.2 (by rw [hk]; decide)
    | fail =>
      rw [hk] at hu
      exact removal _ (Or.inr rfl) hu.1 hu.2 (by rw [hk]; decide)

theorem Shape.clean {p : Party} {t t' : Table} {us : List Update}
    (hc : t.Clean) (h : Shape p t t' us) : t'.Clean := by
  have own : Clean (t'.col p) := by
    obtain ⟨ext, hext, hlive⟩ := h.own
    rw [hext]
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact hc p s h
    · rw [hlive s h]; decide
  have other : Clean (t'.col p.other) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hget : (t'.col p.other).get i = (t'.col p.other)[i] := by
      simp [Col.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hold : (t.col p.other).get i ≠ .absent :=
      hc p.other _ (Col.get_mem (h.len ▸ hi))
    rw [← hget]
    rcases h.ended i with e | ⟨_, e | e⟩
    · rw [e]; exact hold
    · rw [e]; decide
    · rw [e]; decide
  intro q
  cases p <;> cases q <;> first | exact own | exact other

theorem Shape.le {p : Party} {t t' : Table} {us : List Update}
    (h : Shape p t t' us) (k : HtlcKey) :
    Status.Le (t.status k) (t'.status k) := by
  have own : ∀ i, Status.Le ((t.col p).get i) ((t'.col p).get i) := by
    intro i
    obtain ⟨ext, hext, _⟩ := h.own
    by_cases hi : i < (t.col p).length
    · rw [hext, Col.get_append_left hi]; exact .refl _
    · exact Or.inr (Or.inl (Col.get_ge (Nat.le_of_not_lt hi)))
  have other : ∀ i,
      Status.Le ((t.col p.other).get i) ((t'.col p.other).get i) := by
    intro i
    rcases h.ended i with e | ⟨hl, e | e⟩
    · rw [e]; exact .refl _
    · rw [hl, e]; exact Or.inr (Or.inr ⟨rfl, by decide⟩)
    · rw [hl, e]; exact Or.inr (Or.inr ⟨rfl, by decide⟩)
  obtain ⟨q, i⟩ := k
  unfold Table.status
  cases p <;> cases q <;> first | exact own i | exact other i

theorem Table.Clean.empty : Table.empty.Clean := by
  intro p s hs
  cases p <;> simp [Table.empty, Table.col] at hs

end PqChannels.Ledger
