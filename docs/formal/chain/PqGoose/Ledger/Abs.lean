import PqGoose.GeneratedProof.github_com.roasbeef.pq_lightning_channels.ledger
import PqChannels.Ledger.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-!
  # How the Go ledger's values stand for the Lean model's

  The Go package `ledger` and the Lean model `PqChannels.Ledger` use
  different data. A Go `Table` is a map from `HtlcKey` to an `entry` that
  holds a status, a lock kind and an amount; a Lean `Table` is one column of
  statuses and one of lock kinds per party, indexed by id, and the amounts
  are a function `Funding.amt` beside it. Go numbers are 64-bit words, Lean
  numbers are naturals. This file fixes how one stands for the other.

  * `partyW`, `statusW`, `lockW` and `kindW` are the Go constants of the
    Lean constructors, the values of `ledger/types.go`.
  * `TableRel f gm t` says the Go map `gm` holds, for each party and each id
    below 2^64, exactly the entry the Lean table `t` and the amounts of `f`
    give it, and no entry for an absent HTLC; that no Lean id at or above
    2^64 is held; that every Go key names one of the two parties; and that
    each held amount fits in 64 bits.
  * `UpdRel f p gu lu` says the Go update `gu` sent by party `p` is the
    Lean update `lu`, with an add's amount equal to `f.amt` of its key.

  `keys_sum` is the bridge every map loop of the Go ledger crosses: a sum
  over the map's keys, in whatever order Go visits them, of a term that is
  zero off one party's column, equals the Lean sum over that column.
-/

namespace Perennial
namespace PqGoose

set_option linter.unusedSectionVars false

open github_com.roasbeef.pq_lightning_channels
open _root_.PqChannels.Ledger

section
variable [GooseExts]

instance : DecidableEq ledger.HtlcKey := fun a b =>
  match a, b with
  | ⟨o, i⟩, ⟨o', i'⟩ =>
    if h : o = o' ∧ i = i' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)

/-- The Go value of a Lean party: `Local` is 0 and `Remote` is 1. -/
def partyW : Party → w8
  | .local => 0
  | .remote => 1

/-- The Go value of a Lean status, as `ledger/types.go` numbers them. -/
def statusW : Status → w8
  | .absent => 0
  | .live => 1
  | .fulfilled => 2
  | .failed => 3

/-- The Go value of a Lean lock kind. -/
def lockW : LockKind → w8
  | .hash => 0
  | .point => 1

/-- The Go value of a Lean update kind. -/
def kindW : UpdateKind → w8
  | .add => 1
  | .fulfill => 2
  | .fail => 3

theorem partyW_inj {p q : Party} (h : partyW p = partyW q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem statusW_inj {s s' : Status} (h : statusW s = statusW s') : s = s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)

theorem partyW_other (p : Party) : partyW p.other ≠ partyW p := by
  cases p <;> decide

/-- The Go key of a Lean party and id. -/
def gkey (p : Party) (i : Nat) : ledger.HtlcKey := ⟨partyW p, BitVec.ofNat 64 i⟩

/-- The Go entry the Lean table `t` and amounts `f` give the HTLC of party
`p` with id `i`: none for an absent HTLC. -/
def entryOf (f : Funding) (t : Table) (p : Party) (i : Nat) : Option ledger.entry :=
  if t.status ⟨p, i⟩ = .absent then none
  else some ⟨statusW (t.status ⟨p, i⟩), lockW (t.lock ⟨p, i⟩), BitVec.ofNat 64 (f.amt ⟨p, i⟩)⟩

/-- **The table abstraction.** The Go map `gm` is the Lean table `t` with
the amounts of `f`. -/
structure TableRel (f : Funding) (gm : GMap ledger.HtlcKey ledger.entry) (t : Table) : Prop where
  /-- Each id a 64-bit word can hold maps to the entry the Lean table gives. -/
  lookup : ∀ (p : Party) (i : Nat), i < 2 ^ 64 → gm !! gkey p i = entryOf f t p i
  /-- No Lean id at or above 2^64 is held. -/
  wide : ∀ (p : Party) (i : Nat), 2 ^ 64 ≤ i → t.status ⟨p, i⟩ = .absent
  /-- Every Go key names one of the two parties. -/
  keys : ∀ k : ledger.HtlcKey, (gm !! k).isSome → k.Offerer' = 0 ∨ k.Offerer' = 1
  /-- Each held amount fits in 64 bits. -/
  amt : ∀ (p : Party) (i : Nat), t.status ⟨p, i⟩ ≠ .absent → f.amt ⟨p, i⟩ < 2 ^ 64

/-- A Go key that names a party is that party's key at its id. -/
theorem gkey_of (k : ledger.HtlcKey) (p : Party) (h : k.Offerer' = partyW p) :
    k = gkey p k.ID'.toNat := by
  obtain ⟨o, i⟩ := k
  simp only at h
  simp [gkey, h]

/-- Under the abstraction, the Go entry at a key of party `p`. -/
theorem TableRel.lookup_key {f : Funding} {gm : GMap ledger.HtlcKey ledger.entry} {t : Table}
    (hr : TableRel f gm t) (k : ledger.HtlcKey) (p : Party) (h : k.Offerer' = partyW p) :
    gm !! k = entryOf f t p k.ID'.toNat := by
  rw [gkey_of k p h]
  have := hr.lookup p k.ID'.toNat k.ID'.isLt
  simpa [gkey] using this

/-- A sum over the ids of a column. -/
def lsum (H : Nat → Status → Nat) (c : Col) : Nat :=
  ∑ i ∈ Finset.range c.length, H i (c.get i)

/-- **The bridge for map loops.** Let `G` be what one iteration of a Go
loop over the table's map adds for a key and its entry, and `H` what it
adds for an id and a status of party `p`'s Lean column, with nothing for an
absent HTLC. If `G` is `H` on `p`'s keys and zero on the other party's, the
sum of `G` over the map's keys, in any order that lists each key once, is
the Lean sum of `H` over `p`'s column. -/
theorem keys_sum {f : Funding} {gm : GMap ledger.HtlcKey ledger.entry} {t : Table}
    (hr : TableRel f gm t) (p : Party) (keys : List ledger.HtlcKey) (hnd : keys.Nodup)
    (hmem : ∀ k, k ∈ keys ↔ (gm !! k).isSome)
    (G : ledger.HtlcKey → Nat) (H : Nat → Status → Nat) (hH : ∀ i, H i .absent = 0)
    (hG : ∀ k, (gm !! k).isSome → G k =
      if k.Offerer' = partyW p then H k.ID'.toNat (t.status ⟨p, k.ID'.toNat⟩) else 0) :
    (keys.map G).sum = lsum H (t.col p) := by
  rw [← List.sum_toFinset G hnd]
  unfold lsum
  apply Finset.sum_bij_ne_zero (fun k _ _ => k.ID'.toNat)
  · intro k hk hne
    have hk' : (gm !! k).isSome := (hmem k).1 (List.mem_toFinset.1 hk)
    rw [hG k hk'] at hne
    split_ifs at hne with ho
    swap; exact absurd rfl hne
    have hs : t.status ⟨p, k.ID'.toNat⟩ ≠ .absent := by
      intro e; rw [e, hH] at hne; exact hne rfl
    exact Finset.mem_range.2 (Col.get_lt hs)
  · intro a ha hna b hb hnb hab
    have ha' : (gm !! a).isSome := (hmem a).1 (List.mem_toFinset.1 ha)
    have hb' : (gm !! b).isSome := (hmem b).1 (List.mem_toFinset.1 hb)
    rw [hG a ha'] at hna
    rw [hG b hb'] at hnb
    split_ifs at hna with hoa
    swap; exact absurd rfl hna
    split_ifs at hnb with hob
    swap; exact absurd rfl hnb
    rw [gkey_of a p hoa, gkey_of b p hob, hab]
  · intro i hi hne
    have hs : (t.col p).get i ≠ .absent := by
      intro e; rw [e, hH] at hne; exact hne rfl
    have hs' : t.status ⟨p, i⟩ ≠ .absent := hs
    have hlt : i < 2 ^ 64 := by
      by_contra h
      exact hs (hr.wide p i (Nat.le_of_not_lt h))
    have hlook := hr.lookup p i hlt
    have hsome : (gm !! gkey p i).isSome := by
      rw [hlook]; unfold entryOf; rw [if_neg hs']; rfl
    refine ⟨gkey p i, List.mem_toFinset.2 ((hmem _).2 hsome), ?_, ?_⟩
    · rw [hG _ hsome]
      simp only [gkey, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact hne
    · simpa [gkey] using hlt
  · intro k hk hne
    have hk' : (gm !! k).isSome := (hmem k).1 (List.mem_toFinset.1 hk)
    rw [hG k hk']
    split_ifs at hne ⊢ with ho
    · rfl
    · rw [hG k hk', if_neg ho] at hne; exact absurd rfl hne

theorem sumFrom_lsum (amt : Nat → Nat) (pred : Status → Bool) (c : Col) :
    sumFrom amt pred 0 c = lsum (fun i s => if pred s then amt i else 0) c := by
  unfold lsum
  suffices ∀ j, sumFrom amt pred j c =
      ∑ i ∈ Finset.range c.length, (if pred (c.get i) then amt (j + i) else 0) by
    simpa using this 0
  induction c with
  | nil => intro j; simp [sumFrom]
  | cons s c ih =>
    intro j
    rw [sumFrom, ih (j + 1), List.length_cons, Finset.sum_range_succ']
    simp only [Col.get, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show j + 1 + i = j + (i + 1) by omega]
    rfl

theorem countP_lsum (pred : Status → Bool) (c : Col) :
    c.countP pred = lsum (fun _ s => if pred s then 1 else 0) c := by
  unfold lsum
  induction c with
  | nil => simp
  | cons s c ih =>
    rw [List.countP_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [Col.get, List.getD_cons_succ, List.getD_cons_zero]
    rfl



/-- **The abstraction holds of a new ledger.** The Go table of a new
ledger has a nil map, which is the empty map, and the Lean table is
`Table.empty`; so `TableRel` is satisfiable. -/
theorem TableRel.empty (f : Funding) : TableRel f ∅ Table.empty where
  lookup p i _ := by
    unfold entryOf
    have : Table.empty.status ⟨p, i⟩ = .absent := by
      cases p <;> rfl
    rw [if_pos this]; rfl
  wide p i _ := by cases p <;> rfl
  keys k hk := by simp at hk
  amt p i h := by exact absurd (by cases p <;> rfl) h

/-! ## Writing to a Lean table -/

theorem col_get_put (c : Col) (i : Nat) (s : Status) (j : Nat) :
    (c.put i s).get j = if j = i then s else c.get j := by
  by_cases h : i < c.length
  · exact Col.get_put s h j
  · simp only [Col.put, h, ite_false, Col.get, List.getD_eq_getElem?_getD]
    by_cases hj : j < c.length
    · rw [List.append_assoc, List.getElem?_append_left hj, if_neg (by omega)]
    · rw [List.getElem?_eq_none (show c.length ≤ j by omega), List.append_assoc,
        List.getElem?_append_right (by omega)]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, List.getElem?_append_right (by simp <;> omega)]
        simp
      · rw [if_neg hji]
        by_cases hlt : j - c.length < i - c.length
        · rw [List.getElem?_append_left (by simpa using hlt)]; simp [hlt]
        · rw [List.getElem?_append_right (by simp <;> omega)]
          rw [List.getElem?_eq_none (by simp <;> omega)]

theorem lockCol_get_put (c : LockCol) (i : Nat) (x : LockKind) (j : Nat) :
    (c.put i x).get j = if j = i then x else c.get j := by
  by_cases h : i < c.length
  · simp only [LockCol.put, h, ite_true, LockCol.get, List.getD_eq_getElem?_getD,
      List.getElem?_set]
    by_cases hj : j = i
    · subst hj; simp [h]
    · have : ¬ i = j := fun e => hj e.symm
      simp [hj, this]
  · simp only [LockCol.put, h, ite_false, LockCol.get, List.getD_eq_getElem?_getD]
    by_cases hj : j < c.length
    · rw [List.append_assoc, List.getElem?_append_left hj, if_neg (by omega)]
    · rw [List.getElem?_eq_none (show c.length ≤ j by omega), List.append_assoc,
        List.getElem?_append_right (by omega)]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, List.getElem?_append_right (by simp <;> omega)]
        simp
      · rw [if_neg hji]
        by_cases hlt : j - c.length < i - c.length
        · rw [List.getElem?_append_left (by simpa using hlt)]; simp [hlt]
        · rw [List.getElem?_append_right (by simp <;> omega)]
          rw [List.getElem?_eq_none (by simp <;> omega)]

theorem status_set (t : Table) (k : HtlcKey) (s : Status) (k' : HtlcKey) :
    (t.set k s).status k' = if k' = k then s else t.status k' := by
  obtain ⟨o, i⟩ := k
  obtain ⟨o', j⟩ := k'
  cases o <;> cases o' <;>
    simp [Table.set, Table.status, Table.col, col_get_put]

theorem lock_set (t : Table) (k : HtlcKey) (s : Status) (k' : HtlcKey) :
    (t.set k s).lock k' = t.lock k' := by
  obtain ⟨o, i⟩ := k
  cases o <;> rfl

theorem lock_setLock (t : Table) (k : HtlcKey) (x : LockKind) (k' : HtlcKey) :
    (t.setLock k x).lock k' = if k' = k then x else t.lock k' := by
  obtain ⟨o, i⟩ := k
  obtain ⟨o', j⟩ := k'
  cases o <;> cases o' <;>
    simp [Table.setLock, Table.lock, Table.lockCol, lockCol_get_put]

theorem gkey_inj {p q : Party} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    gkey p i = gkey q j ↔ p = q ∧ i = j := by
  constructor
  · intro h
    simp only [gkey, ledger.HtlcKey.mk.injEq] at h
    refine ⟨partyW_inj h.1, ?_⟩
    have := congrArg BitVec.toNat h.2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    exact (Nat.mod_eq_of_lt hi).symm.trans (this.trans (Nat.mod_eq_of_lt hj))
  · rintro ⟨rfl, rfl⟩; rfl

/-- **An add keeps the abstraction.** Storing a live entry with the add's
lock kind and `f`'s amount at a key of party `p`, as Go `Table.apply` does
for an add, is the Lean add. -/
theorem TableRel.add {f : Funding} {gm : GMap ledger.HtlcKey ledger.entry} {t : Table}
    (hr : TableRel f gm t) (p : Party) (i : Nat) (x : LockKind) (hi : i < 2 ^ 64)
    (ha : f.amt ⟨p, i⟩ < 2 ^ 64) :
    TableRel f (<[gkey p i := ⟨statusW .live, lockW x, BitVec.ofNat 64 (f.amt ⟨p, i⟩)⟩]> gm)
      ((t.set ⟨p, i⟩ .live).setLock ⟨p, i⟩ x) where
  lookup q j hj := by
    rw [GMap.lookup_insert_eq_iff]
    unfold entryOf
    simp only [Table.status_setLock, status_set, lock_setLock, lock_set]
    by_cases h : gkey p i = gkey q j
    · obtain ⟨rfl, rfl⟩ := (gkey_inj hi hj).1 h
      simp
    · rw [if_neg h]
      have hne : (⟨q, j⟩ : HtlcKey) ≠ ⟨p, i⟩ := by
        intro e; cases e; exact h rfl
      rw [if_neg hne, if_neg hne, hr.lookup q j hj]
      rfl
  wide q j hj := by
    rw [Table.status_setLock, status_set, if_neg (by intro e; cases e; omega)]
    exact hr.wide q j hj
  keys k hk := by
    rw [GMap.lookup_insert_eq_iff] at hk
    split_ifs at hk with h
    · subst h; cases p <;> simp [gkey, partyW]
    · exact hr.keys k hk
  amt q j hj := by
    rw [Table.status_setLock, status_set] at hj
    by_cases h : (⟨q, j⟩ : HtlcKey) = ⟨p, i⟩
    · cases h; exact ha
    · rw [if_neg h] at hj; exact hr.amt q j hj

/-- **A removal keeps the abstraction.** Rewriting the status of a held
entry, as Go `Table.with` does, is the Lean `Table.set` with a status that
is not absent. -/
theorem TableRel.with {f : Funding} {gm : GMap ledger.HtlcKey ledger.entry} {t : Table}
    (hr : TableRel f gm t) (q : Party) (i : Nat) (s : Status) (hi : i < 2 ^ 64)
    (hs : s ≠ .absent) (hheld : t.status ⟨q, i⟩ ≠ .absent) (e : ledger.entry)
    (he : gm !! gkey q i = some e) :
    TableRel f (<[gkey q i := { e with status' := statusW s }]> gm) (t.set ⟨q, i⟩ s) where
  lookup p j hj := by
    rw [GMap.lookup_insert_eq_iff]
    unfold entryOf
    simp only [status_set, lock_set]
    by_cases h : gkey q i = gkey p j
    · obtain ⟨rfl, rfl⟩ := (gkey_inj hi hj).1 h
      rw [hr.lookup q i hi] at he
      unfold entryOf at he
      rw [if_neg hheld] at he
      cases he
      simp [hs]
    · rw [if_neg h]
      have hne : (⟨p, j⟩ : HtlcKey) ≠ ⟨q, i⟩ := by
        intro e; cases e; exact h rfl
      rw [if_neg hne, hr.lookup p j hj]
      rfl
  wide p j hj := by
    rw [status_set, if_neg (by intro e; cases e; omega)]
    exact hr.wide p j hj
  keys k hk := by
    rw [GMap.lookup_insert_eq_iff] at hk
    split_ifs at hk with h
    · subst h; cases q <;> simp [gkey, partyW]
    · exact hr.keys k hk
  amt p j hj := by
    rw [status_set] at hj
    by_cases h : (⟨p, j⟩ : HtlcKey) = ⟨q, i⟩
    · cases h; exact hr.amt q i hheld
    · rw [if_neg h] at hj; exact hr.amt p j hj

/-! ## Sums over a column after an add -/

theorem lsum_ext (H : Nat → Status → Nat) (hH : ∀ i, H i .absent = 0) (c : Col) (N : Nat)
    (hN : c.length ≤ N) : lsum H c = ∑ i ∈ Finset.range N, H i (c.get i) := by
  unfold lsum
  apply Finset.sum_subset (Finset.range_subset_range.2 hN)
  intro i _ hi
  rw [Col.get_ge (by simpa using hi), hH]

/-- Putting a status at an absent id adds that id's term to a column sum. -/
theorem lsum_put (H : Nat → Status → Nat) (hH : ∀ i, H i .absent = 0) (c : Col) (i : Nat)
    (s : Status) (habs : c.get i = .absent) :
    lsum H (c.put i s) = lsum H c + H i s := by
  have hlen : (c.put i s).length ≤ max c.length (i + 1) := by
    unfold Col.put; split_ifs <;> simp <;> omega
  rw [lsum_ext H hH _ _ hlen, lsum_ext H hH c (max c.length (i + 1)) (by omega)]
  have hi : i ∈ Finset.range (max c.length (i + 1)) := by simp
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  rw [col_get_put, if_pos rfl, habs, hH, Nat.zero_add, Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [col_get_put, if_neg (Finset.ne_of_mem_erase hj)]


/-! ## The bound on an offer, at the table before the offer -/

theorem out_lsum (f : Funding) (t : Table) (p : Party) :
    f.out t p = lsum (fun i st => if or (st == Status.live) (st == Status.fulfilled) then f.amt ⟨p, i⟩ else 0)
      (t.col p) := sumFrom_lsum _ _ _

theorem locked_lsum (f : Funding) (t : Table) (p : Party) :
    f.locked t p = lsum (fun i s => if s == .live then f.amt ⟨p, i⟩ else 0) (t.col p) :=
  sumFrom_lsum _ _ _

theorem paid_lsum (f : Funding) (t : Table) (p : Party) :
    f.paid t p = lsum (fun i s => if s == .fulfilled then f.amt ⟨p, i⟩ else 0) (t.col p) :=
  sumFrom_lsum _ _ _

theorem liveCount_lsum (t : Table) (p : Party) :
    t.liveCount p = lsum (fun _ s => if s == .live then 1 else 0) (t.col p) :=
  countP_lsum _ _

theorem locked_le_out (f : Funding) (t : Table) (p : Party) : f.locked t p ≤ f.out t p := by
  have := sumFrom_split (fun i => f.amt ⟨p, i⟩) 0 (t.col p)
  unfold Funding.out Funding.locked
  omega

/-- The table after an add of a fresh id: the sender's column gains a live
entry at the id, and the other column is unchanged. -/
theorem apply1_add_cols (T : Table) (p : Party) (u : Update) (hk : u.kind = .add) :
    (Table.apply1 p T u).col p = (T.col p).put u.id .live ∧
      (Table.apply1 p T u).col p.other = T.col p.other := by
  unfold Table.apply1
  rw [hk]
  simp only [Table.col_setLock]
  exact ⟨Table.col_set_same _ _ _ _, Table.col_set_other' _ _ _ _⟩

/-- **The bound on an offer, read at the table before it.** For an add of
an id the turn has not used, `offerOk` is the conjunction of five tests on
the table the turn's earlier updates give, in the form Go's `offerOK`
computes them: the amount is positive and at least the minimum; what the
sender has sent, the amount and the reserve fit in its opening balance and
what it has been paid; its live HTLCs number fewer than the maximum; and
what they lock, with the amount, is within the maximum in flight. -/
theorem offerOk_add (lim : Limits) (f : Funding) (p : Party) (t : Table) (us : List Update)
    (u : Update) (hk : u.kind = .add) (hfresh : (t.apply p us).status ⟨p, u.id⟩ = .absent) :
    offerOk lim f p t us u =
      (decide (0 < f.amt ⟨p, u.id⟩) && decide (lim.minimum p ≤ f.amt ⟨p, u.id⟩) &&
        decide (f.out (t.apply p us) p + f.amt ⟨p, u.id⟩ + lim.reserve p ≤
          f.init p + f.paid (t.apply p us) p.other) &&
        decide ((t.apply p us).liveCount p + 1 ≤ lim.maxAccepted p) &&
        decide (f.locked (t.apply p us) p + f.amt ⟨p, u.id⟩ ≤ lim.maxInFlight p)) := by
  generalize hT : t.apply p us = T at hfresh
  have happ : t.apply p (us ++ [u]) = Table.apply1 p T u := by rw [Table.apply_snoc, hT]
  obtain ⟨hown, hoth⟩ := apply1_add_cols T p u hk
  have habs : (T.col p).get u.id = .absent := hfresh
  have hout : f.out (Table.apply1 p T u) p = f.out T p + f.amt ⟨p, u.id⟩ := by
    rw [out_lsum, out_lsum, hown, lsum_put _ (fun _ => rfl) _ _ _ habs]; rfl
  have hlock : f.locked (Table.apply1 p T u) p = f.locked T p + f.amt ⟨p, u.id⟩ := by
    rw [locked_lsum, locked_lsum, hown, lsum_put _ (fun _ => rfl) _ _ _ habs]; rfl
  have hpaid : f.paid (Table.apply1 p T u) p.other = f.paid T p.other := by
    unfold Funding.paid; rw [hoth]
  have hlive : (Table.apply1 p T u).liveCount p = T.liveCount p + 1 := by
    rw [liveCount_lsum, liveCount_lsum, hown, lsum_put _ (fun _ => rfl) _ _ _ habs]; rfl
  unfold offerOk Funding.balance
  rw [happ, hk, hout, hlock, hpaid, hlive]
  simp only [bne_self_eq_false, Bool.false_or]
  have hres : ((lim.reserve p : Int) ≤ (f.init p : Int) - ((f.out T p + f.amt ⟨p, u.id⟩ : Nat) : Int) +
      (f.paid T p.other : Int)) ↔
      (f.out T p + f.amt ⟨p, u.id⟩ + lim.reserve p ≤ f.init p + f.paid T p.other) := by omega
  rw [decide_eq_decide.mpr hres]


/-! ## Updates -/

/-- The Go update `gu`, sent by party `p`, is the Lean update `u`: the same
kind and id, and for an add the same lock kind and `f`'s amount of its key. -/
def UpdRel (f : Funding) (p : Party) (gu : ledger.Update) (u : Update) : Prop :=
  gu.Kind' = kindW u.kind ∧ gu.ID' = BitVec.ofNat 64 u.id ∧ u.id < 2 ^ 64 ∧
    (u.kind = .add → gu.Lock' = lockW u.lock ∧
      gu.Amount' = BitVec.ofNat 64 (f.amt ⟨p, u.id⟩) ∧ f.amt ⟨p, u.id⟩ < 2 ^ 64)

/-- Each removal of `us` names an HTLC the table holds when it is applied. -/
def RemOk (p : Party) (t : Table) (us : List Update) : Prop :=
  ∀ (j : Nat) (hj : j < us.length), us[j].kind ≠ .add →
    (t.apply p (us.take j)).status ⟨p.other, us[j].id⟩ ≠ .absent

/-! ## The preconditions hold of a valid turn -/

/-- Each update of a valid turn passed its check against the updates before
it, which are themselves a valid turn. -/
theorem valid_get {p : Party} {t : Table} {us : List Update} (hv : Valid p t us) :
    ∀ (j : Nat) (hj : j < us.length), Valid p t (us.take j) ∧ OkUpd p t (us.take j) us[j] := by
  induction hv with
  | nil => intro j hj; simp at hj
  | @snoc us u hv hu ih =>
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < us.length
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt]
      exact ih j hlt
    · have hje : j = us.length := by omega
      subst hje
      rw [List.take_append_of_le_length (by omega), List.take_length,
        List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨hv, hu⟩

/-- The id of an add that passed its check is not yet held. -/
theorem fresh_of_okUpd {p : Party} {t : Table} {us : List Update} {u : Update} (hc : t.Clean)
    (hv : Valid p t us) (hu : OkUpd p t us u) (hk : u.kind = .add) :
    (t.apply p us).status ⟨p, u.id⟩ = .absent := by
  unfold OkUpd at hu
  rw [hk] at hu
  have hcl := (shape_of_valid hc hv).clean hc
  show ((t.apply p us).col p).get u.id = .absent
  apply Col.get_ge
  rw [hu, Table.nextId, Col.nextId_clean (hcl p)]

/-- **`RemOk` holds of a valid turn.** Each removal of a valid turn names an
HTLC that is live in the base table, and the updates before it never make
an HTLC of the other party absent. -/
theorem remOk_of_valid {p : Party} {t : Table} {us : List Update} (hc : t.Clean)
    (hv : Valid p t us) : RemOk p t us := by
  intro j hj hk
  obtain ⟨hvj, huj⟩ := valid_get hv j hj
  unfold OkUpd at huj
  have hlive : t.status ⟨p.other, us[j].id⟩ = .live := by
    revert huj hk; cases us[j].kind <;> simp_all
  have hsh := shape_of_valid hc hvj
  show ((t.apply p (us.take j)).col p.other).get us[j].id ≠ .absent
  rcases hsh.ended us[j].id with h | ⟨_, h | h⟩
  · rw [h]; show t.status ⟨p.other, us[j].id⟩ ≠ .absent; rw [hlive]; decide
  · rw [h]; decide
  · rw [h]; decide

end

end PqGoose
end Perennial
