import PqChannels.Ledger.Amounts

/-!
# Bounds on what a node offers

`Amounts.lean` fixes an accounting of a table and shows that, under the
ledger's rules alone, a balance can go negative: no rule of the ledger looks
at an amount. This file adds the rules of BOLT 2 that bound an offer, as a
layer over the ledger, and proves that with them every balance of every
reachable state is not negative and the total is conserved.

## The rules

BOLT 2 bounds an `update_add_htlc` by the following, each a value the
receiving node announces when the channel opens. The spec of this channel
type leaves amounts out (document 1, section 11; appendix B, section 3), so
each value is a field of `Limits`, a named parameter, and no value is chosen
here.

| BOLT 2 rule | Here | Spec of this channel type |
|---|---|---|
| `amount_msat` is greater than 0 | `offerOk`, first test | silent |
| `amount_msat` is at least the receiver's `htlc_minimum_msat` | `Limits.minimum` | silent |
| the sender can pay the amount and keep `channel_reserve_satoshis`, at the current fee rate | `Limits.reserve`; the fee is 0 | silent on the reserve; CT5 and MO5 set `feerate_per_kw` to 0 |
| at most `max_accepted_htlcs` of the sender's HTLCs are live | `Limits.maxAccepted` | MO6 and MO8: at most 114; the value is open point 6 |
| the sender's live HTLCs add up to at most `max_htlc_value_in_flight_msat` | `Limits.maxInFlight` | silent |

The dust limit bounds no offer: an HTLC below it is trimmed from the
commitment (CT4), not refused. With a fee rate of 0 and the anchor paid from
trimmed amounts (CT9), an offer has no fee or anchor cost, so the reserve
test is the whole of "can pay".

## Where the bound is checked

A node checks a local add before it sends the update and a received add
before it accepts it, against the table the turn's updates so far give over
its own commitment, which is the table both commitments will hold when the
turn ends. `Ledger.execA` runs the ledger's step and refuses it with
`AmtErr.cannotAfford` when an add fails `offerOk`: a refusal of a local
command, or a violation by the peer. Removals are not bounded: a fulfill or
a fail never lowers a balance (`balance_snoc`).

## What is proved

| Theorem | Statement |
|---|---|
| `ReachableA.reachable` | Every state reachable with the bound is reachable by the ledger alone, so every theorem about `Reachable` holds of it. |
| `balance_snoc` | An add leaves the other party's balance as it was; a fulfill or a fail lowers no balance. |
| `nonneg_reachableA` | **No balance is negative** in the node's commitment, in its record of the peer's and in its in-flight commitment, in every state reachable with the bound. |
| `conserved_reachableA` | **The total is conserved** in those three commitments: the two balances, as natural numbers, and the locked value add up to the two opening balances. |
| `refuses_*`, `accepts_add` | Each test of `offerOk` refuses an add the others accept, so removing any one of them breaks a theorem. |

Since 2026-12-14 the Go ledger carries an amount on each add and applies the
same bound (`offerOK` in `ledger/amounts.go`), and the differential check
in `Vectors` replays its recorded calls against `execA` and compares the
balances. An add's amount is `Funding.amt` of its key, a function fixed for
the whole run, which every theorem quantifies over; the recorded calls give
every add of a key the same amount, so that one function describes them.
-/

namespace PqChannels.Ledger

/-- The values BOLT 2 bounds an offer by, each announced by the node that
receives the offers. `reserve p` is what `p` must keep in its balance,
`minimum p` the least amount `p` may offer, `maxAccepted p` the most live
HTLCs `p` may have offered, and `maxInFlight p` the most their amounts may
add up to. In millisatoshis, like the amounts of `Funding`. -/
structure Limits where
  reserve : Party → Nat
  minimum : Party → Nat
  maxAccepted : Party → Nat
  maxInFlight : Party → Nat

/-- The number of live HTLCs a party offered in a table. -/
def Table.liveCount (t : Table) (p : Party) : Nat := (t.col p).countP (· == .live)

/-- **The bound on an offer.** An update `u` that sender `p` appends to the
updates `us` of a turn over table `t` passes when it is not an add, or when
its amount is positive and at least the minimum, the sender's balance after
it is at least the sender's reserve, and the sender's live HTLCs after it
are within the count and the value in flight. -/
def offerOk (lim : Limits) (f : Funding) (p : Party) (t : Table) (us : List Update)
    (u : Update) : Bool :=
  u.kind != .add ||
    (decide (0 < f.amt ⟨p, u.id⟩) &&
      decide (lim.minimum p ≤ f.amt ⟨p, u.id⟩) &&
      decide ((lim.reserve p : Int) ≤ f.balance (t.apply p (us ++ [u])) p) &&
      decide ((t.apply p (us ++ [u])).liveCount p ≤ lim.maxAccepted p) &&
      decide (f.locked (t.apply p (us ++ [u])) p ≤ lim.maxInFlight p))

/-- The updates of the turn in progress, or none between turns. -/
def Ledger.turnUpdates (l : Ledger) : List Update :=
  match l.turn with
  | .building us => us
  | .following us => us
  | _ => []

/-- Whether a step passes the bound: the update a local command sends, and
the update a peer's message carries, each pass `offerOk` over the node's own
commitment and the turn's updates. -/
def Ledger.admitted (lim : Limits) (f : Funding) (l : Ledger) (op : Op) (s : Step) : Bool :=
  (match s.send with
    | [.update u] => offerOk lim f .local l.loc.table l.turnUpdates u
    | _ => true) &&
  (match op with
    | .receive (.update u) => offerOk lim f .remote l.loc.table l.turnUpdates u
    | _ => true)

/-- What a step of the ledger with the bound returns on failure: the
ledger's own error, or an add the bound refuses. -/
inductive AmtErr
  | ledger (e : Err)
  | cannotAfford
  deriving DecidableEq, Repr

/-- **A step of the ledger with the bound.** The ledger's step, refused
when an add it sends or receives fails `offerOk`. -/
def Ledger.execA (lim : Limits) (f : Funding) (l : Ledger) (op : Op) :
    Except AmtErr (Ledger × Step) :=
  match l.exec op with
  | .error e => .error (.ledger e)
  | .ok (l', s) => if l.admitted lim f op s then .ok (l', s) else .error .cannotAfford

/-- The states a node reaches from a new channel with the bound, under any
inputs. -/
inductive ReachableA (lim : Limits) (f : Funding) : Ledger → Prop
  | new (lesser : Bool) : ReachableA lim f (Ledger.new lesser)
  | step {l l' : Ledger} {s : Step} (op : Op) :
      ReachableA lim f l → l.execA lim f op = .ok (l', s) → ReachableA lim f l'

theorem execA_ok {lim : Limits} {f : Funding} {l l' : Ledger} {op : Op} {s : Step}
    (h : l.execA lim f op = .ok (l', s)) :
    l.exec op = .ok (l', s) ∧ l.admitted lim f op s = true := by
  unfold Ledger.execA at h
  cases he : l.exec op with
  | error e => simp [he] at h
  | ok r =>
    obtain ⟨l₂, s₂⟩ := r
    rw [he] at h
    by_cases ha : l.admitted lim f op s₂ = true
    · simp only [ha, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, ha⟩
    · simp [ha] at h

/-- **The bound only removes steps.** Every state reachable with the bound
is reachable by the ledger alone. -/
theorem ReachableA.reachable {lim : Limits} {f : Funding} {l : Ledger}
    (h : ReachableA lim f l) : Reachable l := by
  induction h with
  | new lesser => exact .new lesser
  | step op _ he ih => exact .step op ih (execA_ok he).1

/-! ## Sums over columns -/

theorem sumFrom_append (amt : Nat → Nat) (pred : Status → Bool) (i : Nat) (c d : Col) :
    sumFrom amt pred i (c ++ d) = sumFrom amt pred i c + sumFrom amt pred (i + c.length) d := by
  induction c generalizing i with
  | nil => simp [sumFrom]
  | cons s c ih =>
    simp only [List.cons_append, sumFrom, ih, List.length_cons]
    rw [show i + 1 + c.length = i + (c.length + 1) by omega]
    omega

theorem sumFrom_set (amt : Nat → Nat) (pred : Status → Bool) (c : Col) (i j : Nat)
    (s : Status) (hj : j < c.length) :
    sumFrom amt pred i (c.set j s) + (if pred (c.get j) then amt (i + j) else 0) =
      sumFrom amt pred i c + (if pred s then amt (i + j) else 0) := by
  induction c generalizing i j with
  | nil => simp at hj
  | cons a c ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, sumFrom, Col.get, List.getD_cons_zero, Nat.add_zero]
      omega
    | succ j =>
      have hj' : j < c.length := by simp at hj; omega
      have ih' := ih (i + 1) j hj'
      have e1 : (a :: c).set (j + 1) s = a :: c.set j s := rfl
      have e2 : Col.get (a :: c) (j + 1) = Col.get c j := by simp [Col.get]
      rw [e1, e2]
      simp only [sumFrom]
      rw [show i + (j + 1) = i + 1 + j by omega]
      omega

theorem Party.other_other (p : Party) : p.other.other = p := by cases p <;> rfl

theorem Party.eq_or_other (p q : Party) : q = p ∨ q = p.other := by
  cases p <;> cases q <;> simp [Party.other]

/-! ## What one update does to the balances -/

/-- Balances that are not negative. -/
def NonNeg (f : Funding) (t : Table) : Prop := ∀ p, 0 ≤ f.balance t p

theorem out_congr {f : Funding} {t t' : Table} {p : Party} (h : t'.col p = t.col p) :
    f.out t' p = f.out t p := by simp [Funding.out, h]

theorem paid_congr {f : Funding} {t t' : Table} {p : Party} (h : t'.col p = t.col p) :
    f.paid t' p = f.paid t p := by simp [Funding.paid, h]

/-- A fulfill or a fail of a live HTLC of `p.other` lowers neither
balance: a fulfill moves its amount to `p`, and a fail returns it to
`p.other`. -/
theorem balance_remove {f : Funding} {p : Party} {T : Table} {id : Nat} {s : Status}
    (hlive : (T.col p.other).get id = .live) (hss : s = .fulfilled ∨ s = .failed) (q : Party) :
    f.balance T q ≤ f.balance (T.set ⟨p.other, id⟩ s) q := by
  have hlt : id < (T.col p.other).length := Col.get_lt (by rw [hlive]; decide)
  have h1 : (T.set ⟨p.other, id⟩ s).col p.other = (T.col p.other).set id s := by
    rw [Table.col_set_same]; simp [Col.put, hlt]
  have h2 : (T.set ⟨p.other, id⟩ s).col p = T.col p := Table.col_set_other _ _ _ _
  have hout := sumFrom_set (fun i => f.amt ⟨p.other, i⟩)
    (fun s => s == .live || s == .fulfilled) (T.col p.other) 0 id s hlt
  have hpd := sumFrom_set (fun i => f.amt ⟨p.other, i⟩)
    (fun s => s == .fulfilled) (T.col p.other) 0 id s hlt
  rw [hlive] at hout hpd
  have hle₁ : f.out (T.set ⟨p.other, id⟩ s) p.other ≤ f.out T p.other := by
    simp only [Funding.out, h1]
    rcases hss with rfl | rfl <;> simp at hout <;> omega
  have hle₂ : f.paid T p.other ≤ f.paid (T.set ⟨p.other, id⟩ s) p.other := by
    simp only [Funding.paid, h1]
    rcases hss with rfl | rfl <;> simp at hpd <;> omega
  rcases Party.eq_or_other p q with rfl | rfl
  · simp only [Funding.balance, out_congr h2]
    omega
  · simp only [Funding.balance, Party.other_other, paid_congr h2]
    omega

/-- **What an update does to the balances.** For an update that passes the
ledger's checks: an add leaves the other party's balance as it was, and a
fulfill or a fail lowers neither balance. -/
theorem balance_snoc {f : Funding} {p : Party} {t : Table} {us : List Update} {u : Update}
    (hc : t.Clean) (hv : Valid p t us) (hu : OkUpd p t us u) :
    (u.kind = .add →
      f.balance (t.apply p (us ++ [u])) p.other = f.balance (t.apply p us) p.other) ∧
    (u.kind ≠ .add → ∀ q,
      f.balance (t.apply p us) q ≤ f.balance (t.apply p (us ++ [u])) q) := by
  have sh := shape_of_valid hc hv
  have hT := sh.clean hc
  rw [Table.apply_snoc]
  unfold OkUpd at hu
  unfold Table.apply1
  cases hk : u.kind with
  | add =>
    rw [hk] at hu
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hid : u.id = ((t.apply p us).col p).length := by
      rw [hu]; exact Col.nextId_clean (hT p)
    simp only
    have h1 : (((t.apply p us).set ⟨p, u.id⟩ .live).setLock ⟨p, u.id⟩ u.lock).col p =
        (t.apply p us).col p ++ [.live] := by
      rw [Table.col_setLock, Table.col_set_same, hid, Col.put_length_self]
    have h2 : (((t.apply p us).set ⟨p, u.id⟩ .live).setLock ⟨p, u.id⟩ u.lock).col p.other =
        (t.apply p us).col p.other := by
      rw [Table.col_setLock, Table.col_set_other']
    have hpaid : f.paid (((t.apply p us).set ⟨p, u.id⟩ .live).setLock ⟨p, u.id⟩ u.lock) p =
        f.paid (t.apply p us) p := by
      simp [Funding.paid, h1, sumFrom_append, sumFrom]
    simp only [Funding.balance, Party.other_other, out_congr h2, hpaid]
  | fulfill =>
    rw [hk] at hu
    dsimp only at hu
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    have hlive : ((t.apply p us).col p.other).get u.id = .live := by
      rw [sh.kept u.id hu.2]; exact hu.1
    exact balance_remove hlive (Or.inl rfl)
  | fail =>
    rw [hk] at hu
    dsimp only at hu
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    have hlive : ((t.apply p us).col p.other).get u.id = .live := by
      rw [sh.kept u.id hu.2]; exact hu.1
    exact balance_remove hlive (Or.inr rfl)

/-- **An update that passes the bound keeps the balances not negative.** -/
theorem nonneg_snoc {lim : Limits} {f : Funding} {p : Party} {t : Table} {us : List Update}
    {u : Update} (hc : t.Clean) (hv : Valid p t us) (hu : OkUpd p t us u)
    (hn : NonNeg f (t.apply p us)) (ho : offerOk lim f p t us u = true) :
    NonNeg f (t.apply p (us ++ [u])) := by
  have hb := balance_snoc (f := f) hc hv hu
  intro q
  by_cases hk : u.kind = .add
  · rcases Party.eq_or_other p q with rfl | rfl
    · simp only [offerOk, hk, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq] at ho
      have := ho.1.1.2
      omega
    · rw [hb.1 hk]; exact hn _
  · exact Int.le_trans (hn q) (hb.2 hk q)

/-! ## The invariant -/

/-- **The invariant of the bound.** The balances of the node's commitment,
of its record of the peer's, and of the table the turn's updates give over
its own commitment are not negative. -/
def AInv (f : Funding) (l : Ledger) : Prop :=
  NonNeg f l.loc.table ∧ NonNeg f l.rem.table ∧
  match l.turn with
  | .building us => NonNeg f (l.loc.table.apply .local us)
  | .signed us _ => NonNeg f (l.loc.table.apply .local us)
  | .revoked us => NonNeg f (l.loc.table.apply .local us)
  | .following us => NonNeg f (l.loc.table.apply .remote us)
  | _ => True

theorem admitted_send {lim : Limits} {f : Funding} {l : Ledger} {op : Op} {u : Update}
    (h : l.admitted lim f op ⟨none, [.update u]⟩ = true) :
    offerOk lim f .local l.loc.table l.turnUpdates u = true := by
  simp only [Ledger.admitted, Bool.and_eq_true] at h
  exact h.1

theorem admitted_receive {lim : Limits} {f : Funding} {l : Ledger} {u : Update} {s : Step}
    (h : l.admitted lim f (.receive (.update u)) s = true) :
    offerOk lim f .remote l.loc.table l.turnUpdates u = true := by
  simp only [Ledger.admitted, Bool.and_eq_true] at h
  exact h.2

theorem nonneg_empty (f : Funding) : NonNeg f Table.empty := by
  intro p
  cases p <;> simp [Funding.balance, Funding.out, Funding.paid, Funding.init, Table.empty,
    Table.col, sumFrom, Party.other]

theorem ainv_new (f : Funding) (lesser : Bool) : AInv f (Ledger.new lesser) := by
  refine ⟨nonneg_empty f, nonneg_empty f, ?_⟩
  cases lesser <;> trivial

theorem ainv_trans {lim : Limits} {f : Funding} {l l' : Ledger} {op : Op} {s : Step}
    (hw : WF l) (ha : AInv f l) (ht : Trans l op l' s)
    (hg : l.admitted lim f op s = true) : AInv f l' := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases ht with
  | propose _ us u hop htn hu =>
    have ho := admitted_send hg
    dsimp only at htn hu ho
    refine ⟨ha.1, ha.2.1, ?_⟩
    show NonNeg f (loc.table.apply .local (us ++ [u]))
    rcases htn with ⟨rfl, rfl⟩ | rfl
    · exact nonneg_snoc hw.1 .nil hu (by simpa [Table.apply] using ha.1) ho
    · exact nonneg_snoc hw.1 hw.2.2 hu ha.2.2 ho
  | sign us htn =>
    dsimp only at htn
    subst htn
    exact ha
  | request htn => exact ⟨ha.1, ha.2.1, trivial⟩
  | yieldTurn htn => exact ⟨ha.1, ha.2.1, trivial⟩
  | ignore => exact ha
  | takeTurn htn => exact ⟨ha.1, ha.2.1, trivial⟩
  | follow us u htn hu =>
    have ho := admitted_receive hg
    dsimp only at htn hu ho
    refine ⟨ha.1, ha.2.1, ?_⟩
    show NonNeg f (loc.table.apply .remote (us ++ [u]))
    rcases htn with ⟨⟨b, rfl⟩, rfl⟩ | rfl
    · exact nonneg_snoc hw.1 .nil hu (by simpa [Table.apply] using ha.1) ho
    · exact nonneg_snoc hw.1 hw.2.2 hu ha.2.2 ho
  | answer us m htn hm =>
    dsimp only at htn
    subst htn
    exact ⟨ha.2.2, ha.2.1, trivial⟩
  | finish us m htn hm =>
    dsimp only at htn
    subst htn
    exact ⟨ha.2.2, ha.2.1, trivial⟩
  | revokedBy us p htn =>
    dsimp only at htn
    subst htn
    obtain ⟨_, hrl, _, hpc, _⟩ := hw
    dsimp only at hrl hpc
    refine ⟨ha.1, ?_, ha.2.2⟩
    show NonNeg f p.commitment.table
    rw [hpc, hrl]
    exact ha.2.2
  | handed p htn =>
    dsimp only at htn
    subst htn
    obtain ⟨_, _, _, _, hpc, _⟩ := hw
    dsimp only at hpc
    refine ⟨ha.1, ?_, trivial⟩
    show NonNeg f p.commitment.table
    rw [hpc]
    exact ha.1
  | restart peer t msgs htn =>
    refine ⟨ha.1, ha.2.1, ?_⟩
    cases turn <;> dsimp only at htn
    case signed => rw [htn.1]; exact ha.2.2
    case revoked => rw [htn.1]; exact ha.2.2
    case answered => rw [htn.1]; trivial
    all_goals rcases htn.1 with rfl | rfl <;> trivial

/-- The invariant of the ledger and the invariant of the bound hold in
every state reachable with the bound. -/
theorem ainv_reachableA {lim : Limits} {f : Funding} {l : Ledger}
    (h : ReachableA lim f l) : WF l ∧ AInv f l := by
  induction h with
  | new lesser => exact ⟨wf_new lesser, ainv_new f lesser⟩
  | step op _ he ih =>
    obtain ⟨hex, hg⟩ := execA_ok he
    have ht := exec_trans hex
    exact ⟨wf_trans ih.1 ht, ainv_trans ih.1 ih.2 ht hg⟩

/-! ## The theorems -/

/-- **No balance is negative.** In every state reachable with the bound,
both balances of the node's commitment, of its record of the peer's
commitment and of its in-flight commitment are not negative. -/
theorem nonneg_reachableA {lim : Limits} {f : Funding} {l : Ledger}
    (h : ReachableA lim f l) :
    NonNeg f l.loc.table ∧ NonNeg f l.rem.table ∧
      ∀ p, l.inFlight = some p → NonNeg f p.commitment.table := by
  obtain ⟨hw, ha⟩ := ainv_reachableA h
  refine ⟨ha.1, ha.2.1, ?_⟩
  intro p hp
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases turn <;> simp only [Ledger.inFlight, reduceCtorEq] at hp
  case signed us p' =>
    cases hp
    obtain ⟨_, hrl, _, hpc, _⟩ := hw
    dsimp only at hrl hpc
    rw [hpc, hrl]
    exact ha.2.2
  case answered p' =>
    cases hp
    obtain ⟨_, _, _, _, hpc, _⟩ := hw
    dsimp only at hpc
    rw [hpc]
    exact ha.1

/-- A table whose balances are not negative conserves the opening balances,
counted in natural numbers. -/
theorem conserved_of_nonneg {f : Funding} {t : Table} (h : NonNeg f t) :
    (f.balance t .local).toNat + (f.balance t .remote).toNat + f.pending t =
      f.initLocal + f.initRemote := by
  have hc := conservation f t
  have h₁ := h .local
  have h₂ := h .remote
  omega

/-- **The total is conserved.** In every state reachable with the bound,
the two balances, as natural numbers, and the value locked in live HTLCs
add up to the two opening balances, in the node's commitment, in its record
of the peer's and in its in-flight commitment. -/
theorem conserved_reachableA {lim : Limits} {f : Funding} {l : Ledger}
    (h : ReachableA lim f l) :
    ∀ t, (t = l.loc.table ∨ t = l.rem.table ∨
        ∃ p, l.inFlight = some p ∧ t = p.commitment.table) →
      (f.balance t .local).toNat + (f.balance t .remote).toNat + f.pending t =
        f.initLocal + f.initRemote := by
  obtain ⟨h₁, h₂, h₃⟩ := nonneg_reachableA h
  rintro t (rfl | rfl | ⟨p, hp, rfl⟩)
  · exact conserved_of_nonneg h₁
  · exact conserved_of_nonneg h₂
  · exact conserved_of_nonneg (h₃ p hp)

/-! ## Each test of the bound refuses something

The run of `negative_balance_reachable` starts with an add the bound
refuses. Each theorem below is an add that one test of `offerOk` refuses
and the others accept, so each fails to build when its test is removed. -/

/-- Limits that bound nothing: no reserve, no minimum, and room for any
count and value. -/
def Limits.loose : Limits := ⟨fun _ => 0, fun _ => 0, fun _ => 100, fun _ => 1000⟩

/-- **The bound refuses the first step of the run to a negative balance.**
With an opening balance of 0 and HTLCs worth 1, the lesser node's add is
refused even with no reserve. -/
theorem refuses_negative :
    (Ledger.new true).execA .loose ⟨fun _ => 1, 0, 0⟩ (.add .hash) = .error .cannotAfford := rfl

/-- The same add, received from the peer, is refused. -/
theorem refuses_negative_received :
    (Ledger.new false).execA .loose ⟨fun _ => 1, 0, 0⟩ (.receive (.update ⟨.add, 0, .hash⟩)) =
      .error .cannotAfford := rfl

/-- An add the node can pay for is accepted. -/
theorem accepts_add :
    ((Ledger.new true).execA .loose ⟨fun _ => 1, 1, 0⟩ (.add .hash)).toBool = true := rfl

/-- An add of 0 is refused. -/
theorem refuses_zero :
    (Ledger.new true).execA .loose ⟨fun _ => 0, 1, 0⟩ (.add .hash) = .error .cannotAfford := rfl

/-- An add below the minimum is refused. -/
theorem refuses_below_minimum :
    (Ledger.new true).execA { Limits.loose with minimum := fun _ => 2 } ⟨fun _ => 1, 5, 0⟩
      (.add .hash) = .error .cannotAfford := rfl

/-- An add that would leave the sender below its reserve is refused. -/
theorem refuses_reserve :
    (Ledger.new true).execA { Limits.loose with reserve := fun _ => 1 } ⟨fun _ => 1, 1, 0⟩
      (.add .hash) = .error .cannotAfford := rfl

/-- An add past the count of live HTLCs is refused. -/
theorem refuses_count :
    (Ledger.new true).execA { Limits.loose with maxAccepted := fun _ => 0 } ⟨fun _ => 1, 5, 0⟩
      (.add .hash) = .error .cannotAfford := rfl

/-- An add past the value in flight is refused. -/
theorem refuses_in_flight :
    (Ledger.new true).execA { Limits.loose with maxInFlight := fun _ => 0 } ⟨fun _ => 1, 5, 0⟩
      (.add .hash) = .error .cannotAfford := rfl

end PqChannels.Ledger
