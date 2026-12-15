import PqChannels.Ledger.Properties

/-!
# Amounts: an accounting beside the ledger model

The ledger model holds no amounts: an HTLC is an id with a status. The Go
package `ledger` has carried an amount on each entry since 2026-12-14, and
the differential check compares its balances with `Funding.balance` below;
the model keeps the amounts in `Funding`, beside the ledger, so that the
ledger's theorems are unchanged.

What this file does is fix one accounting of a table, given an amount for each
HTLC and the two opening balances, and prove two things about it. The
accounting conserves value for every table, reachable or not, so conservation
does not depend on any rule of the protocol. And under the ledger's rules
alone balances can go negative in reachable states, because no ledger rule
looks at an amount: `Add` succeeds whatever the HTLC is worth.

`Bounds.lean` adds BOLT 2's bound on an offer as a layer over the ledger and
proves that with it no balance of a reachable state is negative. Against that
layer, `negative_balance_reachable` is the mutant with the bound removed: its
first step is the add that `refuses_negative` shows the bound refuses.
-/

namespace PqChannels.Ledger

/-- Amounts for a channel: what each HTLC is worth and what each side starts
with. Go's `Funding` holds the opening balances, and each Go table entry
holds its HTLC's amount. -/
structure Funding where
  amt : HtlcKey → Nat
  initLocal : Nat
  initRemote : Nat

/-- The sum of `amt i` over the entries of a column whose status satisfies
`pred`, where the first entry has id `i`. -/
def sumFrom (amt : Nat → Nat) (pred : Status → Bool) : Nat → Col → Nat
  | _, [] => 0
  | i, s :: c => (if pred s then amt i else 0) + sumFrom amt pred (i + 1) c

/-- What has left the offerer's balance: its live and fulfilled HTLCs. -/
def Funding.out (f : Funding) (t : Table) (p : Party) : Nat :=
  sumFrom (fun i => f.amt ⟨p, i⟩) (fun s => s == .live || s == .fulfilled) 0
    (t.col p)

/-- What is locked in the offerer's live HTLCs. -/
def Funding.locked (f : Funding) (t : Table) (p : Party) : Nat :=
  sumFrom (fun i => f.amt ⟨p, i⟩) (fun s => s == .live) 0 (t.col p)

/-- What the offerer's fulfilled HTLCs paid to the other party. -/
def Funding.paid (f : Funding) (t : Table) (p : Party) : Nat :=
  sumFrom (fun i => f.amt ⟨p, i⟩) (fun s => s == .fulfilled) 0 (t.col p)

/-- A party's opening balance. -/
def Funding.init (f : Funding) : Party → Nat
  | .local => f.initLocal
  | .remote => f.initRemote

/-- A party's balance in a commitment with table `t`: its opening balance,
less what it offered and has not had failed back, plus what the other party's
fulfilled HTLCs paid it. An integer, so that a shortfall shows. -/
def Funding.balance (f : Funding) (t : Table) (p : Party) : Int :=
  (f.init p : Int) - f.out t p + f.paid t p.other

/-- The total locked in live HTLCs of both parties. -/
def Funding.pending (f : Funding) (t : Table) : Nat :=
  f.locked t .local + f.locked t .remote

theorem sumFrom_split (amt : Nat → Nat) (i : Nat) (c : Col) :
    sumFrom amt (fun s => s == .live || s == .fulfilled) i c =
      sumFrom amt (fun s => s == .live) i c +
        sumFrom amt (fun s => s == .fulfilled) i c := by
  induction c generalizing i with
  | nil => rfl
  | cons s c ih =>
    simp only [sumFrom, ih]
    cases s <;> simp <;> omega

/-- **Conservation, for this accounting.** For every table, the two balances
and the value locked in live HTLCs add up to the two opening balances. -/
theorem conservation (f : Funding) (t : Table) :
    f.balance t .local + f.balance t .remote + (f.pending t : Int) =
      (f.initLocal : Int) + f.initRemote := by
  have h₁ : f.out t .local = f.locked t .local + f.paid t .local :=
    sumFrom_split _ _ _
  have h₂ : f.out t .remote = f.locked t .remote + f.paid t .remote :=
    sumFrom_split _ _ _
  simp only [Funding.balance, Funding.pending, Funding.init, Party.other]
  omega

/-- **Balances are not kept non-negative by the ledger's rules alone.** With
an opening balance of 0 and HTLCs worth 1, the lesser node adds an HTLC,
signs, and receives the revocation; the peer's commitment then has the node's
balance at -1. Every step is one the ledger accepts. This is the mutant of
`Bounds.lean` with the bound on an offer removed. -/
theorem negative_balance_reachable :
    ∃ (f : Funding) (l : Ledger),
      Reachable l ∧ f.balance l.rem.table .local < 0 := by
  let f : Funding := ⟨fun _ => 1, 0, 0⟩
  let l₀ := Ledger.new true
  have r₀ : Reachable l₀ := .new true
  let u : Update := ⟨.add, 0, .hash⟩
  have r₁ := Reachable.step (s := ⟨none, [.update u]⟩) (.add .hash) r₀
    (l' := { l₀ with turn := .building [u] }) rfl
  have r₂ := Reachable.step .sign r₁
    (l' := afterSign { l₀ with turn := .building [u] } [u])
    (s := (afterSign { l₀ with turn := .building [u] } [u]).persisted
      [.commitSig (pendingSign { l₀ with turn := .building [u] } [u]).sig])
    rfl
  have r₃ := Reachable.step (.receive (.revokeAndAck 0)) r₂
    (l' := ⟨true, ⟨0, Table.empty⟩, ⟨1, ⟨[.live], [], [.hash], []⟩⟩,
      .revoked [u]⟩)
    (s := (⟨true, ⟨0, Table.empty⟩, ⟨1, ⟨[.live], [], [.hash], []⟩⟩,
      .revoked [u]⟩ : Ledger).persisted [])
    rfl
  exact ⟨f, _, r₃, by decide⟩

end PqChannels.Ledger
