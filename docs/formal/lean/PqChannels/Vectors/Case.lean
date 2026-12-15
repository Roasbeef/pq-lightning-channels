import PqChannels.Ledger.Bounds

/-!
# The differential check: one recorded call

A `Case` is one call of a method of the Go package `ledger`, recorded by
`docs/formal/lean/gen`: the channel's limits and amounts, the ledger before,
the input, and what Go returned. `Case.pass` runs the Lean model with the
bound on offers, `Ledger.execA`, on the same ledger and input and compares.

The Lean ledger holds no amounts. The generator writes the amounts of a
recorded channel as a `Funding`: the two opening balances, and an amount for
every key, which the Go side gave every add of that key, so that the
function `Funding.amt` is the one the Go tables hold. The generator checks
on the Go side that every entry and every update of every recorded ledger
carries its key's amount. The ledgers below are written without amounts.
-/

namespace PqChannels.Ledger.Vectors

/-- A channel's amounts: an amount for each id of each offerer, from the
recording node's point of view, and the two opening balances. An id past
the end of its list is worth 0; no recorded add takes one. -/
def mkFunding (loc rem : List Nat) (initLocal initRemote : Nat) : Funding where
  amt k := (match k.offerer with
    | .local => loc
    | .remote => rem).getD k.id 0
  initLocal := initLocal
  initRemote := initRemote

/-- One value per party, the local party's first. -/
def perParty (v : Nat × Nat) : Party → Nat
  | .local => v.1
  | .remote => v.2

/-- A channel's limits, each as the local party's value and the remote
party's. -/
def mkLimits (reserve minimum maxAccepted maxInFlight : Nat × Nat) : Limits :=
  ⟨perParty reserve, perParty minimum, perParty maxAccepted, perParty maxInFlight⟩

/-- One recorded call. A successful result is the next ledger, whether the
step wrote to disk, and the messages it sent, and `bal` is what Go's
`Funding.Balance` gives for the next ledger's commitment, its record of the
peer's and its in-flight commitment, if any, each as the local balance and
then the remote one. The generator checks on the Go side that a step that
writes, writes the next ledger's persisted state. -/
structure Case where
  lim : Limits
  fund : Funding
  before : Ledger
  op : Op
  want : Except AmtErr (Ledger × Bool × List Msg)
  bal : List Int

/-- The balances of a ledger's commitments, in the order of `Case.bal`. -/
def balances (f : Funding) (l : Ledger) : List Int :=
  let ts := [l.loc.table, l.rem.table] ++
    (match l.inFlight with
      | some p => [p.commitment.table]
      | none => [])
  ts.flatMap fun t => [f.balance t .local, f.balance t .remote]

/-- The model agrees with the recorded result: the same error, or the same
next ledger, the same messages, a write of the next ledger's persisted state
exactly when Go wrote, and the same balances. -/
def Case.pass (c : Case) : Bool :=
  match c.before.execA c.lim c.fund c.op, c.want with
  | .error e, .error e' => e == e'
  | .ok (l, s), .ok (l', wrote, msgs) =>
    l == l' && s.send == msgs &&
      s.persist == (if wrote then some l.restore else none) &&
      balances c.fund l == c.bal
  | _, _ => false

/-- The indices of the cases the model disagrees with. -/
def failures (cases : Array Case) : List Nat :=
  (List.range cases.size).filter fun i =>
    match cases[i]? with
    | some c => !c.pass
    | none => true

end PqChannels.Ledger.Vectors
