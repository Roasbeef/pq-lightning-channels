import PqChannels.Ledger.Model

/-!
# The differential check: one recorded call

A `Case` is one call of a method of the Go package `ledger`, recorded by
`docs/formal/lean/gen`: the ledger before, the input, and what Go returned.
`Case.pass` runs the Lean model on the same ledger and input and compares.
-/

namespace PqChannels.Ledger.Vectors

/-- One recorded call. A successful result is the next ledger, whether the
step wrote to disk, and the messages it sent. The generator checks on the Go
side that a step that writes, writes the next ledger's persisted state. -/
structure Case where
  before : Ledger
  op : Op
  want : Except Err (Ledger × Bool × List Msg)

/-- The model agrees with the recorded result: the same error, or the same
next ledger, the same messages, and a write of the next ledger's persisted
state exactly when Go wrote. -/
def Case.pass (c : Case) : Bool :=
  match c.before.exec c.op, c.want with
  | .error e, .error e' => e == e'
  | .ok (l, s), .ok (l', wrote, msgs) =>
    l == l' && s.send == msgs &&
      s.persist == (if wrote then some l.restore else none)
  | _, _ => false

/-- The indices of the cases the model disagrees with. -/
def failures (cases : Array Case) : List Nat :=
  (List.range cases.size).filter fun i =>
    match cases[i]? with
    | some c => !c.pass
    | none => true

end PqChannels.Ledger.Vectors
