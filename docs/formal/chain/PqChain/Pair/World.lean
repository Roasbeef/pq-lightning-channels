import PqChannels.Ledger.Trans

/-!
  # Two nodes and the network between them

  Every theorem of `docs/formal/lean` is about one node's ledger. This
  module puts two ledgers of that model side by side, with nothing copied,
  and joins them by a network, so that the turn protocol's properties
  between the nodes can be stated (`PqChain.Pair.Props`) and proved over
  every behaviour.

  ## The world

  A `World` is two ledgers, `x` and `y`, the messages in flight to each,
  whether the connection is up, and whether a node has failed the channel.
  A message a node sends goes to the end of the queue to its peer, and a
  node receives from the front of its own queue. This is the network the
  spec assumes: BOLT 8's transport delivers the messages of one connection
  in order and does not lose them while the connection is up, and nothing
  orders the two directions, so a step may deliver the next message of
  either queue at any time, or let any other step happen first. That is
  the only reordering the model allows.

  The steps, each by one node or by the link:

  | Step | Needs | Does |
  |---|---|---|
  | `cmd` | up | a local command (`add`, `fulfill`, `fail`, `sign`, `requestTurn`) that the ledger accepts; its messages are queued |
  | `recv` | up, a message in the node's queue | the ledger receives it; its messages are queued |
  | `reject` | up, a message in the node's queue | the ledger rejects it; the channel fails |
  | `cut` | up | the connection is lost, and every message in flight with it |
  | `link` | down | both nodes restart from disk, exchange `channel_reestablish`, and queue the messages of their plans |
  | `linkFail` | down | a node's `channel_reestablish` check fails; the channel fails |

  A crash of a node is a `cut`. A node continues from its persisted state
  after any disconnection (rule E1, and the owner's ruling on issue 23 that
  a driver handles a lost connection as a crash), and the ledger model's
  `exec (.reconnect peer)` restarts from `restore`, which is the node's
  disk by `persist_discipline`. So a crash and a cut differ only in what
  the node keeps in memory, which `link` discards in both cases. A crash
  while the connection is down changes nothing.

  A step on `x` is an `XStep`; a step on `y` is an `XStep` of the world with
  the two nodes swapped (`World.swap`), so every rule is written once.

  ## What is not modelled

  * A corrupted or forged message. Both nodes are honest; the only way to
    fail is a rejection by one of them, and theorem `never_fails` of
    `PqChain.Pair.Props` says that no reachable world has one. The TLA+
    model also corrupts a signature in flight (`MaxCorrupt`); here no step
    does.
  * Amounts, fees and the BOLT 2 checks on them, as in the ledger model.
  * The bytes. `PqChain.Pair.Wired` runs the same steps over queues of
    encoded messages.
-/

namespace PqChannels.Ledger

/-! ## The peer's view of a table -/

/-- The same table seen from the other node: what is local to one node is
remote to the other. -/
def Table.flip (t : Table) : Table := ⟨t.rem, t.loc, t.remLocks, t.locLocks⟩

/-- The same commitment seen from the other node. -/
def Commitment.flip (c : Commitment) : Commitment := ⟨c.height, c.table.flip⟩

@[simp] theorem Table.flip_flip (t : Table) : t.flip.flip = t := rfl

@[simp] theorem Commitment.flip_flip (c : Commitment) : c.flip.flip = c := rfl

@[simp] theorem Commitment.flip_height (c : Commitment) : c.flip.height = c.height := rfl

@[simp] theorem Commitment.flip_table (c : Commitment) : c.flip.table = c.table.flip := rfl

@[simp] theorem Party.other_other (p : Party) : p.other.other = p := by cases p <;> rfl

@[simp] theorem Table.flip_empty : Table.empty.flip = Table.empty := rfl

/-- A party's column of the flipped table is the other party's column. -/
@[simp] theorem Table.col_flip (t : Table) (p : Party) : t.flip.col p = t.col p.other := by
  cases p <;> rfl

/-- A status in the flipped table is the status of the other party's entry. -/
theorem Table.status_flip (t : Table) (p : Party) (i : Nat) :
    t.flip.status ⟨p, i⟩ = t.status ⟨p.other, i⟩ := by
  simp [Table.status]

/-- A party's next id in the flipped table is the other party's next id. -/
theorem Table.nextId_flip (t : Table) (p : Party) : t.flip.nextId p = t.nextId p.other := by
  simp [Table.nextId]

theorem Table.flip_set (t : Table) (p : Party) (i : Nat) (s : Status) :
    (t.set ⟨p, i⟩ s).flip = t.flip.set ⟨p.other, i⟩ s := by
  cases p <;> rfl

theorem Table.flip_setLock (t : Table) (p : Party) (i : Nat) (k : LockKind) :
    (t.setLock ⟨p, i⟩ k).flip = t.flip.setLock ⟨p.other, i⟩ k := by
  cases p <;> rfl

theorem Table.flip_apply1 (p : Party) (t : Table) (u : Update) :
    (Table.apply1 p t u).flip = Table.apply1 p.other t.flip u := by
  obtain ⟨kind, id, lock⟩ := u
  cases kind <;> simp [Table.apply1, Table.flip_set, Table.flip_setLock]

/-- **A turn's updates, applied in the other node's view**, give the other
node's view of the result: the sender is remote there. -/
theorem Table.flip_apply (t : Table) (p : Party) (us : List Update) :
    (t.apply p us).flip = t.flip.apply p.other us := by
  induction us generalizing t with
  | nil => rfl
  | cons u us ih =>
    simp only [Table.apply, List.foldl_cons] at ih ⊢
    rw [ih, Table.flip_apply1]

/-- **The digest does not depend on whose view it is computed in**: a
commitment's digest for an owner is the digest of the flipped commitment
for the other party, computed by the other node. -/
theorem Commitment.digest_flip (c : Commitment) (o : Party) (b : Bool) :
    c.flip.digest o.other (!b) = c.digest o b := by
  obtain ⟨h, ⟨l, r, ll, rl⟩⟩ := c
  cases o <;> cases b <;> rfl

/-! ## Valid turns -/

/-- A prefix of a valid turn is valid. -/
theorem Valid.prefix {p : Party} {t : Table} {xs ys : List Update} (h : Valid p t (xs ++ ys)) :
    Valid p t xs := by
  have key : ∀ zs, Valid p t zs → ∀ xs ys : List Update, zs = xs ++ ys → Valid p t xs := by
    intro zs hz
    induction hz with
    | nil =>
      intro xs ys e
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 e.symm
      exact .nil
    | snoc hv hu ih =>
      rename_i us u
      intro xs ys e
      rcases List.eq_nil_or_concat ys with rfl | ⟨ys', y, rfl⟩
      · rw [List.append_nil] at e
        exact e ▸ Valid.snoc hv hu
      · rw [List.concat_eq_append, ← List.append_assoc] at e
        exact ih xs ys' (List.append_inj' e rfl).1
  exact key _ h xs ys rfl

/-- The check an update passed when it was appended to a valid turn. -/
theorem Valid.last {p : Party} {t : Table} {xs : List Update} {u : Update}
    (h : Valid p t (xs ++ [u])) : OkUpd p t xs u := by
  generalize e : xs ++ [u] = zs at h
  cases h with
  | nil => exact absurd e (by simp)
  | snoc _ hu =>
    obtain ⟨rfl, h2⟩ := List.append_inj' e rfl
    cases h2
    exact hu

/-- **A check passed in one node's view passes in the other's**: an update
of the local party, checked against a table, passes the remote party's
check against the flipped table. -/
theorem OkUpd.flip {t : Table} {us : List Update} {u : Update} (h : OkUpd .local t us u) :
    OkUpd .remote t.flip us u := by
  obtain ⟨kind, id, lock⟩ := u
  cases kind <;> simp only [OkUpd] at h ⊢
  · have e := Table.flip_apply t .local us
    simp only [Party.other] at e
    rw [← e, Table.nextId_flip]; exact h
  · rw [Table.status_flip]; exact h
  · rw [Table.status_flip]; exact h

/-! ## Turns -/

/-- The phases in which a node holds the turn: `HoldIdle`, `Building`,
`Signed` and `Revoked`, the TLA+ model's `HolderPhases`. -/
def Turn.holds : Turn → Bool
  | .holdIdle => true
  | .building _ => true
  | .signed _ _ => true
  | .revoked _ => true
  | _ => false

/-- The resting phases, `HoldIdle` and `WaitIdle`, the TLA+ model's
`Resting`. -/
def Turn.rests : Turn → Bool
  | .holdIdle => true
  | .waitIdle _ => true
  | _ => false

end PqChannels.Ledger

namespace PqChain.Pair

open PqChannels.Ledger

/-! ## The world -/

/-- **Two nodes and the network.** `toX` is the queue of messages in flight
to `x`, front first. -/
structure World where
  /-- One node's ledger. -/
  x : Ledger
  /-- The other node's ledger. -/
  y : Ledger
  /-- The messages in flight to `x`. -/
  toX : List Msg
  /-- The messages in flight to `y`. -/
  toY : List Msg
  /-- Whether the connection is up. -/
  up : Bool
  /-- Whether a node has failed the channel. -/
  failed : Bool
  deriving DecidableEq, Repr

/-- The same world with the two nodes' names exchanged. -/
def World.swap (w : World) : World := ⟨w.y, w.x, w.toY, w.toX, w.up, w.failed⟩

@[simp] theorem World.swap_swap (w : World) : w.swap.swap = w := rfl

@[simp] theorem World.swap_x (w : World) : w.swap.x = w.y := rfl
@[simp] theorem World.swap_y (w : World) : w.swap.y = w.x := rfl
@[simp] theorem World.swap_toX (w : World) : w.swap.toX = w.toY := rfl
@[simp] theorem World.swap_toY (w : World) : w.swap.toY = w.toX := rfl
@[simp] theorem World.swap_up (w : World) : w.swap.up = w.up := rfl
@[simp] theorem World.swap_failed (w : World) : w.swap.failed = w.failed := rfl

/-- A new channel (rule G1): `x` is the node with the lesser node id and
holds the turn, nothing is in flight and the connection is up. -/
def World.init : World :=
  ⟨Ledger.new true, Ledger.new false, [], [], true, false⟩

/-- A local command: the inputs of the ledger that do not come from the
peer. -/
inductive Cmd where
  | add (lock : LockKind)
  | fulfill (id : Nat)
  | fail (id : Nat)
  | sign
  | requestTurn
  deriving DecidableEq, Repr

/-- The ledger input of a command. -/
def Cmd.op : Cmd → Op
  | .add lock => .add lock
  | .fulfill id => .fulfill id
  | .fail id => .fail id
  | .sign => .sign
  | .requestTurn => .requestTurn

/-- What kind of step was taken, for the fairness conditions of
`PqChain.Pair.Live`. -/
inductive Kind where
  | cmd (c : Cmd)
  | recv
  | cut
  | link
  deriving DecidableEq, Repr

/-- The `channel_reestablish` a node sends: the one its disk gives (rule
E2). -/
def reest (l : Ledger) : Reest := l.restore.channelReestablish

/-- **A step of node `x`, or of the link.** Every step needs a channel that
has not failed. -/
inductive XStep : World → Kind → World → Prop
  /-- `x` runs a local command that its ledger accepts. -/
  | cmd (w : World) (c : Cmd) (l : Ledger) (s : Step) (hup : w.up = true)
      (hok : w.failed = false) (h : w.x.exec c.op = .ok (l, s)) :
      XStep w (.cmd c) { w with x := l, toY := w.toY ++ s.send }
  /-- `x` receives the next message in flight to it, and accepts it. -/
  | recv (w : World) (m : Msg) (rest : List Msg) (l : Ledger) (s : Step)
      (hup : w.up = true) (hok : w.failed = false) (hq : w.toX = m :: rest)
      (h : w.x.exec (.receive m) = .ok (l, s)) :
      XStep w .recv { w with x := l, toX := rest, toY := w.toY ++ s.send }
  /-- `x` receives the next message in flight to it, and rejects it: the
  channel fails. -/
  | reject (w : World) (m : Msg) (rest : List Msg) (e : Err)
      (hup : w.up = true) (hok : w.failed = false) (hq : w.toX = m :: rest)
      (h : w.x.exec (.receive m) = .error e) :
      XStep w .recv { w with toX := rest, failed := true }
  /-- The connection is lost, or a node crashes: every message in flight is
  lost. -/
  | cut (w : World) (hup : w.up = true) (hok : w.failed = false) :
      XStep w .cut { w with up := false, toX := [], toY := [] }
  /-- The connection comes back: each node restarts from its disk, takes
  the other's `channel_reestablish`, and sends the messages of its plan. -/
  | link (w : World) (lx ly : Ledger) (sx sy : Step) (hdown : w.up = false)
      (hok : w.failed = false)
      (hx : w.x.exec (.reconnect (reest w.y)) = .ok (lx, sx))
      (hy : w.y.exec (.reconnect (reest w.x)) = .ok (ly, sy)) :
      XStep w .link ⟨lx, ly, sy.send, sx.send, true, false⟩
  /-- The connection comes back and a node cannot reestablish: the channel
  fails. -/
  | linkFail (w : World) (hdown : w.up = false) (hok : w.failed = false)
      (h : (∀ p, w.x.exec (.reconnect (reest w.y)) ≠ .ok p) ∨
        (∀ p, w.y.exec (.reconnect (reest w.x)) ≠ .ok p)) :
      XStep w .link { w with failed := true }

/-- Which node a step is taken by. A `cut` or a `link` is the same step on
either side. -/
inductive Side where
  | x
  | y
  deriving DecidableEq, Repr

/-- The other node. -/
def Side.other : Side → Side
  | .x => .y
  | .y => .x

/-- A node's ledger. -/
def World.node (w : World) : Side → Ledger
  | .x => w.x
  | .y => w.y

/-- The queue of messages in flight to a node. -/
def World.inbox (w : World) : Side → List Msg
  | .x => w.toX
  | .y => w.toY

/-- **A step of the world**: a step of `x`, or a step of `y`, which is a
step of `x` in the swapped world. -/
def Step (w : World) : Side × Kind → World → Prop
  | (.x, k), w' => XStep w k w'
  | (.y, k), w' => XStep w.swap k w'.swap

/-- **The reachable worlds**: those a new channel reaches by any steps. -/
inductive Reach : World → Prop
  | init : Reach World.init
  | step {w w' : World} (a : Side × Kind) : Reach w → Step w a w' → Reach w'

/-- A `cut` taken on the swapped world is a `cut` of the world. -/
theorem XStep.cut_swap {w w' : World} (h : XStep w.swap .cut w') : XStep w .cut w'.swap := by
  cases h with
  | cut hup hok => exact XStep.cut w hup hok

/-- A `link` taken on the swapped world is a `link` of the world, with
the result swapped. -/
theorem XStep.link_swap {w w' : World} (h : XStep w.swap .link w') : XStep w .link w'.swap := by
  cases h with
  | link lx ly sx sy hdown hok hx hy => exact XStep.link w ly lx sy sx hdown hok hy hx
  | linkFail hdown hok h => exact XStep.linkFail w hdown hok h.symm

end PqChain.Pair
