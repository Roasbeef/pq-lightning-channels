/-!
# The ledger's types

A hand-written model of the types of the Go package `ledger`
(`ledger/types.go`, `turn.go`, `messages.go`, `restore.go`, `errors.go`). Each
definition names the Go declaration it stands for. The README lists where the
two differ; the main one is the table, which is a Go map and here a pair of
lists.
-/

namespace PqChannels.Ledger

/-- Go `Party`: one side of the channel as seen by the node the ledger
belongs to. -/
inductive Party
  | local
  | remote
  deriving DecidableEq, Repr

/-- Go `Party.Other`. -/
def Party.other : Party → Party
  | .local => .remote
  | .remote => .local

/-- Go `Status`: the state of an HTLC in a commitment. -/
inductive Status
  | absent
  | live
  | fulfilled
  | failed
  deriving DecidableEq, Repr

/-- Go `HtlcKey`: the offerer and the id in the offerer's sequence of adds. It
names an HTLC or a PTLC; the entry's `LockKind` says which. -/
structure HtlcKey where
  offerer : Party
  id : Nat
  deriving DecidableEq, Repr

/-- The statuses of one party's HTLCs, by id. An id past the end is absent. -/
abbrev Col := List Status

/-- The status at an id. -/
def Col.get (c : Col) (i : Nat) : Status := c.getD i .absent

/-- Set the status at an id. An id past the end pads the gap with absent
entries, which is how a Go map with a missing key reads. -/
def Col.put (c : Col) (i : Nat) (s : Status) : Col :=
  if i < c.length then c.set i s
  else c ++ List.replicate (i - c.length) .absent ++ [s]

/-- The number of ids the column holds. -/
def Col.nextId (c : Col) : Nat := c.countP (fun s => s != .absent)

/-- Go `LockKind`: how an entry is locked, by a payment hash (an HTLC) or by a
point (a PTLC). No rule depends on it. -/
inductive LockKind
  | hash
  | point
  deriving DecidableEq, Repr

/-- The lock kinds of one party's entries, by id. An id past the end reads as
`hash`, which is the Go zero value of `LockKind`. -/
abbrev LockCol := List LockKind

/-- The lock kind at an id. -/
def LockCol.get (c : LockCol) (i : Nat) : LockKind := c.getD i .hash

/-- Set the lock kind at an id, padding a gap with `hash`. -/
def LockCol.put (c : LockCol) (i : Nat) (k : LockKind) : LockCol :=
  if i < c.length then c.set i k
  else c ++ List.replicate (i - c.length) .hash ++ [k]

/-- Go `Table`: the HTLCs and PTLCs a commitment holds, with their statuses
and lock kinds. The Go type is a map from `HtlcKey` to a status and a lock
kind that never stores `Absent`. Here it is one column of statuses and one of
lock kinds per offerer. -/
structure Table where
  loc : Col
  rem : Col
  locLocks : LockCol
  remLocks : LockCol
  deriving DecidableEq, Repr

/-- The empty table. -/
def Table.empty : Table := ⟨[], [], [], []⟩

/-- The column of one offerer. -/
def Table.col (t : Table) : Party → Col
  | .local => t.loc
  | .remote => t.rem

/-- Go `Table.Status`. -/
def Table.status (t : Table) (k : HtlcKey) : Status := (t.col k.offerer).get k.id

/-- Go `Table.NextID`: the number of HTLCs the party has offered. -/
def Table.nextId (t : Table) (p : Party) : Nat := (t.col p).nextId

/-- Go `Table.with`: set a status and keep the lock kind. -/
def Table.set (t : Table) (k : HtlcKey) (s : Status) : Table :=
  match k.offerer with
  | .local => { t with loc := t.loc.put k.id s }
  | .remote => { t with rem := t.rem.put k.id s }

/-- The lock column of one offerer. -/
def Table.lockCol (t : Table) : Party → LockCol
  | .local => t.locLocks
  | .remote => t.remLocks

/-- Go `Table.Lock`. -/
def Table.lock (t : Table) (k : HtlcKey) : LockKind :=
  (t.lockCol k.offerer).get k.id

/-- The lock half of Go `Table.set` with a new entry: set a lock kind and keep
the status. -/
def Table.setLock (t : Table) (k : HtlcKey) (x : LockKind) : Table :=
  match k.offerer with
  | .local => { t with locLocks := t.locLocks.put k.id x }
  | .remote => { t with remLocks := t.remLocks.put k.id x }

/-- Go `UpdateKind`. -/
inductive UpdateKind
  | add
  | fulfill
  | fail
  deriving DecidableEq, Repr

/-- Go `Update`: one update of a turn. `lock` is the lock kind of the entry an
add creates; a removal does not read it. -/
structure Update where
  kind : UpdateKind
  id : Nat
  lock : LockKind
  deriving DecidableEq, Repr

/-- One iteration of the loop in Go `Table.apply`. An add creates a live entry
with the add's lock kind; a removal sets a status and keeps the lock kind. -/
def Table.apply1 (sender : Party) (t : Table) (u : Update) : Table :=
  match u.kind with
  | .add => (t.set ⟨sender, u.id⟩ .live).setLock ⟨sender, u.id⟩ u.lock
  | .fulfill => t.set ⟨sender.other, u.id⟩ .fulfilled
  | .fail => t.set ⟨sender.other, u.id⟩ .failed

/-- Go `Table.apply`: the table after the sender's updates, in order. -/
def Table.apply (t : Table) (sender : Party) (us : List Update) : Table :=
  us.foldl (Table.apply1 sender) t

/-- Go `Commitment`. -/
structure Commitment where
  height : Nat
  table : Table
  deriving DecidableEq, Repr

/-- Go `Digest`. The Go value is a string that names the owner and the HTLC
offerers by node id order ("first" is the lesser node id) and lists the
height and every held entry with its status and lock kind. This structure
holds the same facts. -/
structure Digest where
  ownerFirst : Bool
  height : Nat
  first : Col
  second : Col
  firstLocks : LockCol
  secondLocks : LockCol
  deriving DecidableEq, Repr

/-- Go `Commitment.digest`, with `nodeName` and `canonical` folded in: a
party is "first" exactly when it is local to the lesser node. -/
def Commitment.digest (c : Commitment) (owner : Party) (lesser : Bool) :
    Digest where
  ownerFirst := (owner == Party.local) == lesser
  height := c.height
  first := if lesser then c.table.loc else c.table.rem
  second := if lesser then c.table.rem else c.table.loc
  firstLocks := if lesser then c.table.locLocks else c.table.remLocks
  secondLocks := if lesser then c.table.remLocks else c.table.locLocks

/-- Go `InFlight`: a commitment signed for the peer and not yet revoked, with
the digest that was signed. -/
structure InFlight where
  commitment : Commitment
  digest : Digest
  deriving DecidableEq, Repr

/-- Go `Turn`, the sealed sum of the seven phases with their data. -/
inductive Turn
  | holdIdle
  | building (updates : List Update)
  | signed (updates : List Update) (pending : InFlight)
  | revoked (updates : List Update)
  | waitIdle (requested : Bool)
  | following (updates : List Update)
  | answered (pending : InFlight)
  deriving DecidableEq, Repr

/-- Go `CommitmentSigned`. -/
structure CommitSig where
  height : Nat
  digest : Digest
  verified : Bool
  deriving DecidableEq, Repr

/-- Go `ChannelReestablish`. -/
structure Reest where
  nextCommitmentNumber : Nat
  nextRevocationNumber : Nat
  turnUnfinished : Bool
  deriving DecidableEq, Repr

/-- Go `Message`, the sealed sum of peer messages. -/
inductive Msg
  | update (u : Update)
  | commitSig (m : CommitSig)
  | revokeAndAck (height : Nat)
  | noop
  | yield
  | reestablish (m : Reest)
  deriving DecidableEq, Repr

/-- Go `InFlight.sig`. -/
def InFlight.sig (f : InFlight) : CommitSig :=
  ⟨f.commitment.height, f.digest, true⟩

/-- Go `Persisted`, the sealed sum of what is written about the turn. -/
inductive Persisted
  | atRest
  | holderSigned (updates : List Update) (pending : InFlight)
  | holderRevoked (updates : List Update)
  | responderAnswered (pending : InFlight)
  deriving DecidableEq, Repr

/-- Go `Restored`: what a node has on disk. -/
structure Restored where
  lesser : Bool
  loc : Commitment
  rem : Commitment
  turn : Persisted
  deriving DecidableEq, Repr

/-- Go `Ledger`: one node's state. -/
structure Ledger where
  lesser : Bool
  loc : Commitment
  rem : Commitment
  turn : Turn
  deriving DecidableEq, Repr

/-- Go `Step`: what to write, then what to send. -/
structure Step where
  persist : Option Restored
  send : List Msg
  deriving DecidableEq, Repr

/-- The reasons of Go's `Err...` values, in the order of `errors.go`. -/
inductive Reason
  | notHolder
  | alreadySigned
  | nothingToSign
  | holder
  | turnInProgress
  | requestOutstanding
  | outOfTurn
  | emptyTurn
  | badHtlcId
  | notRemovable
  | alreadyRemoved
  | wrongHeight
  | wrongDigest
  | badSignature
  | unexpectedRevocation
  | wrongRevocation
  | unexpectedYield
  | unexpectedReestablish
  | cannotSync
  deriving DecidableEq, Repr

/-- Go's two error types: a `*Refusal` of a local command and a `*Violation`
by the peer. -/
inductive Err
  | refuse (r : Reason)
  | violate (r : Reason)
  deriving DecidableEq, Repr

/-- Go `SyncPlan`, the sealed sum of what a node does after
`channel_reestablish`. -/
inductive SyncPlan
  | resume
  | await
  | replayTurn (updates : List Update) (sig : CommitSig)
  | resendRevocation (height : Nat)
  | resendAnswer (revocation : Option Nat) (sig : Option CommitSig)
  deriving DecidableEq, Repr

/-- Go `SyncPlan.Messages`. -/
def SyncPlan.messages : SyncPlan → List Msg
  | .resume => []
  | .await => []
  | .replayTurn us sig => us.map Msg.update ++ [Msg.commitSig sig]
  | .resendRevocation h => [Msg.revokeAndAck h]
  | .resendAnswer r s =>
    (match r with | some h => [Msg.revokeAndAck h] | none => []) ++
    (match s with | some m => [Msg.commitSig m] | none => [])

end PqChannels.Ledger
