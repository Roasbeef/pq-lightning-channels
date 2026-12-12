import PqChannels.Ledger.Types

/-!
# The ledger's operations

A hand-written model of the methods of the Go package `ledger`
(`ledger/ledger.go` and `ledger/restore.go`). Every function returns the new
ledger and its `Step`, or the error the Go method returns; on an error the Go
method returns its receiver unchanged, which the model leaves implicit.
-/

namespace PqChannels.Ledger

/-- The result of a ledger method. -/
abbrev Result := Except Err (Ledger × Step)

/-- Go `New` (rule G1). -/
def Ledger.new (lesser : Bool) : Ledger where
  lesser := lesser
  loc := ⟨0, Table.empty⟩
  rem := ⟨0, Table.empty⟩
  turn := if lesser then .holdIdle else .waitIdle false

/-- Go `Ledger.Restore`. -/
def Ledger.restore (l : Ledger) : Restored where
  lesser := l.lesser
  loc := l.loc
  rem := l.rem
  turn := match l.turn with
    | .signed us p => .holderSigned us p
    | .revoked us => .holderRevoked us
    | .answered p => .responderAnswered p
    | _ => .atRest

/-- Go `Ledger.persisted`: a step that writes the ledger's state and then
sends. -/
def Ledger.persisted (l : Ledger) (msgs : List Msg) : Step :=
  ⟨some l.restore, msgs⟩

/-- Go `Ledger.InFlight`. -/
def Ledger.inFlight (l : Ledger) : Option InFlight :=
  match l.turn with
  | .signed _ p => some p
  | .answered p => some p
  | _ => none

/-- Go `Ledger.holderUpdates` (rule U1). -/
def Ledger.holderUpdates (l : Ledger) : Except Err (List Update) :=
  match l.turn with
  | .holdIdle => .ok []
  | .building us => .ok us
  | .signed _ _ => .error (.refuse .alreadySigned)
  | .revoked _ => .error (.refuse .alreadySigned)
  | _ => .error (.refuse .notHolder)

/-- The test of the `slices.ContainsFunc` call in Go `removable`: the turn
already removes the HTLC with this id. -/
def removedIn (us : List Update) (id : Nat) : Bool :=
  us.any fun u => u.kind != .add && u.id == id

/-- Go `Ledger.removable` (rules U3 and U6). -/
def Ledger.removable (l : Ledger) (k : HtlcKey) (us : List Update) :
    Except Reason Unit :=
  if l.loc.table.status k ≠ .live ∨ l.rem.table.status k ≠ .live then
    .error .notRemovable
  else if removedIn us k.id then .error .alreadyRemoved
  else .ok ()

/-- Go `Ledger.Add` (rules U1 and U2), with the new entry's lock kind. -/
def Ledger.add (l : Ledger) (lock : LockKind) : Result :=
  match l.holderUpdates with
  | .error e => .error e
  | .ok us =>
    let u : Update :=
      ⟨.add, (l.loc.table.apply .local us).nextId .local, lock⟩
    .ok ({ l with turn := .building (us ++ [u]) }, ⟨none, [.update u]⟩)

/-- Go `Ledger.remove`, which is `Fulfill` and `Fail` (rules U1 and U3). -/
def Ledger.remove (l : Ledger) (kind : UpdateKind) (id : Nat) : Result :=
  match l.holderUpdates with
  | .error e => .error e
  | .ok us =>
    match l.removable ⟨.remote, id⟩ us with
    | .error r => .error (.refuse r)
    | .ok () =>
      let u : Update := ⟨kind, id, .hash⟩
      .ok ({ l with turn := .building (us ++ [u]) }, ⟨none, [.update u]⟩)

/-- Go `Ledger.Sign` (rules C1, C4 and S2). -/
def Ledger.sign (l : Ledger) : Result :=
  match l.turn with
  | .holdIdle => .error (.refuse .nothingToSign)
  | .building us =>
    let c : Commitment := ⟨l.rem.height + 1, l.rem.table.apply .local us⟩
    let pending : InFlight := ⟨c, c.digest .remote l.lesser⟩
    let next := { l with turn := .signed us pending }
    .ok (next, next.persisted [.commitSig pending.sig])
  | .signed _ _ => .error (.refuse .alreadySigned)
  | .revoked _ => .error (.refuse .alreadySigned)
  | _ => .error (.refuse .notHolder)

/-- Go `Ledger.RequestTurn` (rule N1). -/
def Ledger.requestTurn (l : Ledger) : Result :=
  match l.turn with
  | .waitIdle requested =>
    if requested then .error (.refuse .requestOutstanding)
    else .ok ({ l with turn := .waitIdle true }, ⟨none, [.noop]⟩)
  | .following _ => .error (.refuse .turnInProgress)
  | .answered _ => .error (.refuse .turnInProgress)
  | _ => .error (.refuse .holder)

/-- Go `Ledger.receiveNoop` (rules N2 and N3). -/
def Ledger.receiveNoop (l : Ledger) : Result :=
  match l.turn with
  | .holdIdle => .ok ({ l with turn := .waitIdle false }, ⟨none, [.yield]⟩)
  | _ => .ok (l, ⟨none, []⟩)

/-- Go `Ledger.receiveYield` (rule N5). -/
def Ledger.receiveYield (l : Ledger) : Result :=
  match l.turn with
  | .waitIdle true => .ok ({ l with turn := .holdIdle }, ⟨none, []⟩)
  | _ => .error (.violate .unexpectedYield)

/-- The part of Go `Ledger.receiveUpdate` after the phase is known (rules U5
to U7). -/
def Ledger.takeUpdate (l : Ledger) (us : List Update) (u : Update) : Result :=
  let next : Result :=
    .ok ({ l with turn := .following (us ++ [u]) }, ⟨none, []⟩)
  match u.kind with
  | .add =>
    if u.id ≠ (l.loc.table.apply .remote us).nextId .remote then
      .error (.violate .badHtlcId)
    else next
  | _ =>
    match l.removable ⟨.local, u.id⟩ us with
    | .error r => .error (.violate r)
    | .ok () => next

/-- Go `Ledger.receiveUpdate` (rules U4 to U7). -/
def Ledger.receiveUpdate (l : Ledger) (u : Update) : Result :=
  match l.turn with
  | .waitIdle _ => l.takeUpdate [] u
  | .following us => l.takeUpdate us u
  | _ => .error (.violate .outOfTurn)

/-- Go `Ledger.checkSig` (rule C7). -/
def Ledger.checkSig (l : Ledger) (m : CommitSig) (sender : Party)
    (us : List Update) : Except Err Commitment :=
  let c : Commitment := ⟨l.loc.height + 1, l.loc.table.apply sender us⟩
  if m.height ≠ c.height then .error (.violate .wrongHeight)
  else if m.digest ≠ c.digest .local l.lesser then
    .error (.violate .wrongDigest)
  else if m.verified = false then .error (.violate .badSignature)
  else .ok c

/-- Go `Ledger.receiveSig` (rules C2, C6, C7, C8, R1 and R2). -/
def Ledger.receiveSig (l : Ledger) (m : CommitSig) : Result :=
  match l.turn with
  | .following us =>
    match l.checkSig m .remote us with
    | .error e => .error e
    | .ok c =>
      let answer : Commitment := ⟨l.rem.height + 1, c.table⟩
      let pending : InFlight := ⟨answer, answer.digest .remote l.lesser⟩
      let next := { l with loc := c, turn := .answered pending }
      .ok (next, next.persisted
        [.revokeAndAck l.loc.height, .commitSig pending.sig])
  | .revoked us =>
    match l.checkSig m .local us with
    | .error e => .error e
    | .ok c =>
      let next := { l with loc := c, turn := .waitIdle false }
      .ok (next, next.persisted [.revokeAndAck l.loc.height])
  | .waitIdle _ => .error (.violate .emptyTurn)
  | _ => .error (.violate .outOfTurn)

/-- Go `Ledger.receiveRevocation` (rule R3). -/
def Ledger.receiveRevocation (l : Ledger) (height : Nat) : Result :=
  match l.inFlight with
  | none => .error (.violate .unexpectedRevocation)
  | some pending =>
    if height ≠ l.rem.height then .error (.violate .wrongRevocation)
    else
      let next := { l with
        rem := pending.commitment
        turn := match l.turn with
          | .signed us _ => .revoked us
          | _ => .holdIdle }
      .ok (next, next.persisted [])

/-- Go `Ledger.Receive`. -/
def Ledger.receive (l : Ledger) : Msg → Result
  | .noop => l.receiveNoop
  | .yield => l.receiveYield
  | .update u => l.receiveUpdate u
  | .commitSig m => l.receiveSig m
  | .revokeAndAck h => l.receiveRevocation h
  | .reestablish _ => .error (.violate .unexpectedReestablish)

/-- Go `Restored.pending`. -/
def Restored.pending (r : Restored) : Option InFlight :=
  match r.turn with
  | .holderSigned _ p => some p
  | .responderAnswered p => some p
  | _ => none

/-- Go `Restored.ChannelReestablish` (rule E2). -/
def Restored.channelReestablish (r : Restored) : Reest where
  nextCommitmentNumber := r.loc.height + 1
  nextRevocationNumber := r.rem.height
  turnUnfinished := match r.turn with
    | .holderSigned _ _ => true
    | .holderRevoked _ => true
    | _ => false

/-- Go `Restored.Reestablish` (rules E3 to E7). Every failure is
`ErrCannotSync`. -/
def Restored.reestablish (r : Restored) (peer : Reest) :
    Except Err (Ledger × SyncPlan) :=
  let nr := peer.nextRevocationNumber
  let nc := peer.nextCommitmentNumber
  let owes : Bool := decide (r.loc.height > 0) && nr == r.loc.height - 1
  let synced : Bool := nr == r.loc.height
  let lacks : Bool := match r.pending with
    | some p => nc == p.commitment.height
    | none => false
  let has : Bool := match r.pending with
    | some p => nc == p.commitment.height + 1
    | none => nc == r.rem.height + 1
  let l (t : Turn) : Ledger := ⟨r.lesser, r.loc, r.rem, t⟩
  let fail : Except Err (Ledger × SyncPlan) := .error (.violate .cannotSync)
  match r.turn with
  | .holderSigned us p =>
    if !synced || !(lacks || has) || peer.turnUnfinished then fail
    else if lacks then .ok (l (.signed us p), .replayTurn us p.sig)
    else .ok (l (.signed us p), .await)
  | .holderRevoked us =>
    if !synced || !has || peer.turnUnfinished then fail
    else .ok (l (.revoked us), .await)
  | .responderAnswered p =>
    if !(owes || synced) || !(lacks || has) ||
        !(peer.turnUnfinished || synced && has) then fail
    else if !owes && !lacks then .ok (l (.answered p), .await)
    else .ok (l (.answered p), .resendAnswer
      (if owes then some (r.loc.height - 1) else none)
      (if lacks then some p.sig else none))
  | .atRest =>
    if !has then fail
    else if peer.turnUnfinished && synced then .ok (l (.waitIdle false), .await)
    else if peer.turnUnfinished then fail
    else if owes then
      .ok (l (.waitIdle false), .resendRevocation (r.loc.height - 1))
    else if synced then
      .ok (l (if r.lesser then .holdIdle else .waitIdle false), .resume)
    else fail

/-- An input to a node: a local command, a message from the peer, or a restart
from disk followed by the peer's `channel_reestablish`. -/
inductive Op
  | add (lock : LockKind)
  | fulfill (id : Nat)
  | fail (id : Nat)
  | sign
  | requestTurn
  | receive (m : Msg)
  | reconnect (peer : Reest)
  deriving DecidableEq, Repr

/-- Run one input. A reconnect restarts from `restore`, which is the node's
disk when every `Step.persist` was written (theorem `persist_discipline`),
and it sends the plan's messages. -/
def Ledger.exec (l : Ledger) : Op → Result
  | .add lock => l.add lock
  | .fulfill id => l.remove .fulfill id
  | .fail id => l.remove .fail id
  | .sign => l.sign
  | .requestTurn => l.requestTurn
  | .receive m => l.receive m
  | .reconnect peer =>
    match l.restore.reestablish peer with
    | .error e => .error e
    | .ok (l', plan) => .ok (l', ⟨none, plan.messages⟩)

/-- The states a node reaches from a new channel under any inputs, including
any messages a peer may send and a restart at any point. -/
inductive Reachable : Ledger → Prop
  | new (lesser : Bool) : Reachable (Ledger.new lesser)
  | step {l l' : Ledger} {s : Step} (op : Op) :
      Reachable l → l.exec op = .ok (l', s) → Reachable l'

end PqChannels.Ledger
