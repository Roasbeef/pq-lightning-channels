import PqChain.Tx.Channel
import BtcLean.Transaction.Txid

/-!
  # The channel as a state machine

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  This file is the whole life of one channel: its states, and every step
  with the transaction the step publishes and the rule of the
  specification it implements. Read it top to bottom. The theorems about it
  are in the other modules of `PqChain.Flow`.

  ## The states

  A state is a phase of the channel and the list of every outpoint a
  transaction of the run has spent so far.

  | Phase | What is on chain | What the nodes hold |
  |---|---|---|
  | `unfunded` | nothing | nothing |
  | `funded ch` | the funding output, unspent | each node's current commitment, and for every revoked commitment the secret its owner handed over |
  | `closed` | a closing transaction spent the funding output | nothing the channel still locks |
  | `published unspent` | a commitment transaction spent the funding output | `unspent`, the outputs of that commitment and of its second-level and PTLC-claim transactions that no step has spent yet |

  `published []` is the resolved channel: no output of the channel is left.

  ## The steps

  Each row is one constructor of `Action` and one line of `step`, the
  transition table. "From" and "to" are phases. A step that names an output takes its index in
  `unspent`. The transaction is the function of `PqChain/Tx/Channel.lean`
  that builds it, and the path is the spending path of
  `PqChain/Props/Paths.lean` that the built witness takes
  (`PqChain.Flow.fire_path`).

  | Step | From | Transaction | To | Rule |
  |---|---|---|---|---|
  | `fund` | `unfunded` | `fundingTx`. Both first commitments have number 0 and are the two sides of one state | `funded` | FO6, MF1 |
  | `update` | `funded` | none: both commitments are replaced off chain by the two sides of one new state, each with the next commitment number and a `per_commitment_hash` not used before, and each node hands over the secret of the commitment it revokes | `funded` | C1, C2, R1 to R3, MV1, MV3, KY6. C7 in part: what a commitment's content must be, beyond its total and its agreement with the other node's, is not checked |
  | `close` | `funded` | `closingTx`, when no HTLC or PTLC is pending, paying the closee its balance and the closer at most its own (`ClosePays`) | `closed` | CL1 and CL3 for the leaf spent; the amounts are BOLT 2's simple close, recalled |
  | `forceClose who` | `funded` | `Commitment.tx` of the current commitment of `who` | `published` | FC1, FC2 |
  | `publishRevoked n` | `funded` | `Commitment.tx` of the `n`th revoked commitment | `published` | none: a violation, which FC6 answers |
  | `sweepLocal` | `published` | `toLocalSweep` of a `to_local` or second-level output, by its owner after `to_self_delay`: path `Delayed` | `published` | CT6, HT5 |
  | `sweepRemote` | `published` | `toRemoteSweep` of a `to_remote` or PTLC-claim output, by the remote node: path `Payment` | `published` | CT7, PT12 |
  | `secondLevel` | `published` | `secondLevelTx` of an HTLC or PTLC output, by the owner: path `TwoKey`, or `OwnerSuccess` for a received HTLC. Creates a second-level output | `published` | HT4 to HT6, PT11 |
  | `remoteSuccess` | `published` | `spendTx` of an offered HTLC output with the preimage, by the remote node: path `RemoteSuccess` | `published` | HT1 |
  | `remoteTimeout` | `published` | `spendTx` of a received HTLC or PTLC output after `cltv_expiry`, by the remote node: path `RemoteTimeout` | `published` | HT2, PT10 |
  | `ptlcClaim` | `published` | `ptlcClaimTx` of an offered PTLC output, by the remote node: path `Claim`. Creates a PTLC-claim output | `published` | PT12, PT13 |
  | `punish` | `published` | `spendTx` of a `to_local`, second-level, HTLC or PTLC output through a revocation leaf, by the remote node: path `Revocation` | `published` | FC6 |
  | `bump` | `published` | `feeChild`, which spends the anchor and a wallet coin | `published` | FC3, CT9 |

  ## What a step is, and is not

  `fire rule s a` is `none` when action `a` is not a step from state `s`,
  and otherwise a `Move`: the transaction, the channel outputs it spends,
  the wallet coins it spends, the channel outputs it creates and the next
  phase. A step is refused when the output named is not of the kind the
  step spends, when a guard fails, or when the transaction builder returns
  no transaction, which happens when the material it is given does not
  make a witness the base-layer rule accepts.

  A step is also refused when its transaction would spend an outpoint
  twice (`Move.Fresh`): when two of its inputs name one outpoint, when an
  input names an outpoint an earlier transaction of the run spent, or when
  a wallet coin names the outpoint of an unspent channel output. The state
  records every outpoint spent for this check, and
  `PqChain.Flow.Run.no_double_spend` is the theorem: along a run, the
  inputs of all the transactions are pairwise distinct outpoints.

  The machine is a model of what the specification has the two nodes do.
  It is not a model of the chain, of the network or of what a node knows.

  * **No knowledge and no forgery.** A step takes its signatures and
    secrets as material. Nothing says who can produce them. The revocation
    hand-off is data: `update` records the secret of each commitment it
    revokes, checked against that commitment's `per_commitment_hash` (rule
    MV3), and nothing says the other node cannot have it earlier.
  * **One step is one whole turn.** `update` replaces both commitments and
    revokes both old ones at once. The states inside a turn, in which a
    node holds two commitments that are both unrevoked, are the turn
    protocol's (`docs/spec/01-turn-protocol.md`) and are not states here.
  * **No chain.** There are no blocks, confirmations or fees paid to
    miners, and no rule about time: a step that needs a lock checks it
    against the transaction's own fields, as the script does, and the
    consensus rules that keep such a transaction out of a block until the
    lock has passed are not connected. No two transactions of a run spend
    one outpoint, because every step checks its inputs against the
    outpoints the state records as spent. That is a property of runs of
    this machine. Nothing models a transaction outside the run, a
    reorganisation or a race between two transactions.
  * **A wallet coin is what the action says it is.** A wallet coin is an
    outpoint, an amount and a tree given by the action. The machine checks
    that its outpoint is not spent twice and is not an unspent channel
    output. It does not check that any transaction created it, so "what
    wallets add" in the value theorems is the amounts the actions name.
  * **Where the specification is silent.** The version, lock time and
    sequence of the funding transaction, the closing transaction and the
    sweeps are fields of the action, as they are parameters of the
    builders. A second-level or PTLC-claim transaction is the one-input,
    one-output transaction the nodes sign, with no fee input.
-/

namespace PqChain.Script

deriving instance DecidableEq for FundingKeys

end PqChain.Script

namespace PqChain.Tx

deriving instance DecidableEq for Lock, Entry

end PqChain.Tx

namespace PqChain.Flow

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx

/-! ## Channel outputs -/

/-- What an unspent output of the channel is, with the keys of its tree and
its amount. -/
inductive Kind where
  /-- The funding output (FO3 to FO6). -/
  | funding (keys : FundingKeys) (value : UInt64)
  /-- A `to_local` output (CT6) or a second-level output (HT5) of a
  commitment with these keys: the owner's after `to_self_delay`, or the
  remote node's by revocation. -/
  | toLocal (keys : CommitKeys) (value : UInt64)
  /-- A `to_remote` output (CT7) or a PTLC-claim output (PT12): the remote
  node's. -/
  | toRemote (keys : PaymentKeys) (value : UInt64)
  /-- The output of an HTLC or a PTLC of a commitment with these keys (HT1,
  HT2, PT7, PT10). Its amount is the entry's. -/
  | entry (keys : CommitKeys) (e : Entry)
  /-- The anchor (CT9). It is not a base-layer output and has no tree. -/
  | anchor (value : UInt64)

/-- The amount of an output. -/
def Kind.value : Kind → UInt64
  | .funding _ value => value
  | .toLocal _ value => value
  | .toRemote _ value => value
  | .entry _ e => e.amount
  | .anchor value => value

/-- The tree of an output, and `none` for the anchor. -/
def Kind.tree : Kind → Option Output
  | .funding keys _ => some keys.output
  | .toLocal keys _ => some keys.toLocalOutput
  | .toRemote keys _ => some keys.output
  | .entry keys e => some (e.tree keys)
  | .anchor _ => none

/-- The transaction output a channel output is on chain: its amount to its
tree's output script (rule BL1), or the anchor. -/
def Kind.txOut (rule : Rule) : Kind → TxOut
  | .funding keys value => fundingOut rule keys value
  | .toLocal keys value => Tx.txOut rule keys.toLocalOutput value
  | .toRemote keys value => Tx.txOut rule keys.output value
  | .entry keys e => Tx.txOut rule (e.tree keys) e.amount
  | .anchor value => anchorOut value

/-- An unspent output of the channel: where it is and what it is. -/
structure Slot where
  /-- The outpoint. -/
  outpoint : OutPoint
  /-- What the output is. -/
  kind : Kind

/-- The amount of an unspent output, as a number. -/
def Slot.value (slot : Slot) : Nat := slot.kind.value.toNat

/-- The total of some unspent outputs. -/
def total (slots : List Slot) : Nat := (slots.map Slot.value).sum

/-! ## The outputs a commitment creates -/

/-- The sum of a commitment's two balances and its pending entries, in
satoshis. -/
def _root_.PqChain.Tx.Commitment.total (c : Commitment) : Nat :=
  c.toLocal.toNat + c.toRemote.toNat + (c.entries.map (·.amount.toNat)).sum

/-- What the output of a commitment with a role is. -/
def _root_.PqChain.Tx.Commitment.kindOf (c : Commitment) : Role → Option Kind
  | .toLocal => some (.toLocal c.keys c.toLocal)
  | .toRemote => some (.toRemote c.keys.toRemote c.toRemote)
  | .anchor => some (.anchor c.anchorValue)
  | .entry index => c.entries[index]?.map (.entry c.keys)

/-- The channel outputs a commitment transaction with a transaction id
creates: one for each of its outputs, in the order of the transaction
(CT3). -/
def _root_.PqChain.Tx.Commitment.slots (rule : Rule) (c : Commitment) (txid : Hash256) :
    List Slot :=
  (c.ordered rule).zipIdx.filterMap fun p =>
    (c.kindOf p.1.role).map fun kind => ⟨⟨txid, UInt32.ofNat p.2⟩, kind⟩

/-! ## An open channel -/

/-- One of the two nodes. -/
inductive Node where
  /-- The node that opened the channel. -/
  | opener
  /-- The node that accepted it. -/
  | acceptor
  deriving DecidableEq, Repr

/-- A revoked commitment, with the per-commitment secret its owner handed
to the other node when it revoked it (`revoke_and_ack`, rule MV1). -/
structure Revoked where
  /-- The commitment. -/
  commitment : Commitment
  /-- Its per-commitment secret. -/
  secret : List UInt8

/-- An entry as the other node's commitment has it: offered there when
received here. -/
def flipEntry (e : Entry) : Entry := { e with offered := !e.offered }

/-- **Two commitments of one state, one for each node.** Each node's
balance in its own commitment is its balance in the other's, and the two
have the same entries, each offered in one and received in the other. The
relation is on the amounts before dust and trimming, which each
commitment applies with its own owner's dust limit. -/
def Mirror (a b : Commitment) : Prop :=
  b.toLocal = a.toRemote ∧ b.toRemote = a.toLocal ∧ b.entries = a.entries.map flipEntry

instance (a b : Commitment) : Decidable (Mirror a b) := by
  unfold Mirror
  infer_instance

/-- An open channel: the funding output, each node's current commitment
and the revoked commitments. -/
structure Channel where
  /-- The funding outpoint. -/
  funding : OutPoint
  /-- The keys of the funding tree. -/
  keys : FundingKeys
  /-- The amount of the funding output. -/
  value : UInt64
  /-- The obscuring factor of the commitment number (CT2). -/
  factor : Nat
  /-- The opener's current commitment. -/
  opener : Commitment
  /-- The acceptor's current commitment. -/
  acceptor : Commitment
  /-- Every revoked commitment of either node, the latest first. -/
  revoked : List Revoked

namespace Channel

variable (ch : Channel)

/-- The funding output of the channel. -/
def slot : Slot := ⟨ch.funding, .funding ch.keys ch.value⟩

/-- A node's current commitment. -/
def current : Node → Commitment
  | .opener => ch.opener
  | .acceptor => ch.acceptor

/-- **A commitment of this channel.** It spends the channel's funding
output, and its balances and pending entries add up to at most the funding
amount, so it moves no value into the channel. They may fall short of it
only by less than one satoshi per amount, the millisatoshis that rounding
to satoshis leaves out (BOLT 3), which is what
`PqChain.Flow.shortfall_commitmentOf` proves of a commitment from the
ledger. What its transaction leaves as fee is `Commitment.fee` of
`PqChain/Flow/Commit.lean`: a balance below the dust limit and the trimmed
amounts beyond the anchor's cap. -/
def Admits (c : Commitment) : Prop :=
  c.funding = ch.funding ∧ c.fundingKeys = ch.keys ∧ c.fundingValue = ch.value ∧
    c.total ≤ ch.value.toNat ∧ ch.value.toNat < c.total + c.entries.length + 2

instance (c : Commitment) : Decidable (ch.Admits c) := by
  unfold Admits
  infer_instance

/-- The commitment number of a commitment (CT2): the number its
transaction carries, with the channel's obscuring factor removed. -/
def number (c : Commitment) : Nat := c.obscured ^^^ ch.factor

/-- The `per_commitment_hash` of a commitment, as bytes. -/
def hashOf (c : Commitment) : List UInt8 := c.keys.perCommitmentHash.1

/-- Every `per_commitment_hash` the channel has used: those of the two
current commitments and of every revoked one. -/
def hashes : List (List UInt8) :=
  hashOf ch.opener :: hashOf ch.acceptor :: ch.revoked.map fun r => hashOf r.commitment

/-- **A revocation the other node can check** (rule MV3): the secret hashes
to the `per_commitment_hash` of the commitment it revokes (KY6). -/
def Reveals (c : Commitment) (secret : List UInt8) : Prop :=
  Sha256.sha256 secret = c.keys.perCommitmentHash.1

instance (c : Commitment) (secret : List UInt8) : Decidable (Reveals c secret) := by
  unfold Reveals
  infer_instance

end Channel

/-! ## States, actions and moves -/

/-- The phases of a channel. -/
inductive Phase where
  /-- Before the funding transaction. -/
  | unfunded
  /-- The funding output is unspent. -/
  | funded (ch : Channel)
  /-- A closing transaction spent the funding output. -/
  | closed
  /-- A commitment transaction spent the funding output, and these outputs
  of it, and of the transactions that spent its outputs, are unspent. -/
  | published (unspent : List Slot)

/-- The unspent outputs of the channel in a phase. -/
def Phase.slots : Phase → List Slot
  | .unfunded => []
  | .funded ch => [ch.slot]
  | .closed => []
  | .published unspent => unspent

/-- The value the channel's unspent outputs hold in a phase. -/
def Phase.value (s : Phase) : Nat := total s.slots

/-- The channel is resolved: a commitment was published and none of its
outputs is left. -/
def Phase.Resolved (s : Phase) : Prop := s = .published []

/-- The steps of a channel. Each is described where `step` gives its
transaction. -/
inductive Action where
  /-- Open the channel. -/
  | fund (version lockTime : UInt32) (coins : List Tx.Coin) (keys : FundingKeys) (value : UInt64)
      (factor : Nat) (change : List TxOut) (opener acceptor : Commitment)
  /-- One whole turn of the turn protocol. -/
  | update (opener acceptor : Commitment) (openerSecret acceptorSecret : List UInt8)
  /-- Close cooperatively. -/
  | close (version lockTime sequence : UInt32) (leaf : Nat) (material : Mat)
      (outputs : List TxOut)
  /-- A node publishes its current commitment. -/
  | forceClose (who : Node) (leaf : Nat) (material : Mat)
  /-- A revoked commitment is published. -/
  | publishRevoked (index : Nat) (leaf : Nat) (material : Mat)
  /-- The owner sweeps `to_local` or a second-level output after the
  delay. -/
  | sweepLocal (slot : Nat) (version lockTime : UInt32) (hybrid : Bool) (material : Mat)
      (out : TxOut)
  /-- The remote node sweeps `to_remote` or a PTLC-claim output. -/
  | sweepRemote (slot : Nat) (version lockTime sequence : UInt32) (hybrid : Bool)
      (material : Mat) (out : TxOut)
  /-- The owner's HTLC-timeout, HTLC-success, PTLC-timeout or PTLC-success
  transaction. -/
  | secondLevel (slot : Nat) (hybrid : Bool) (material : Mat)
  /-- The remote node takes an offered HTLC with the preimage. -/
  | remoteSuccess (slot : Nat) (version lockTime sequence : UInt32) (hybrid : Bool)
      (material : Mat) (out : TxOut)
  /-- The remote node takes back a received HTLC or PTLC after its
  expiry. -/
  | remoteTimeout (slot : Nat) (version lockTime sequence : UInt32) (hybrid : Bool)
      (material : Mat) (out : TxOut)
  /-- The remote node's PTLC-claim transaction. -/
  | ptlcClaim (slot : Nat) (hybrid : Bool) (material : Mat)
  /-- The remote node takes an output of a revoked commitment. -/
  | punish (slot : Nat) (version lockTime sequence : UInt32) (hybrid : Bool) (material : Mat)
      (out : TxOut)
  /-- A fee-paying child spends the anchor. -/
  | bump (slot : Nat) (lockTime : UInt32) (coin : Tx.Coin) (out : TxOut)

/-- What a step does: the transaction it publishes, if it publishes one,
the channel outputs and the wallet coins that transaction spends, in the
order of its inputs (channel outputs first), the channel outputs it
creates, and the next state. -/
structure Move where
  /-- The transaction, and `none` for a step off chain. -/
  tx : Option Tx
  /-- The channel outputs the transaction spends. -/
  spends : List Slot
  /-- The wallet coins the transaction spends, after the channel outputs. -/
  wallet : List Tx.Coin
  /-- The channel outputs the transaction creates. -/
  creates : List Slot
  /-- The next state. -/
  next : Phase

/-- The amounts of some transaction outputs, added up. -/
def outSum (outputs : List TxOut) : Nat := (outputs.map (·.value.toNat)).sum

/-- The amounts of some wallet coins, added up. -/
def coinSum (coins : List Tx.Coin) : Nat := (coins.map (·.value.toNat)).sum

/-! ## The steps, one by one -/

/-- The outpoints a move's transaction spends, in the order of its
inputs. -/
def Move.outpoints (m : Move) : List OutPoint :=
  m.spends.map (·.outpoint) ++ m.wallet.map (·.prevout)

/-- **`fund`: open the channel** (FO6, MF1). The funding transaction spends
wallet coins to the funding output, at index 0, and to change.

Requires: both first commitments are commitments of this channel, which
they can be because the funding transaction's id is known before it is
signed. The coins cover the funding amount and the change. Both
commitments have commitment number 0, and they are the two sides of one
state (`Mirror`). -/
def openChannel (rule : Rule) (version lockTime : UInt32) (coins : List Tx.Coin)
    (keys : FundingKeys) (value : UInt64) (factor : Nat) (change : List TxOut)
    (opener acceptor : Commitment) : Option Move :=
  (fundingTx rule version lockTime coins keys value change).bind fun t =>
    let ch : Channel := ⟨⟨t.txid, 0⟩, keys, value, factor, opener, acceptor, []⟩
    if ch.Admits opener ∧ ch.Admits acceptor ∧ value.toNat + outSum change ≤ coinSum coins ∧
        ch.number opener = 0 ∧ ch.number acceptor = 0 ∧ Mirror opener acceptor then
      some ⟨some t, [], coins, [ch.slot], .funded ch⟩
    else none

namespace Channel

variable (ch : Channel)

/-- **`update`: one whole turn** (turn protocol, C1, C2, C7 and R1 to R3).
Each node's commitment is replaced by its next one, signed by the other
node, and each node revokes its old commitment by handing over that
commitment's per-commitment secret (MV1). No transaction is published.

Requires:

* both new commitments are commitments of this channel and the two sides
  of one state (`Mirror`), which is the part of C7, the receiver computing
  the commitment itself, that this machine checks;
* each new commitment's number is its old one's plus one, as the Go
  ledger requires of a `commitment_signed` (`ErrWrongHeight`);
* each new `per_commitment_hash` is one the channel has not used, in a
  current or a revoked commitment (KY6 derives one for each commitment);
* each secret hashes to the `per_commitment_hash` of the commitment it
  revokes (MV3). -/
def updated (opener acceptor : Commitment) (openerSecret acceptorSecret : List UInt8) :
    Option Move :=
  if ch.Admits opener ∧ ch.Admits acceptor ∧ Reveals ch.opener openerSecret ∧
      Reveals ch.acceptor acceptorSecret ∧
      ch.number opener = ch.number ch.opener + 1 ∧
      ch.number acceptor = ch.number ch.acceptor + 1 ∧
      hashOf opener ∉ ch.hashes ∧ hashOf acceptor ∉ ch.hashes ∧ Mirror opener acceptor then
    some ⟨none, [], [], [], .funded { ch with
      opener := opener
      acceptor := acceptor
      revoked := ⟨ch.opener, openerSecret⟩ :: ⟨ch.acceptor, acceptorSecret⟩ :: ch.revoked }⟩
  else none

/-- **The amounts of a cooperative close, for one closer.** Given the
closer's balance, the closee's balance and the closee's dust limit, the
outputs' amounts in transaction order are one of: the closee's balance and
at most the closer's, in either order; the closee's balance alone, the
closer leaving its own output out; at most the closer's balance alone,
when the closee's balance is below its dust limit; or nothing, on the same
condition. The closer pays the fee from its own balance. -/
def closeSplit (closer closee closeeDust : UInt64) : List UInt64 → Bool
  | [] => closee < closeeDust
  | [x] => x == closee || (x ≤ closer && closee < closeeDust)
  | [x, y] => (x ≤ closer && y == closee) || (x == closee && y ≤ closer)
  | _ => false

/-- **The closing amounts are the balances.** The outputs of a closing
transaction pay the two nodes' balances as `closeSplit` allows, with
either node as the closer. A node's balance is `to_local` of its own
commitment, and a node's dust limit is that of its own commitment. -/
def ClosePays (outputs : List TxOut) : Bool :=
  closeSplit ch.opener.toLocal ch.acceptor.toLocal ch.acceptor.dustLimit
      (outputs.map (·.value)) ||
    closeSplit ch.acceptor.toLocal ch.opener.toLocal ch.opener.dustLimit
      (outputs.map (·.value))

/-- **`close`: the cooperative close** (CL1, CL3). The closing transaction
spends the funding output through `funding_ecc` (leaf 0) or
`funding_hybrid` (leaf 1) to the outputs the nodes agreed on.

Requires: neither commitment has a pending HTLC or PTLC, which is BOLT
2's condition for closing and one this specification does not restate,
the outputs do not exceed the funding amount, and their amounts are the
balances, the closer paying the fee (`ClosePays`). -/
def closed (rule : Rule) (version lockTime sequence : UInt32) (leaf : Nat) (material : Mat)
    (outputs : List TxOut) : Option Move :=
  if ch.opener.entries.isEmpty ∧ ch.acceptor.entries.isEmpty ∧
      outSum outputs ≤ ch.value.toNat ∧ ch.ClosePays outputs = true then
    (closingTx rule version lockTime sequence ch.keys ch.funding ch.value leaf material
      outputs).map fun t => ⟨some t, [ch.slot], [], [], .closed⟩
  else none

/-- **`forceClose` and `publishRevoked`: a commitment is published** (FC1,
FC2). The commitment transaction spends the funding output through
`funding_ecc` (leaf 0) or `funding_hybrid` (leaf 1) and creates the
commitment's outputs (CT3).

`forceClose who` publishes the current commitment of `who`.
`publishRevoked n` publishes the `n`th revoked commitment, which the
specification forbids and rule FC6 answers: the chain cannot tell the two
apart, so both are steps. -/
def publish (rule : Rule) (c : Commitment) (leaf : Nat) (material : Mat) : Option Move :=
  (c.tx rule leaf material).map fun t =>
    ⟨some t, [ch.slot], [], c.slots rule t.txid, .published (c.slots rule t.txid)⟩

end Channel

/-- The move of a transaction that spends one unspent output of a
published commitment and creates the given channel outputs. -/
def resolve (unspent : List Slot) (i : Nat) (slot : Slot) (creates : List Slot) (t : Tx) : Move :=
  ⟨some t, [slot], [], creates, .published (unspent.eraseIdx i ++ creates)⟩

/-- **`sweepLocal`: the owner's delayed spend** (CT6, HT5) of `to_local` or
of a second-level output, through the delay leaf of either kind, with the
input's sequence set to `to_self_delay`.

Requires: the output is a `to_local` tree, and the sweep's output does not
exceed it. -/
def sweepLocal (rule : Rule) (unspent : List Slot) (i : Nat) (version lockTime : UInt32)
    (hybrid : Bool) (material : Mat) (out : TxOut) : Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .toLocal k value⟩ =>
    if out.value ≤ value then
      (toLocalSweep rule version lockTime k prevout value hybrid material out).map
        (resolve unspent i ⟨prevout, .toLocal k value⟩ [])
    else none
  | _ => none

/-- **`sweepRemote`: the remote node's spend** (CT7, PT12) of `to_remote`
or of a PTLC-claim output, through the leaf of either kind.

Requires: the output is a `to_remote` tree, and the sweep's output does
not exceed it. -/
def sweepRemote (rule : Rule) (unspent : List Slot) (i : Nat) (version lockTime sequence : UInt32)
    (hybrid : Bool) (material : Mat) (out : TxOut) : Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .toRemote p value⟩ =>
    if out.value ≤ value then
      (toRemoteSweep rule version lockTime sequence p prevout value hybrid material out).map
        (resolve unspent i ⟨prevout, .toRemote p value⟩ [])
    else none
  | _ => none

/-- **`secondLevel`: the owner's second-level transaction** (HT4 to HT6,
PT11): HTLC-timeout or PTLC-timeout for an offered entry, with lock time
`cltv_expiry`, and HTLC-success or PTLC-success for a received one. It
spends the entry's output through its two-key leaf and creates a
second-level output of the same amount, which is a `to_local` tree (HT5).

Requires: the output is an HTLC or PTLC output. -/
def secondLevel (rule : Rule) (unspent : List Slot) (i : Nat) (hybrid : Bool) (material : Mat) :
    Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .entry k e⟩ =>
    (secondLevelTx rule k e prevout hybrid material).map fun t =>
      resolve unspent i ⟨prevout, .entry k e⟩ [⟨⟨t.txid, 0⟩, .toLocal k e.amount⟩] t
  | _ => none

/-- **`remoteSuccess`: the remote node takes an offered HTLC** (HT1)
through the success leaf of either kind (leaf 2 or 5), with the payment
preimage in the witness.

Requires: the output is an offered HTLC output, and the spend's output
does not exceed it. -/
def remoteSuccess (rule : Rule) (unspent : List Slot) (i : Nat)
    (version lockTime sequence : UInt32) (hybrid : Bool) (material : Mat) (out : TxOut) :
    Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .entry k ⟨true, .hash h, amount, expiry⟩⟩ =>
    if out.value ≤ amount then
      (spendTx rule version lockTime
        [⟨prevout, amount, k.offeredHtlc h, if hybrid then 5 else 2, sequence, material⟩]
        [out]).map (resolve unspent i ⟨prevout, .entry k ⟨true, .hash h, amount, expiry⟩⟩ [])
    else none
  | _ => none

/-- **`remoteTimeout`: the remote node takes back a received HTLC or PTLC**
(HT2, PT10) through the timeout leaf of either kind (leaf 1 or 4). The
leaf's `OP_CHECKLOCKTIMEVERIFY` refuses a transaction whose lock time is
before `cltv_expiry`.

Requires: the output is a received HTLC or PTLC output, and the spend's
output does not exceed it. -/
def remoteTimeout (rule : Rule) (unspent : List Slot) (i : Nat)
    (version lockTime sequence : UInt32) (hybrid : Bool) (material : Mat) (out : TxOut) :
    Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .entry k ⟨false, lock, amount, expiry⟩⟩ =>
    if out.value ≤ amount then
      (spendTx rule version lockTime
        [⟨prevout, amount, Entry.tree k ⟨false, lock, amount, expiry⟩, if hybrid then 4 else 1,
          sequence, material⟩]
        [out]).map (resolve unspent i ⟨prevout, .entry k ⟨false, lock, amount, expiry⟩⟩ [])
    else none
  | _ => none

/-- **`ptlcClaim`: the remote node's PTLC-claim transaction** (PT12, PT13).
It spends an offered PTLC output through the claim leaf of either kind and
creates a PTLC-claim output of the same amount, which is the remote node's
`to_remote` tree.

Requires: the output is an offered PTLC output. -/
def ptlcClaim (rule : Rule) (unspent : List Slot) (i : Nat) (hybrid : Bool) (material : Mat) :
    Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .entry k ⟨true, .point, amount, expiry⟩⟩ =>
    (ptlcClaimTx rule k amount prevout hybrid material).map fun t =>
      resolve unspent i ⟨prevout, .entry k ⟨true, .point, amount, expiry⟩⟩
        [⟨⟨t.txid, 0⟩, .toRemote k.toRemote amount⟩] t
  | _ => none

/-- **`punish`: a revocation spend** (FC6) of `to_local`, of a second-level
output, or of an HTLC or PTLC output, through the revocation leaf of
either kind: leaf 1 or 3 of a `to_local` tree, and leaf 0 or 3 of an HTLC
or PTLC tree.

Requires: the output is one of those, and the spend's output does not
exceed it. -/
def punish (rule : Rule) (unspent : List Slot) (i : Nat) (version lockTime sequence : UInt32)
    (hybrid : Bool) (material : Mat) (out : TxOut) : Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .toLocal k value⟩ =>
    if out.value ≤ value then
      (spendTx rule version lockTime
        [⟨prevout, value, k.toLocalOutput, if hybrid then 3 else 1, sequence, material⟩]
        [out]).map (resolve unspent i ⟨prevout, .toLocal k value⟩ [])
    else none
  | some ⟨prevout, .entry k e⟩ =>
    if out.value ≤ e.amount then
      (spendTx rule version lockTime
        [⟨prevout, e.amount, e.tree k, if hybrid then 3 else 0, sequence, material⟩]
        [out]).map (resolve unspent i ⟨prevout, .entry k e⟩ [])
    else none
  | _ => none

/-- **`bump`: the fee-paying child** (FC3, CT9). It spends the anchor,
which needs no witness, and one wallet coin.

Requires: the output is the anchor, and the child's output does not exceed
the anchor and the coin together. -/
def bump (rule : Rule) (unspent : List Slot) (i : Nat) (lockTime : UInt32) (coin : Tx.Coin)
    (out : TxOut) : Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .anchor value⟩ =>
    if out.value.toNat ≤ value.toNat + coin.value.toNat then
      (feeChild rule lockTime prevout value coin out).map fun t =>
        ⟨some t, [⟨prevout, .anchor value⟩], [coin], [], .published (unspent.eraseIdx i)⟩
    else none
  | _ => none

/-! ## The transition table -/

/-- **The channel's transition table.** `step rule p a` is the move of
action `a` from phase `p`, and `none` when `a` is not a step from `p`.
`fire` below adds the one check that is about the whole run: no outpoint
is spent twice. -/
def step (rule : Rule) : Phase → Action → Option Move
  | .unfunded, .fund version lockTime coins keys value factor change opener acceptor =>
    openChannel rule version lockTime coins keys value factor change opener acceptor
  | .funded ch, .update opener acceptor openerSecret acceptorSecret =>
    ch.updated opener acceptor openerSecret acceptorSecret
  | .funded ch, .close version lockTime sequence leaf material outputs =>
    ch.closed rule version lockTime sequence leaf material outputs
  | .funded ch, .forceClose who leaf material =>
    ch.publish rule (ch.current who) leaf material
  | .funded ch, .publishRevoked index leaf material =>
    ch.revoked[index]?.bind fun r => ch.publish rule r.commitment leaf material
  | .published unspent, .sweepLocal i version lockTime hybrid material out =>
    sweepLocal rule unspent i version lockTime hybrid material out
  | .published unspent, .sweepRemote i version lockTime sequence hybrid material out =>
    sweepRemote rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .secondLevel i hybrid material =>
    secondLevel rule unspent i hybrid material
  | .published unspent, .remoteSuccess i version lockTime sequence hybrid material out =>
    remoteSuccess rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .remoteTimeout i version lockTime sequence hybrid material out =>
    remoteTimeout rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .ptlcClaim i hybrid material =>
    ptlcClaim rule unspent i hybrid material
  | .published unspent, .punish i version lockTime sequence hybrid material out =>
    punish rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .bump i lockTime coin out =>
    bump rule unspent i lockTime coin out
  | _, _ => none

/-! ## The state, and no outpoint spent twice -/

/-- **The state of the machine**: the phase of the channel, and every
outpoint a transaction of the run has spent so far, channel outputs and
wallet coins alike. -/
structure State where
  /-- The phase of the channel. -/
  phase : Phase
  /-- The outpoints spent so far. -/
  spent : List OutPoint

namespace State

/-- The first state: no channel, and nothing spent. -/
def start : State := ⟨.unfunded, []⟩

/-- The unspent outputs of the channel in a state. -/
abbrev slots (s : State) : List Slot := s.phase.slots

/-- The value the channel's unspent outputs hold in a state. -/
abbrev value (s : State) : Nat := s.phase.value

/-- The channel is resolved. -/
abbrev Resolved (s : State) : Prop := s.phase.Resolved

end State

/-- **A move spends only what is there to spend.** No two inputs of its
transaction name one outpoint. No input names an outpoint that a
transaction of the run already spent. And no wallet coin names the
outpoint of an unspent channel output: a channel output is spent only by
the step that is for it. -/
def Move.Fresh (m : Move) (s : State) : Prop :=
  m.outpoints.Nodup ∧ (∀ o ∈ m.outpoints, o ∉ s.spent) ∧
    ∀ c ∈ m.wallet, c.prevout ∉ s.slots.map (·.outpoint)

instance (m : Move) (s : State) : Decidable (m.Fresh s) := by
  unfold Move.Fresh
  infer_instance

/-- The state after a move: the move's next phase, with the outpoints its
transaction spent added to those spent so far. -/
def State.after (s : State) (m : Move) : State := ⟨m.next, s.spent ++ m.outpoints⟩

/-- **A step of the machine.** `fire rule s a` is the move of action `a`
from state `s`: the move the transition table gives for the state's phase,
when it spends only what is there to spend, and `none` otherwise. The
next state is `s.after m`. -/
def fire (rule : Rule) (s : State) (a : Action) : Option Move :=
  (step rule s.phase a).bind fun m => if m.Fresh s then some m else none

/-- A step of the machine is a row of the transition table that spends
only what is there to spend. -/
theorem fire_step {rule : Rule} {s : State} {a : Action} {m : Move}
    (h : fire rule s a = some m) : step rule s.phase a = some m ∧ m.Fresh s := by
  simp only [fire, Option.bind_eq_some_iff] at h
  obtain ⟨m', hm', h⟩ := h
  split at h
  · cases h
    exact ⟨hm', by assumption⟩
  · cases h

/-- **A run**: a sequence of steps from one state to another, with the
moves it makes. -/
inductive Run (rule : Rule) : State → List Move → State → Prop where
  /-- No step. -/
  | nil (s : State) : Run rule s [] s
  /-- A step, and then a run from the state it reaches. -/
  | cons {s s' : State} {a : Action} {m : Move} {ms : List Move} :
      fire rule s a = some m → Run rule (s.after m) ms s' → Run rule s (m :: ms) s'

/-- Runs the actions in order from a state. It is `none` when one of them
is not a step. `runFrom_run` says its result is a run. -/
def runFrom (rule : Rule) (s : State) : List Action → Option (List Move × State)
  | [] => some ([], s)
  | a :: as =>
    (fire rule s a).bind fun m =>
      (runFrom rule (s.after m) as).map fun r => (m :: r.1, r.2)

/-- What `runFrom` returns is a run. -/
theorem runFrom_run {rule : Rule} {s s' : State} {as : List Action} {ms : List Move}
    (h : runFrom rule s as = some (ms, s')) : Run rule s ms s' := by
  induction as generalizing s ms with
  | nil =>
    simp only [runFrom, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil s
  | cons a as ih =>
    simp only [runFrom, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, r, hr, hmk⟩ := h
    cases hmk
    exact .cons hm (ih hr)

end PqChain.Flow
