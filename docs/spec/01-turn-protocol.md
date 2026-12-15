---
title: "Spec 1: the turn-taking update protocol"
type: spec
updated: 2026-12-12
sources: [docs/spec/turn-protocol.md, tla/TurnProtocol.tla, pmodel/src/node.p, pmodel/src/spec.p, ledger/, docs/formal/lean/README.md]
---

# 1. The turn-taking update protocol

Status: draft, 2026-12-07. How the two nodes exchange updates and commitment
signatures: who may send what, what each node persists, and how they
reconnect.

The TLA+ model [`tla/TurnProtocol.tla`](../../tla/TurnProtocol.tla), the P
model in [`pmodel/`](../../pmodel/README.md) and the Go package
[`ledger`](../../ledger) implement these rules and must agree with this text.
Where they disagree, this text is wrong unless the model or the code shows a
bug in it, in which case all three change together. [Section 12](#12-rule-map)
maps every rule to each. TLC checks bounded instances, the P model random
schedules, and the Lean models prove theorems about a model of one node; none
of it is a proof that the rules are safe, as the
[README](README.md#evidence-and-its-standing) explains.

## 1. Sources

The protocol is BOLTs pull request 867, `option_simplified_update`, by Rusty
Russell, with the changes [docs/design.md](../design.md) makes for this
channel type. The [README](README.md#sources) says how it was read. The
fragments this specification relies on:

- Turn start: "starting with the peer with the lesser SEC1-encoded node_id"
  (PR 867).
- Turn transfer: a node gives up its turn on "sending `revoke_and_ack`"
  and accepts it on "receiving `revoke_and_ack`" (PR 867). Rule G2 says
  which `revoke_and_ack` this means.
- The request: "an `update_noop` can be used to prompt a `yield`" (PR 867,
  rationale).
- Reconnection: the unfinished turn's node "MUST retransmit the same
  updates as their previous turn" (PR 867).
- Out of turn: PR 867 lets a node that does not hold the turn send updates
  and `commitment_signed` while it waits. A holder that has sent a message of
  its own turn "MUST ignore the message", and one that has not replies with
  `yield` and processes it (PR 867). This specification replaces both, as
  points 2 and 7 of section 9 say.

The rest of PR 867's requirements are either replaced (section 9 says which)
or are BOLT 2 unchanged. BOLT 2's `channel_reestablish` fields keep their BOLT
2 meaning: `next_commitment_number` is the number of the next
`commitment_signed` the sender expects to receive, one more than its current
commitment's number, and `next_revocation_number` is the number of the next
`revoke_and_ack` it expects to receive, which is the number of the peer's
current commitment as the sender knows it.

## 2. Terms

**A** and **B.** The two nodes. A has the lesser node id, compared as
SEC1-encoded public keys, as in PR 867.

**Turn.** At any moment at most one node *holds the turn*. Only the holder
proposes updates. A turn is the exchange in figure 1: updates and
`commitment_signed` from the holder, `revoke_and_ack` and `commitment_signed`
from the other node, then `revoke_and_ack` from the holder, which ends the turn
and hands it to the other node.

**Height.** A commitment's commitment number. Each node has a *current*
commitment, the newest one it has not revoked. Both start at height 0. Every
completed turn raises both current heights by one, so when no turn is in
progress the two heights are equal.

**HTLC.** In this document an HTLC is any entry of a commitment that is added,
then fulfilled or failed. Its lock is a hash, or a point, in which case it is a
PTLC ([document 4](04-ptlcs.md)). No rule here depends on which. The kind of
lock is part of the commitment, so it is part of what a `commitment_signed`
signs. The reference code and the models record the kind and nothing else
about the lock.

**Irrevocably committed.** An HTLC is irrevocably committed when it is in both
nodes' current commitments, as in BOLT 2.

**Leaf.** Each node's `pq_funding_key` is a stateful SHRINCS key. A leaf is one
index of it, and must never sign two different messages. Leaf *n* signs the
peer's commitment number *n*, starting with commitment 0 during funding. There
is no separate counter. A stateless SHRINCS signature uses no leaf.

**Digest.** The message a leaf signs, reduced in the models to the
commitment's owner, height and HTLC statuses. Both nodes compute the same
digest for the same commitment.

**Persist.** Write to durable storage such that a crash after the write does
not lose it.

## 3. Messages

| Message | Type | Fields used here | Notes |
|---|---|---|---|
| `update_add_htlc` | BOLT 2 | the sender's HTLC id | |
| `update_fulfill_htlc` | BOLT 2 | the id of an HTLC the receiver offered | |
| `update_fail_htlc` | BOLT 2 | the id of an HTLC the receiver offered | |
| `update_fail_malformed_htlc` | BOLT 2 | as `update_fail_htlc` | The models and the ledger fold it into `update_fail_htlc`: its effect on the protocol state is the same. |
| `commitment_signed` | BOLT 2, extended | height, ECC-leaf signatures, hybrid-leaf signatures | [Document 2](02-funding-and-messages.md#6-commitment_signed) lists the two sets. Here they are one outcome: all verify, or the message is invalid. The SHRINCS funding signature, one of the hybrid-leaf signatures, is made with the leaf whose index is the height, unless it is stateless (rule C4). |
| `revoke_and_ack` | BOLT 2 | the height it revokes | |
| `update_noop` | 129, PR 867 | `channel_id` | A request for the turn. |
| `yield` | 138, PR 867 | `channel_id` | Hands the turn over in answer to `update_noop`. |
| `channel_reestablish` | BOLT 2, extended | `next_commitment_number`, `next_revocation_number`, TLV `turn_unfinished` | The TLV is new here, type 74 with an empty value; see rule E2. |

`update_fee` does not exist in this channel type (rule G3).

## 4. Per-node state

A node is in one of seven phases. The holder's phases are HoldIdle, Building,
Signed and Revoked; the other node's are WaitIdle, Following and Answered.
HoldIdle and WaitIdle are the resting phases.

| Phase | Holds the turn | Meaning | Data the phase carries |
|---|---|---|---|
| HoldIdle | yes | Has sent nothing in this turn. | none |
| Building | yes | Has sent at least one update, not `commitment_signed`. | the turn's updates |
| Signed | yes | Has sent `commitment_signed` for the peer's next commitment. | the turn's updates; the in-flight commitment and its digest |
| Revoked | yes | Has received the peer's `revoke_and_ack`; awaits its `commitment_signed`. | the turn's updates |
| WaitIdle | no | Has received no update of the peer's turn. | whether an `update_noop` is outstanding |
| Following | no | Has received at least one update of the peer's turn. | the updates received |
| Answered | no | Has accepted the peer's `commitment_signed` and answered it. | the in-flight commitment it signed and its digest |

Besides the phase, a node has its current commitment and the peer's current
commitment as it knows it. "Has started its own turn" (PR 867's condition for
ignoring a request) means the phase is Building, Signed or Revoked.

```mermaid
stateDiagram-v2
    [*] --> HoldIdle: lesser node id
    [*] --> WaitIdle: greater node id
    HoldIdle --> Building: send update
    Building --> Building: send update
    Building --> Signed: persist, send commitment_signed
    Signed --> Revoked: receive revoke_and_ack, persist
    Revoked --> WaitIdle: receive commitment_signed, persist, send revoke_and_ack
    HoldIdle --> WaitIdle: receive update_noop, send yield
    WaitIdle --> WaitIdle: send update_noop
    WaitIdle --> HoldIdle: receive yield
    WaitIdle --> Following: receive update
    Following --> Following: receive update
    Following --> Answered: receive commitment_signed, persist, send revoke_and_ack and commitment_signed
    Answered --> HoldIdle: receive revoke_and_ack, persist
    HoldIdle --> Reestablishing: disconnect or crash
    Building --> Reestablishing: disconnect or crash
    Signed --> Reestablishing: disconnect or crash
    Revoked --> Reestablishing: disconnect or crash
    WaitIdle --> Reestablishing: disconnect or crash
    Following --> Reestablishing: disconnect or crash
    Answered --> Reestablishing: disconnect or crash
    Reestablishing --> HoldIdle: no turn unfinished, lesser node id
    Reestablishing --> WaitIdle: peer's turn unfinished, or ours ending, or greater node id
    Reestablishing --> Signed: our turn signed and unfinished
    Reestablishing --> Revoked: our turn revoked and unfinished
    Reestablishing --> Answered: peer's turn answered and unfinished
    Reestablishing --> Failed: channel_reestablish cannot be reconciled
```

Any protocol violation (a receiver rule below that says "fail the channel")
leads from any phase to Failed. Those edges are left out of the diagram.

## 5. Rules

Each rule has an identifier, and the tests in `ledger/` name the rule they pin.
Every rule of this section is in the TLA+ model, the P model and the ledger;
[section 12](#12-rule-map) says where.

### General

- **G1.** A node MUST track whose turn it is. When the channel opens, the
  node with the lesser node id holds the turn and both current commitments
  are at height 0.
- **G2.** The turn changes hands only by rule R2 and R3 (the
  `revoke_and_ack` that ends a turn), by rules N2 and N5 (`yield`), and by
  the reconnection rules E3 to E6. The `revoke_and_ack` that the non-holder
  sends in the middle of a turn does not change the turn.
- **G3.** A node MUST NOT send `update_fee`. A node that receives
  `update_fee` MUST fail the channel.
- **G4.** "Fail the channel" means BOLT 2's behaviour on a protocol
  violation: send `error` and stop updating. A `channel_reestablish`
  received outside reconnection fails the channel.

Model checked: G2 is property P6, `TurnExclusive`.

### Updates

Sender:

- **U1.** A node MUST NOT send an update unless it holds the turn and has
  not sent `commitment_signed` in it (HoldIdle or Building). Sending an
  update moves it to Building. A node that does not hold the turn sends
  only `update_noop` (rule N1), never an update.
- **U2.** An `update_add_htlc` MUST carry the sender's next HTLC id: ids
  are allocated in order from 0, and an id whose add was forgotten on
  reconnection (rule E1) is used again.
- **U3.** A node MUST NOT send `update_fulfill_htlc` or `update_fail_htlc`
  unless the HTLC was offered by the peer, is irrevocably committed, and
  was not already removed in this turn.

Receiver:

- **U4.** A node that receives an update while not in WaitIdle or
  Following MUST fail the channel. This includes a holder that receives an
  update. PR 867 would have the holder ignore the update if it has started
  its own turn, and otherwise yield and process it (section 1). Here no
  honest node sends an update out of turn (rule U1), so receiving one is a
  violation (section 9, point 2).
- **U5.** A node that receives an `update_add_htlc` whose id is not the
  sender's next id MUST fail the channel.
- **U6.** A node that receives a removal of an HTLC it did not offer, that
  is not irrevocably committed, or that was already removed in this turn
  MUST fail the channel.
- **U7.** On receiving a valid update, a node moves to Following. Any
  `update_noop` it had outstanding is void: the holder has started its
  turn, and the turn will reach this node when that turn ends.

Proved for the Lean ledger model, one node: no reachable state has an HTLC
fulfilled in one of the node's commitments and failed in the other
(`no_settle_and_fail`, in
[`Invariants.lean`](../formal/lean/PqChannels/Ledger/Invariants.lean)).

### `commitment_signed`

Sender:

- **C1.** The holder MUST send exactly one `commitment_signed` in its
  turn, in Building, after at least one update. It signs the peer's
  commitment at the peer's current height plus one, which is the peer's
  current commitment with this turn's updates applied. It moves to Signed.
  The holder MUST NOT send `commitment_signed` in HoldIdle: there are no
  empty turns.
- **C2.** A node in Following that accepts the holder's
  `commitment_signed` (rule C7) MUST send `revoke_and_ack` for its previous
  commitment and then `commitment_signed` for the holder's commitment at
  the holder's current height plus one, with the same HTLCs as its own new
  commitment. It moves to Answered.
- **C3.** A node MUST NOT send `commitment_signed` in any other case. In
  particular, a node that does not hold the turn never signs before it
  holds the turn (design doc, change 1).
- **C4.** A stateful SHRINCS funding signature in a `commitment_signed` for
  the peer's commitment number *n* MUST be made with leaf *n* of the sender's
  `pq_funding_key`, and with no other leaf. The signature is stateless, and
  so uses no leaf, in two cases that [document
  2](02-funding-and-messages.md#3-the-commitment-number-as-the-leaf-index)
  states: the sender MUST sign statelessly when it has lost its record of the
  leaves it has used, or may have (rule LF8), and MAY once *n* is past the
  last commitment leaf (rule LF7). In no case does a node sign commitment *n*
  with a leaf other than *n*.
  A retransmission of a commitment MUST carry the same digest: it is the
  same message, signed with the same leaf or with the same stateless
  signature.
- **C5.** The node MUST persist per rule S2 before it sends the
  `commitment_signed`.

Receiver:

- **C6.** A node that receives `commitment_signed` while not in Following
  or Revoked MUST fail the channel. This covers a signature out of turn
  (from a node that does not hold the turn) and a duplicate.
- **C7.** The receiver MUST check that the height is its current height
  plus one, that the signature is over the commitment it computes (its
  current commitment with the turn's updates), and that the ECC-leaf signatures
  and the hybrid-leaf signatures all verify. If any check fails it MUST fail the channel and
  MUST NOT revoke.
- **C8.** A node in WaitIdle that receives `commitment_signed` MUST fail
  the channel: a turn with no updates is not allowed.

Model checked: removing C3 and C6 (mutant `MutOutOfTurnSig`) breaks
`OneInFlight`, and removing C7's check of the hybrid-leaf signatures (mutant
`MutRevokeBeforeVerify`) breaks `BothHalves`, in TLC and in the P model. Proved
for the Lean ledger model, one node: a step that changes the node's own
commitment is the receipt of a verified `commitment_signed` for the next
height over the digest the node computes (`both_halves`, in
[`Properties.lean`](../formal/lean/PqChannels/Ledger/Properties.lean)). The
signatures themselves are one boolean in every model. No model has a stateless
signature: each takes leaves to be unbounded and every signature to use leaf
*n*. A stateless signature uses no leaf, so it cannot make a leaf sign twice
(P4), and P5 holds of it as of any other; that is argued here and not
modelled.

### `revoke_and_ack`

- **R1.** A node sends `revoke_and_ack` for its current commitment only
  after accepting the next one under rule C7, and only after the write of
  rule S2.
- **R2.** A node in Revoked that accepts the peer's `commitment_signed`
  MUST send `revoke_and_ack` for its previous commitment. This ends its
  turn: it moves to WaitIdle.
- **R3.** A node in Signed that receives `revoke_and_ack` for the peer's
  current commitment moves to Revoked. A node in Answered that receives
  `revoke_and_ack` for the peer's current commitment takes the turn and
  moves to HoldIdle. Any other `revoke_and_ack`, including one for another
  height, MUST fail the channel.

### `update_noop` and `yield`

- **N1.** A node MAY send `update_noop` only in WaitIdle with no
  `update_noop` outstanding. It then has one outstanding until it receives
  `yield`, until it receives an update (rule U7), or until reconnection.
- **N2.** A node in HoldIdle that receives `update_noop` MUST reply with
  `yield` and moves to WaitIdle.
- **N3.** A node in any other phase MUST ignore `update_noop`. This covers
  a holder that has started its turn (PR 867's rule) and a node that does
  not hold the turn, which can legitimately receive an `update_noop` that
  crossed a turn transfer.
- **N4.** A node MUST NOT send `yield` except under rule N2.
- **N5.** A node in WaitIdle with an `update_noop` outstanding that
  receives `yield` takes the turn and moves to HoldIdle. Any other `yield`
  MUST fail the channel.
- **N6.** Neither `update_noop` nor `yield` is persisted, and neither
  survives reconnection.

Model checked: removing N2 (mutant `MutNoYield`) breaks `TurnLiveness`.

## 6. Persistence

- **S1.** What a node persists, and so what survives a crash, is: its
  current commitment, the peer's current commitment, and one of four
  records of where it is in a turn.

  | Persisted record | Written in | Holds |
  |---|---|---|
  | AtRest | HoldIdle, Building, WaitIdle, Following | nothing more |
  | HolderSigned | Signed | the turn's updates; the in-flight commitment and its digest |
  | HolderRevoked | Revoked | the turn's updates |
  | ResponderAnswered | Answered | the in-flight commitment and its digest |

  A real node also persists the signatures, the per-commitment secrets and
  everything else BOLT 2 requires. The model and the ledger reduce those
  to the commitments.

- **S2.** These transitions write the whole persisted state in one write,
  and the write completes before any message the transition sends is
  released:

  | Transition | What changes |
  |---|---|
  | Building to Signed (C1) | HolderSigned with the turn's updates and the in-flight commitment and digest |
  | Following to Answered (C2) | new current commitment (the old one is revoked); ResponderAnswered with the in-flight commitment and digest |
  | Signed to Revoked (R3) | peer's current commitment advances; HolderRevoked |
  | Revoked to WaitIdle (R2) | new current commitment (the old one is revoked); AtRest |
  | Answered to HoldIdle (R3) | peer's current commitment advances; AtRest |

- **S3.** No other transition writes. In particular the updates of a turn
  are not persisted until it is signed, and a request or a yield is never
  persisted.

Rule S2 is the one the signature scheme needs: leaf *n* is released only
after a write recording commitment *n* and its digest, so after a crash the
node either retransmits the same message or never released the leaf. This
assumes a completed write is never lost; a rollback of only the write before a
`commitment_signed` the peer never received is not detected (open point 7).
The evidence:

| Artifact | Name | Standing |
|---|---|---|
| TLA+ | mutant `MutSignBeforePersist` releases first, and TLC finds one commitment number signed with two digests (`NoLeafReuse`) | model checked, bounded |
| P model | case `tcMutSignBeforePersist`, monitor `NoLeafReuse` | random schedules |
| Lean, [`Record.lean`](../formal/lean/PqChannels/Leaf/Record.lean) | `no_leaf_reuse_record`: with the guard, no commitment number is signed with two digests over every trace; `release_first_reuses`: without it, a five-step trace does | theorem about a model of one node |
| Lean, [`Properties.lean`](../formal/lean/PqChannels/Ledger/Properties.lean) | `persist_discipline`: a step writes exactly the new persisted state or nothing; `released_is_pending`: a step releases only its new state's in-flight record | theorem about the ledger model |

## 7. Reconnection

- **E1.** On a disconnection or a restart a node continues from its
  persisted state, and discards everything else: the updates of an
  unsigned turn (Building or Following), any outstanding `update_noop`, and
  which node held a resting turn. This is BOLT 2's rule that uncommitted
  updates are forgotten, applied by restoring from disk, as lnd does on
  every reconnection.
- **E2.** `channel_reestablish` carries `next_commitment_number` = own
  current height plus one, `next_revocation_number` = the peer's current
  height as known, and the TLV `turn_unfinished`, set exactly when the
  sender's persisted record is HolderSigned or HolderRevoked. The TLV is a
  flag: type 74 with a value of no bytes, present when it is set and absent
  when it is not ([document 2, section 4](02-funding-and-messages.md#4-tlv-types)).
  The number is a placeholder, and it is even because a node that did not
  know the field could not apply rules E3 to E6. Provisional.

Each node then decides from its persisted record and the peer's message. Let
*h* be the node's current height, *nc* and *nr* the peer's two counters, and
*p* the height of the node's persisted in-flight commitment, if it has one.
Define:

- *owes*: *nr* = *h* - 1 (the peer did not receive our last
  `revoke_and_ack`);
- *synced*: *nr* = *h*;
- *lacks*: there is an in-flight commitment and *nc* = *p* (the peer did not
  receive our last `commitment_signed`);
- *has*: *nc* = *p* + 1 if there is an in-flight commitment, otherwise *nc*
  = the peer's current height plus one.

| Rule | Persisted record | Condition | Resumes in | Retransmits |
|---|---|---|---|---|
| E3 | HolderSigned | *synced*, *lacks*, peer not `turn_unfinished` | Signed | the turn's updates in their original order, then the same `commitment_signed` (same digest) |
| E3 | HolderSigned | *synced*, *has*, peer not `turn_unfinished` | Signed | nothing; the peer resends its answer |
| E3 | HolderRevoked | *synced*, *has*, peer not `turn_unfinished` | Revoked | nothing; the peer resends its `commitment_signed` |
| E4 | ResponderAnswered | (*owes* or *synced*), (*lacks* or *has*), and (peer `turn_unfinished` or (*synced* and *has*)) | Answered | `revoke_and_ack` if *owes*, then `commitment_signed` (same digest) if *lacks* |
| E5 | AtRest | *has*, *owes*, peer not `turn_unfinished` | WaitIdle | the `revoke_and_ack` that ended our turn, which hands the peer the turn |
| E6 | AtRest | *has*, *synced*, peer `turn_unfinished` | WaitIdle | nothing; the peer replays its turn or awaits our answer |
| E6 | AtRest | *has*, *synced*, peer not `turn_unfinished` | HoldIdle if lesser node id, else WaitIdle | nothing |
| E7 | any | none of the above | Failed | nothing |

- **E8.** A node replaying its turn MUST send the same updates as before
  (PR 867's rule, quoted in section 1). The receiver needs no separate
  check: it computes the commitment from the updates it receives, and a
  different update set gives a different digest, which fails rule C7.

Every pair of persisted records that a run can produce is accepted by this
table, and every other pair is refused by at least one side: the Go test
`TestE7CannotSync` checks it over the persisted states of one turn, and
`HonestNeverFails` in TLC and P over their runs. Removing `turn_unfinished`
(mutant `MutNoTurnBit`) breaks `TurnExclusive`, and abandoning an unreceived
turn (`MutReplayNewUpdates`) breaks `ExactReplay`. The models and the ledger
hold `turn_unfinished` as a boolean. Its bytes are in the Lean codec of
`channel_reestablish` (`ChannelReestablishTlvs` in
[`Messages.lean`](../formal/chain/PqChain/Wire/Messages.lean)), which rejects
a record of type 74 that has a value.

## 8. Sequences

Figure 1, a turn. The numbers are heights when both start at *h*.

```mermaid
sequenceDiagram
    participant A as A (holder)
    participant B
    A->>B: update_add_htlc (one or more)
    Note over A: persist: B's h+1, its digest, updates
    A->>B: commitment_signed (B's h+1, A's leaf h+1)
    Note over B: check every signature (C7)<br/>persist: B's h+1, A's h+1 and its digest
    B->>A: revoke_and_ack (B's h)
    B->>A: commitment_signed (A's h+1, B's leaf h+1)
    Note over A: persist: B's current is h+1
    Note over A: check every signature<br/>persist: A's h+1
    A->>B: revoke_and_ack (A's h)
    Note over A: WaitIdle
    Note over B: persist: A's current is h+1<br/>HoldIdle: B holds the turn
```

Figure 2, a turn request answered with `yield`, and one that crosses the start
of the holder's turn.

```mermaid
sequenceDiagram
    participant A as A (holder, idle)
    participant B
    B->>A: update_noop
    Note over A: HoldIdle: rule N2
    A->>B: yield
    Note over B: HoldIdle: B holds the turn
    Note over A,B: later, A is WaitIdle and wants the turn, B starts a turn
    A->>B: update_noop
    B->>A: update_add_htlc
    Note over B: Building: rule N3, the noop is ignored
    B->>A: commitment_signed
    Note over A: the request is void (U7), and A gets the turn when B's turn ends
```

Figure 3, a reconnection in the middle of a turn: A's `commitment_signed` was
sent and B's answer was lost.

```mermaid
sequenceDiagram
    participant A as A (holder)
    participant B
    A->>B: update_add_htlc
    A->>B: commitment_signed (B's h+1)
    Note over B: persist (Answered)
    B--xA: revoke_and_ack (lost)
    B--xA: commitment_signed, A's h+1 (lost)
    Note over A,B: disconnect, then both restore from disk
    A->>B: channel_reestablish (nc=h+1, nr=h, turn_unfinished)
    B->>A: channel_reestablish (nc=h+2, nr=h)
    Note over B: E4: owes and lacks
    B->>A: revoke_and_ack (B's h)
    B->>A: commitment_signed (A's h+1, same digest)
    A->>B: revoke_and_ack (A's h)
    Note over B: B holds the turn
```

If B had never received A's `commitment_signed`, B's `channel_reestablish`
would be the same as at rest. Only `turn_unfinished` tells B that the turn is
A's; A then replays the update and the same `commitment_signed` (rule E3).

## 9. Open points settled here

Each was left open by PR 867 or by the brief for the first stage. The reasons
are in the design draft, under
["Points the turn protocol settles"](../design.md#points-the-turn-protocol-settles).

| No. | Point | Settled as | Rules |
|---:|---|---|---|
| 1 | What "has started its own turn" means | The holder has sent at least one update in this turn: phase Building, Signed or Revoked. | C1 |
| 2 | Whether an out-of-turn node may send updates before `yield` | No. It sends only `update_noop`, sends updates only once it holds the turn, and never signs before then. A holder that receives an update fails the channel, where PR 867 has it ignore the update or answer with `yield`. | U1, U4, N1, C3 |
| 3 | A `yield` that crosses the holder's own updates | Cannot happen. The race that remains, `update_noop` against the start of the holder's turn, is settled by N3 (figure 2). A `yield` after an update of the same turn is a violation, which TLC checks no honest run produces. | N2, N3, N5, U1 |
| 4 | Empty turns | Not allowed. | C1, C8 |
| 5 | Handing the turn back when the holder has nothing to send | The turn stays with the holder until the other node asks. There is no unsolicited `yield`. Its latency cost is open (section 11). | N4, N5 |
| 6 | What `channel_reestablish` carries | One TLV, `turn_unfinished`. Without it TLC finds both nodes holding the turn (mutant `MutNoTurnBit`). | E2 |
| 7 | An out-of-turn `commitment_signed` | A violation: the receiver fails the channel. With PR 867's rule restored TLC finds two commitments in flight (mutant `MutOutOfTurnSig`). | C6 |
| 8 | `update_fail_malformed_htlc` | Folded into `update_fail_htlc`: it removes an HTLC under the same conditions and leaves the same state. | U3, U6 |
| 9 | The resting turn after reconnection | It goes to the lesser node id, as in PR 867. | E6 |

## 10. Properties

The design draft's seven properties, refined into what the models check. The
names are the TLA+ definitions, the P monitors in
[`pmodel/src/spec.p`](../../pmodel/src/spec.p), the checks in
`ledger/harness_test.go`, and theorems in
[`Invariants.lean`](../formal/lean/PqChannels/Ledger/Invariants.lean) and
[`Properties.lean`](../formal/lean/PqChannels/Ledger/Properties.lean), which
are about one node's model and so cover at most the one-node part, and in
[`PqChain.Pair`](../formal/chain/README.md#two-nodes), which joins two of those
models by a network.

| No. | Property | Statement | TLA+ and P | Harness | Lean, one node |
|---|---|---|---|---|---|
| P1 | One commitment in flight | For each node, the commitments the peer has signed for it and it has not revoked number at most two (its current one and one next one). Over the channel they number at most three: only one next commitment exists at a time. | `OneInFlight` | `OneInFlight` | `heights` |
| P2 | Agreement | When both nodes are in a resting phase, both current commitments have the same height and the same HTLCs, and each node's view of the peer's commitment is the peer's commitment. | `Agreement` | `Agreement` | `views_agree` for one node's view; `agreement` of `PqChain.Pair` between the two nodes |
| P3 | Both halves or neither | A node revokes height *k* only after accepting a `commitment_signed` for height *k* + 1 whose ECC-leaf and hybrid-leaf signatures all verified. | `BothHalves` | `BothHalves` | `both_halves` |
| P4 | No leaf signs twice | For each node, no commitment number is signed with two different digests, across turns, yields, retransmissions, disconnections and crashes. Since leaf *n* signs commitment *n*, this is the statement that no leaf of the node's `pq_funding_key` signs two different messages. P5 implies it. | `NoLeafReuse` | `NoLeafReuse` | `ledger_no_leaf_reuse` |
| P5 | Exact replay | Every `commitment_signed` ever sent for a given owner and height carries the same digest, and for the holder's signature the same turn updates. A retransmission is the original. | `ExactReplay` | `ExactReplay` | the digest part, by `ledger_no_leaf_reuse` |
| P6 | One holder | At no moment do both nodes hold the turn. | `TurnExclusive` | `TurnExclusive` | `one_holder` of `PqChain.Pair` |
| P7 | Turn liveness | Under weak fairness of each node's protocol steps and of reconnection, with finitely many faults, a node that wants the turn eventually holds it, unless the channel failed. No reachable state is a deadlock. | `TurnLiveness`; in TLA+ also TLC's deadlock check | `liveness` at the end of each run | `liveness` of `PqChain.Pair`, under its hypothesis `Fair` |
| P8 | Honest runs do not fail | The channel fails only after a corrupted `commitment_signed`; honest nodes never violate each other's receiver rules or fail to reestablish. | `HonestNeverFails` | every violation and every reestablish error | `never_fails` of `PqChain.Pair`, with no corruption modelled |
| P9 | Forwarding | Every locked-in update is handed on exactly once. | not modelled | not checked | not stated |

The models also check `PersistDiscipline`: what is on disk is always the
persisted projection of the node's state, so no transition changed persisted
state without writing it. It is a TLA+ invariant, an assertion of the P node,
and the Lean theorem `persist_discipline`; the harness checks the same at
every step and also that a step's write is exactly the new persisted state.

## 11. Not specified here

Amounts, fees, data loss recovery, shutdown, splicing, the end of a
`pq_funding_key` tree, forwarding (P9), the receiver-side leaf check, two
reconnection gaps and the latency of turn taking are left out. [Appendix B,
section 3](appendix-open.md#3-not-specified-by-the-turn-protocol) lists each
with its open point.

## 12. Rule map

The P column is from [`pmodel/README.md`](../../pmodel/README.md#rule-to-handler-map).
The Lean ledger model ([`Model.lean`](../formal/lean/PqChannels/Ledger/Model.lean))
follows package `ledger` declaration by declaration, so its column would repeat
the ledger's; the two are tied by a [differential
check](../formal/lean/README.md#the-differential-check).

| Rule | TLA+ (`tla/TurnProtocol.tla`) | P (`pmodel/src/node.p`) | Ledger (`ledger/`) |
|---|---|---|---|
| G1 | `InitMem`, `Init` | `Init` entry | `New` |
| G2 | checked as the invariant `TurnExclusive` | `RecvRevocation`, `RecvYield`, `OnReestablish` are the only places the phase crosses between holder and non-holder | checked as `TurnExclusive` in `harness_test.go` |
| G3 | no `update_fee` message exists | `MsgKind` has no `update_fee` | no `update_fee` message exists |
| G4 | a violation sets `failed`; the model sends no stray `channel_reestablish` | `Violate`; `OnMsg` on `M_REEST` | `*Violation`; `Receive` on `ChannelReestablish` |
| U1 | `user` process: add and removal guards on `HoldIdle`, `Building` | `HolderCheck`, `CmdAdd`, `CmdRemove` | `Add`, `Fulfill`, `Fail` via `holderUpdates` |
| U2 | `NextId` in the add branch of `user` | `CmdAdd` (`NextId`) | `Add` |
| U3 | `Removable(mem[n], Peer(n), i)` in `user` | `CmdRemove` (`RemovableErr`) | `removable` in `remove` |
| U4, U7 | `Recv`, cases `"add"`, `"ful"`, `"fail"`: phase guard, `req` cleared | `RecvUpdate` | `receiveUpdate` |
| U5 | `Recv`, case `"add"`: `NextId` | `RecvUpdate` | `receiveUpdate`, `ErrBadHtlcID` |
| U6 | `Recv`, cases `"ful"`, `"fail"`: `Removable(s, n, id)` | `RecvUpdate` | `receiveUpdate`, `removable` |
| C1, C4, C5 | `SignRes` and the sign branch of `proto` | `CmdSign` | `Sign` |
| C2, C4 | `RecvSig`, phase Following | `RecvSig`, phase Following | `receiveSig`, case `Following` |
| C3, C6 | `RecvSig` returns `Bad` outside Following and Revoked | `CmdSign`; `RecvSig`, the other phases | `receiveSig`, default case |
| C7 | `RecvSig`, `good` | `CheckSig` | `checkSig` |
| C8 | `RecvSig` returns `Bad` in WaitIdle | `RecvSig`, the other phases | `receiveSig`, case `WaitIdle` |
| R1, R2 | `RecvSig`, phases Following and Revoked | `RecvSig`: `Persist` before `Stage` | `receiveSig` |
| R3 | `Recv`, case `"raa"` | `RecvRevocation` | `receiveRevocation` |
| N1 | the request branch of `proto` | `CmdRequest` | `RequestTurn` |
| N2, N3 | `Recv`, case `"noop"` | `RecvNoop` | `receiveNoop` |
| N4 | `yield` is sent only in the `"noop"` case | a yield is built only in `RecvNoop` | `Yield` is sent only by `receiveNoop` |
| N5 | `Recv`, case `"yield"` | `RecvYield` | `receiveYield` |
| N6, S3 | `Project` drops `req`; non-persisting branches leave `disk` unchanged | `req` is not part of `tDisk`; `Persist` is called only by `CmdSign`, `RecvSig`, `RecvRevocation` | `Step.Persist` is nil |
| S1 | `Project` | `tDisk`, `Project` | `Restore`, `Restored`, `Persisted` |
| S2 | `disk[self] := Project(...)` where `r.persist` is set, and in the sign branch | `Persist` then `Stage`, released from state `Pending` | `Ledger.persisted` |
| E1 | `link` rebuilds `mem` from `disk` | `Reconnect` | `Restored.Reestablish` |
| E2 | `ReestMsg` | `Reconnect` | `Restored.ChannelReestablish` |
| E3 to E7 | `Reest` | `OnReestablish` | `Restored.Reestablish`, `SyncPlan` |
| E8 | the replay is `UpdMsgs(d.upd)` from disk | `OnReestablish` replays `upd` from disk | `ReplayTurn` from `HolderSigned.Updates` |
