# The turn-taking update protocol

Status: draft, 2026-12-07. This is the normative description of how two
nodes of a pq-lightning-channels channel exchange updates and commitment
signatures. Three artifacts implement it and must agree with it: this
text, the TLA+ model in [`tla/TurnProtocol.tla`](../../tla/TurnProtocol.tla)
and the Go package [`ledger`](../../ledger). Where they disagree, this text
is wrong unless the model or the code shows a bug in it, in which case all
three change together. [Section 12](#12-rule-map) maps every rule to the
TLA+ action and the ledger method that implement it.

Nothing here is a security proof. The model checks a small bounded
instance and the property tests check random runs; both are evidence about
the rules, not a proof that the rules are safe.

## 1. Sources

The protocol is BOLTs pull request 867, `option_simplified_update`, by
Rusty Russell, closed on 2026-05-30, with two changes that
[docs/design.md](../design.md) makes for this channel type. The diff was
read in full from `gh pr diff 867 -R lightning/bolts` on 2026-12-07. Its
review thread holds one comment, from the author, asking that it be
revived. BOLT text is CC-BY 4.0; quoted fragments below are attributed to
the pull request.

The fragments this spec relies on:

- Turn start: "starting with the peer with the lesser SEC1-encoded node_id"
  (PR 867).
- Turn transfer: a node gives up its turn on "sending `revoke_and_ack`"
  and accepts it on "receiving `revoke_and_ack`" (PR 867). Section 3 says
  which `revoke_and_ack` this means.
- The request: "an `update_noop` can be used to prompt a `yield`" (PR 867,
  rationale).
- Reconnection: the unfinished turn's node "MUST retransmit the same
  updates as their previous turn" (PR 867).

The rest of PR 867's requirements are either replaced (section 9 says
which and why) or are BOLT 2 unchanged. BOLT 2's `channel_reestablish`
fields are used with their BOLT 2 meaning: `next_commitment_number` is the
number of the next `commitment_signed` the sender expects to receive, one
more than its current commitment's number, and `next_revocation_number` is
the number of the next `revoke_and_ack` it expects to receive, which is the
number of the peer's current commitment as the sender knows it.

The lnd `chanfsm` ledger (branch `chanfsm-ledger`, read 2026-12-07) is the
model for the shape of the Go code: an immutable value per node, a
separate restored type, and a reestablish function that returns a sealed
plan. The content differs, because this protocol is simpler.

## 2. Terms

**A** and **B.** The two nodes. A has the lesser node id, compared as
SEC1-encoded public keys, as in PR 867.

**Turn.** At any moment at most one node *holds the turn*. Only the holder
proposes updates. A turn is the exchange in figure 1: updates and
`commitment_signed` from the holder, `revoke_and_ack` and
`commitment_signed` from the other node, then `revoke_and_ack` from the
holder, which ends the turn and hands it to the other node.

**Height.** A commitment's commitment number. Each node has a *current*
commitment, the newest one it has not revoked. Both start at height 0.
Every completed turn raises both current heights by one, so when no turn is
in progress the two heights are equal.

**HTLC.** In this document an HTLC is any entry of a commitment that is
added, then fulfilled or failed. Its lock is a hash, or a point, in which
case the channel spec calls it a PTLC ([channel spec](channel.md), section
19). No rule here depends on which. The kind of lock is part of the
commitment, so it is part of what a `commitment_signed` signs. The reference
code and the models record the kind and nothing else about the lock.

**Irrevocably committed.** An HTLC is irrevocably committed when it is in
both nodes' current commitments, as in BOLT 2.

**Leaf.** Each node's `pq_funding_key` is a stateful SHRINCS key. A leaf is
one index of it, and must never sign two different messages. Leaf *n*
signs the peer's commitment number *n*, starting with commitment 0 during
funding. There is no separate counter.

**Digest.** The message a leaf signs, reduced in the model to the
commitment's owner, height and HTLC statuses. Both nodes compute the same
digest for the same commitment.

**Persist.** Write to durable storage such that a crash after the write
does not lose it.

## 3. Messages

| Message | Type | Fields used here | Notes |
|---|---|---|---|
| `update_add_htlc` | BOLT 2 | the sender's HTLC id | |
| `update_fulfill_htlc` | BOLT 2 | the id of an HTLC the receiver offered | |
| `update_fail_htlc` | BOLT 2 | the id of an HTLC the receiver offered | |
| `update_fail_malformed_htlc` | BOLT 2 | as `update_fail_htlc` | The model and the ledger fold it into `update_fail_htlc`: its effect on the protocol state is the same. |
| `commitment_signed` | BOLT 2, extended | height, ECC-leaf signatures, hybrid-leaf signatures | The two sets are the message's two halves, and [the channel spec](channel.md) lists them. Here they are one outcome: all verify, or the message is invalid. The SHRINCS funding signature, which is among the hybrid-leaf signatures, is made with the leaf whose index is the height. |
| `revoke_and_ack` | BOLT 2 | the height it revokes | |
| `update_noop` | 129, PR 867 | `channel_id` | A request for the turn. |
| `yield` | 138, PR 867 | `channel_id` | Hands the turn over in answer to `update_noop`. |
| `channel_reestablish` | BOLT 2, extended | `next_commitment_number`, `next_revocation_number`, TLV `turn_unfinished` | The TLV is new here; see rule E2. |

`update_fee` does not exist in this channel type (rule G3).

## 4. Per-node state

A node is in one of seven phases. The holder's phases are HoldIdle,
Building, Signed and Revoked; the other node's are WaitIdle, Following and
Answered. HoldIdle and WaitIdle are the resting phases.

| Phase | Holds the turn | Meaning | Data the phase carries |
|---|---|---|---|
| HoldIdle | yes | Has sent nothing in this turn. | none |
| Building | yes | Has sent at least one update, not `commitment_signed`. | the turn's updates |
| Signed | yes | Has sent `commitment_signed` for the peer's next commitment. | the turn's updates; the in-flight commitment and its digest |
| Revoked | yes | Has received the peer's `revoke_and_ack`; awaits its `commitment_signed`. | the turn's updates |
| WaitIdle | no | Has received no update of the peer's turn. | whether an `update_noop` is outstanding |
| Following | no | Has received at least one update of the peer's turn. | the updates received |
| Answered | no | Has accepted the peer's `commitment_signed` and answered it. | the in-flight commitment it signed and its digest |

Besides the phase, a node has its current commitment and the peer's
current commitment as it knows it.

"Has started its own turn" (PR 867's condition for ignoring a request)
means the phase is Building, Signed or Revoked.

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

Any protocol violation (a receiver rule below that says "fail the
channel") leads from any phase to Failed. Those edges are left out of the
diagram.

## 5. Rules

Each rule has an identifier. Tests in `ledger/` name the rule they pin.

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
  update, which PR 867 would have it ignore (section 9).
- **U5.** A node that receives an `update_add_htlc` whose id is not the
  sender's next id MUST fail the channel.
- **U6.** A node that receives a removal of an HTLC it did not offer, that
  is not irrevocably committed, or that was already removed in this turn
  MUST fail the channel.
- **U7.** On receiving a valid update, a node moves to Following. Any
  `update_noop` it had outstanding is void: the holder has started its
  turn, and the turn will reach this node when that turn ends.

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
- **C4.** The SHRINCS funding signature in a `commitment_signed` for the
  peer's commitment number *n* MUST be made with leaf *n* of the sender's
  `pq_funding_key`.
  A retransmission of a commitment MUST carry the same digest: it is the
  same message, signed with the same leaf.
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

Rule S2 is the one the signature scheme needs. Leaf *n* is released only
inside a `commitment_signed` for commitment *n*, after a write recording
that commitment and its digest. After a crash the node either has that
record, and so retransmits the same message, or never released the leaf.
Mutant `MutSignBeforePersist` in `tla/` releases first, and TLC finds one
commitment number signed with two different digests. This assumes a
completed write is never lost. A rollback already loses funds under BOLT
2, and rule E7 fails a node whose state is behind its peer's before it
signs; a rollback of only the write before a `commitment_signed` the peer
never received is not detected.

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
  sender's persisted record is HolderSigned or HolderRevoked.

Each node then decides from its persisted record and the peer's message.
Let *h* be the node's current height, *nc* and *nr* the peer's two
counters, and *p* the height of the node's persisted in-flight commitment,
if it has one. Define:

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
table, and every other pair is refused by at least one side. The test
`TestE7CannotSync` checks that over the persisted states of one turn; TLC
checks the property `HonestNeverFails` over all bounded runs.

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

Figure 2, a turn request answered with `yield`, and one that crosses the
start of the holder's turn.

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

Figure 3, a reconnection in the middle of a turn: A's `commitment_signed`
was sent and B's answer was lost.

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

If instead B had never received A's `commitment_signed`, B's
`channel_reestablish` would be the same as at rest. Only `turn_unfinished`
tells B that the turn is A's; A then replays the update and the same
`commitment_signed` (rule E3).

## 9. Open points settled here

Each of these was left open by PR 867 or by the brief for this stage.

1. **What "has started its own turn" means.** The holder has sent at least
   one update in this turn: phase Building, Signed or Revoked. Since a
   turn's first message is always an update (rule C1), this is the same
   as "has sent any message of its turn". Rationale: it is the only point
   at which the other node can have seen part of the turn.

2. **Whether an out-of-turn node may send updates before `yield`.** No.
   An out-of-turn node sends only `update_noop`, and sends updates only
   once it holds the turn (rules U1, N1). It never signs before it holds
   the turn (rule C3). Rationale: PR 867's optimistic updates need a rule
   for dropping them when the holder starts its own turn, and a rule for
   which updates a later turn includes; this rule needs neither. The cost
   is small: the requester's `commitment_signed` cannot leave before the
   `yield` arrives in either design, so the turn completes after the same
   number of round trips. What is lost is only that the update messages
   themselves travel after the `yield` instead of before it, which matters
   only when the updates are large compared to the round trip. Not
   measured.

3. **A `yield` that crosses the holder's own updates.** It cannot happen.
   A holder yields only in HoldIdle (rule N2), so it has sent no update in
   the turn it yields, and after yielding it does not hold the turn and
   sends no update (rule U1). The out-of-turn node sends no updates to be
   crossed (point 2). The race that remains is `update_noop` against the
   start of the holder's turn, and rule N3 settles it: the holder ignores
   the request and the requester gets the turn when that turn ends
   (figure 2). A `yield` that arrives after an update of the same turn is
   a violation (rule N5), which TLC checks no honest run produces.

4. **Empty turns.** Not allowed. A holder MUST NOT sign a turn with no
   updates (rule C1), and a `commitment_signed` that opens a turn is a
   violation (rule C8). Rationale: an empty turn would spend a leaf of each
   node's `pq_funding_key` to change nothing, and its only use, handing
   the turn over, is what `yield` is for.

5. **Handing the turn back when the holder has nothing to send.** The turn
   stays with the holder until the other node asks for it. There is no
   unsolicited `yield` (rule N4). Rationale: an unsolicited `yield` would
   need rule N5 to accept a `yield` with no request outstanding, and so
   one more case in which the two nodes must agree. The cost is that a node
   that does not hold the turn always pays one round trip (`update_noop`,
   `yield`) before it can send. In a busy channel this rarely applies,
   since each turn hands the turn to the other node. The latency cost is
   open (section 11).

6. **What `channel_reestablish` carries.** One TLV, `turn_unfinished`
   (rule E2). Rationale: BOLT 2's two counters cannot tell the other node
   that a turn is unfinished when the holder's `commitment_signed` was
   never received. In that state (holder persisted HolderSigned, the other
   node never wrote) the other node's persisted state is exactly its state
   before the turn, and the holder's two counters are the same as at rest.
   PR 867's test, that a node's sent `next_commitment_number` exceeds its
   received `next_revocation_number`, is true for both nodes at rest under
   BOLT 2's definitions (*h* + 1 > *h*), so it cannot be used as written.
   Without the field, if the holder is the greater node id, the lesser one
   takes the turn by rule E6 while the holder replays: both hold the turn.
   Mutant `MutNoTurnBit` removes the field and TLC finds exactly that.

7. **An out-of-turn `commitment_signed`.** A protocol violation: the
   receiver fails the channel (rule C6). PR 867 would have it ignored, but
   an ignored signature is a spent leaf over a commitment the signer must
   then never sign differently, and the receiver still holds a valid
   signature for a commitment that the protocol has abandoned. Mutant
   `MutOutOfTurnSig` restores PR 867's rule and TLC finds two commitments
   in flight at once.

8. **`update_fail_malformed_htlc`.** Folded into `update_fail_htlc`. It
   removes an HTLC under the same conditions and leaves the same state.

9. **The resting turn after reconnection.** It goes to the lesser node id
   (rule E6), as in PR 867. A turn transfer by `yield` is not persisted,
   so this is the only rule both nodes can apply to the same facts. The
   greater node may lose an idle turn on reconnection, which costs it one
   `update_noop` round trip.

## 10. Properties

The design doc lists seven properties. Here they are refined into
statements the model and the harness check. The names are those of the
TLA+ definitions in `tla/TurnProtocol.tla` and of the checks in
`ledger/harness_test.go`.

| No. | Property | Statement | TLA+ | Harness |
|---|---|---|---|---|
| P1 | One commitment in flight | For each node, the commitments the peer has signed for it and it has not revoked number at most two (its current one and one next one). Over the channel they number at most three: only one next commitment exists at a time. | `OneInFlight` | `OneInFlight` |
| P2 | Agreement | When both nodes are in a resting phase, both current commitments have the same height and the same HTLCs, and each node's view of the peer's commitment is the peer's commitment. | `Agreement` | `Agreement` |
| P3 | Both halves or neither | A node revokes height *k* only after accepting a `commitment_signed` for height *k* + 1 whose ECC-leaf and hybrid-leaf signatures all verified. | `BothHalves` | `BothHalves` |
| P4 | No leaf signs twice | For each node, no commitment number is signed with two different digests, across turns, yields, retransmissions, disconnections and crashes. Since leaf *n* signs commitment *n*, this is the statement that no leaf of the node's `pq_funding_key` signs two different messages. P5 implies it. | `NoLeafReuse` | `NoLeafReuse` |
| P5 | Exact replay | Every `commitment_signed` ever sent for a given owner and height carries the same digest, and for the holder's signature the same turn updates. A retransmission is the original. | `ExactReplay` | `ExactReplay` |
| P6 | One holder | At no moment do both nodes hold the turn. | `TurnExclusive` | `TurnExclusive` |
| P7 | Turn liveness | Under weak fairness of each node's protocol steps and of reconnection, with finitely many faults, a node that wants the turn eventually holds it, unless the channel failed. No reachable state is a deadlock. | `TurnLiveness`, TLC's deadlock check | `liveness` at the end of each run |
| P8 | Honest runs do not fail | The channel fails only after a corrupted `commitment_signed`; honest nodes never violate each other's receiver rules or fail to reestablish. | `HonestNeverFails` | every violation and every reestablish error |
| P9 | Forwarding | Every locked-in update is handed on exactly once. | not modelled | not checked |

The model also checks `PersistDiscipline`: what is on disk is always the
persisted projection of the node's state, so no transition changed
persisted state without writing it. The harness checks the same at every
step and also that a step's write is exactly the new persisted state.

## 11. Not specified here

- Fees, amounts, dust, reserve and `max_accepted_htlcs`. The ledger has no
  amounts.
- The contents and sizes of the two halves of `commitment_signed`, which are
  its ECC-leaf signatures and its hybrid-leaf signatures, and the
  per-commitment `pq_htlc_key`. [The channel spec](channel.md) specifies them.
- Data loss recovery: BOLT 2's `your_last_per_commitment_secret` and
  `my_current_per_commitment_point`. A node that finds its state behind
  the peer's fails the channel under rule E7.
- Shutdown, splicing and the quiescence they need.
- The end of a `pq_funding_key` tree, after which the channel splices to
  fresh keys or signs statelessly (design doc, "The funding key's budget").
- Forwarding (P9).
- The receiver-side leaf check. `pqsig.Verify` now checks that the leaf
  named in a stateful signature is the leaf for the commitment number: the
  depth and the leaf index must equal the expected depth and the height, in
  the form the SHRINCS encoding of btcd pull request 2707 allows (see
  `pqsig/README.md`). What stays open is whether this spec states the check
  as a rule, which depends on the encoding becoming final, and how a
  stateless signature, which names no leaf, is tied to its height. There is
  no index to track: rule C7 accepts only the receiver's next height, so it
  never accepts two messages under one leaf of the peer's key.
- **Open point, not a rule: a local command during reconnection.** What a
  node does with a command from its owner (add, fulfill, fail, sign or
  request the turn) given after it reconnects and before it receives the
  peer's `channel_reestablish`. The state machine (`chanfsm`) and the P model
  both refuse it. The ledger has no state for it, since a restored node has
  no ledger to ask until the peer's message arrives.
- **Open point, not a rule: a first message that is not
  `channel_reestablish`.** What a node does if, after reconnecting, the
  peer's first message is anything else. BOLT 2 requires
  `channel_reestablish` first. The state machine (`chanfsm`, with
  `ErrReestablishFirst`) and the P model both fail the channel.
- The latency cost of turn taking, and whether an idle holder should hand
  the turn back unasked (point 5). Not measured.

## 12. Rule map

| Rule | TLA+ (`tla/TurnProtocol.tla`) | Ledger (`ledger/`) |
|---|---|---|
| G1 | `InitMem`, `Init` | `New` |
| G3 | no `update_fee` message exists | no `update_fee` message exists |
| G4 | a violation sets `failed`; the model sends no stray `channel_reestablish` | `*Violation`; `Receive` on `ChannelReestablish` |
| U1 | `user` process: add and removal guards on `HoldIdle`, `Building` | `Add`, `Fulfill`, `Fail` via `holderUpdates` |
| U2 | `NextId` in the add branch of `user` | `Add` |
| U3 | `Removable(mem[n], Peer(n), i)` in `user` | `removable` in `remove` |
| U4, U7 | `Recv`, cases `"add"`, `"ful"`, `"fail"`: phase guard, `req` cleared | `receiveUpdate` |
| U5 | `Recv`, case `"add"`: `NextId` | `receiveUpdate`, `ErrBadHtlcID` |
| U6 | `Recv`, cases `"ful"`, `"fail"`: `Removable(s, n, id)` | `receiveUpdate`, `removable` |
| C1, C4, C5 | `SignRes` and the sign branch of `proto` | `Sign` |
| C2, C4 | `RecvSig`, phase Following | `receiveSig`, case `Following` |
| C3, C6 | `RecvSig` returns `Bad` outside Following and Revoked | `receiveSig`, default case |
| C7 | `RecvSig`, `good` | `checkSig` |
| C8 | `RecvSig` returns `Bad` in WaitIdle | `receiveSig`, case `WaitIdle` |
| R1, R2 | `RecvSig`, phases Following and Revoked | `receiveSig` |
| R3 | `Recv`, case `"raa"` | `receiveRevocation` |
| N1 | the request branch of `proto` | `RequestTurn` |
| N2, N3 | `Recv`, case `"noop"` | `receiveNoop` |
| N4 | `yield` is sent only in the `"noop"` case | `Yield` is sent only by `receiveNoop` |
| N5 | `Recv`, case `"yield"` | `receiveYield` |
| N6, S3 | `Project` drops `req`; non-persisting branches leave `disk` unchanged | `Step.Persist` is nil |
| S1 | `Project` | `Restore`, `Restored`, `Persisted` |
| S2 | `disk[self] := Project(...)` where `r.persist` is set, and in the sign branch | `Ledger.persisted` |
| E1 | `link` rebuilds `mem` from `disk` | `Restored.Reestablish` |
| E2 | `ReestMsg` | `Restored.ChannelReestablish` |
| E3 to E7 | `Reest` | `Restored.Reestablish`, `SyncPlan` |
| E8 | the replay is `UpdMsgs(d.upd)` from disk | `ReplayTurn` from `HolderSigned.Updates` |
