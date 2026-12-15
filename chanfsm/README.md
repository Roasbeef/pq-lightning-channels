# chanfsm

Package `chanfsm` is the state machine of one node of the turn protocol in
[docs/spec/01-turn-protocol.md](../docs/spec/01-turn-protocol.md). It is written
with the `protofsm` API of lnd pull request 11229 and is modelled on lnd's
`lnwallet/chanfsm`, but it is much smaller, because the `ledger` package
already decides everything the protocol decides. It covers the core channel
state machine only: there is no link, switch, wallet, funding flow,
transaction or script here.

## How it is built

```mermaid
flowchart LR
  D[driver or test] -- "event" --> S[state]
  S -- "calls" --> L[ledger.Ledger or ledger.Restored]
  L -- "next ledger, Step, or error" --> S
  S -- "next state and effects" --> D
  D -- "Persist: write" --> Disk[(disk)]
  D -- "Send: Seal with Signer" --> P((peer))
  P -- "Wire: Open with Verifier" --> D
```

A state wraps the node's `ledger.Ledger`, or the `ledger.Restored` it has on
disk while it has no connection. A transition (`ProcessEvent`) calls the one
ledger method the event names and turns the result into the next state and
a list of effects:

| Ledger result | Next state | Effects |
|---|---|---|
| a `Step` | the state of the new ledger's phase | `Persist` if `Step.Persist` is set, then `Send` if `Step.Send` is not empty |
| a `*ledger.Refusal` | the same state, same ledger | `Refused` |
| a `*ledger.Violation` | `Failed` | `FailChannel` |

The machine adds no protocol rule of its own, and re-checks nothing the
ledger checks. A transition does no I/O, starts no goroutine and reads no
clock. A caller drives a state with `protofsm.ApplyEvents`, one event at a
time on one goroutine, and carries out the effects in order. The tests'
driver (`node` in `helpers_test.go`) is a complete example.

There is no event for a lost connection. `Restart` is the only way into
`Disconnected`, and it builds the state from what is on disk: a driver that
loses the connection, crashes, or fails a write discards the machine and
calls `Restart` with its disk, so all three take the same path back (rule
E1), and no path builds the reconnection state from the ledger in memory.
That holds in `Reestablishing` too, whose persisted state is the disk's. A
`Failed` channel has no way back: the driver stops it on `FailChannel` and
does not restart it. The only way
from `Disconnected` to a working state is `Connect`, which sends
`channel_reestablish`, and then the peer's `channel_reestablish`, which goes
to `ledger.Restored.Reestablish`; the sealed `SyncPlan` it returns decides
the state and what is retransmitted.

## States

| State | Ledger phase | Holds |
|---|---|---|
| `HoldIdle` | `PhaseHoldIdle` | `ledger.Ledger` |
| `Building` | `PhaseBuilding` | `ledger.Ledger` |
| `Signed` | `PhaseSigned` | `ledger.Ledger` |
| `Revoked` | `PhaseRevoked` | `ledger.Ledger` |
| `WaitIdle` | `PhaseWaitIdle` | `ledger.Ledger` |
| `Following` | `PhaseFollowing` | `ledger.Ledger` |
| `Answered` | `PhaseAnswered` | `ledger.Ledger` |
| `Disconnected` | none | `ledger.Restored` |
| `Reestablishing` | none | `ledger.Restored`; our `channel_reestablish` is sent |
| `Failed` | none | the error; terminal |

The seven working states share one implementation and differ only in their
Go type, which exists so that the transition table can list each phase's
transitions apart. Only `stateOf` builds them, from the ledger's phase, so a
state's type always matches its ledger.

```mermaid
stateDiagram-v2
    [*] --> HoldIdle: New, lesser node id
    [*] --> WaitIdle: New, greater node id
    [*] --> Disconnected: Restart from disk
    HoldIdle --> Building: AddHTLC, FulfillHTLC, FailHTLC / Send
    Building --> Building: AddHTLC, FulfillHTLC, FailHTLC / Send
    Building --> Signed: SignCommitment / Persist, Send
    Signed --> Revoked: PeerRevokeAndAck / Persist
    Revoked --> WaitIdle: PeerCommitSig / Persist, Send
    HoldIdle --> WaitIdle: PeerNoop / Send yield
    WaitIdle --> WaitIdle: RequestTurn / Send update_noop
    WaitIdle --> HoldIdle: PeerYield
    WaitIdle --> Following: PeerUpdate
    Following --> Following: PeerUpdate
    Following --> Answered: PeerCommitSig / Persist, Send
    Answered --> HoldIdle: PeerRevokeAndAck / Persist
    Disconnected --> Reestablishing: Connect / Send channel_reestablish
    Reestablishing --> HoldIdle: E6 Resume, lesser node id
    Reestablishing --> WaitIdle: E6 Resume or Await
    Reestablishing --> WaitIdle: E5 ResendRevocation / Send
    Reestablishing --> Signed: E3 Await
    Reestablishing --> Signed: E3 ReplayTurn / Send
    Reestablishing --> Revoked: E3 Await
    Reestablishing --> Answered: E4 Await
    Reestablishing --> Answered: E4 ResendAnswer / Send
    Reestablishing --> Failed: E7 / FailChannel
    Failed --> [*]
```

Left out of the diagram: every working state goes to `Failed` with
`FailChannel` on a peer message the ledger rejects, and a command the ledger
refuses loops back with `Refused`. `Reestablishing` also fails on a peer
message that is not `channel_reestablish`. The table lists all of these. No
arrow leads from a working state or `Reestablishing` back to `Disconnected`:
the driver discards the machine and starts again from `Restart`.

## Effects and their order

| Effect | Meaning | Driver must |
|---|---|---|
| `Persist` | the node's whole persisted state, a `ledger.Restored` | finish the write before any later effect of the same event; if the write fails, carry out no later effect, discard the machine and continue only from `Restart` with the disk's state, as after a crash or a lost connection |
| `Send` | messages for the peer, in order | `Seal` them, which signs each `commitment_signed`, and send them |
| `Refused` | a local command not allowed now | return the error to whoever gave the command |
| `FailChannel` | a protocol violation (rule G4) | send `error` and stop the channel |

`Persist` always comes before `Send` in one transition's effects. The tests
check that on every transition they take, and their driver's signer checks
at the moment of signing that the disk already records the commitment and
digest it is asked to sign, which is rule S2.

## The signature seam

The ledger reduces the two halves of a `commitment_signed` to the digest
that was signed and one `Verified` boolean. `sig.go` defines the two
interfaces a real implementation plugs into, and nothing more:

```go
type Signer interface {
	SignCommitment(height uint64, digest ledger.Digest) ([]byte, error)
}

type Verifier interface {
	VerifyCommitment(height uint64, digest ledger.Digest, sig []byte) bool
}
```

Leaf *n* of `pq_funding_key` signs the peer's commitment *n* (rule C4), so
the height is the leaf index and the seam carries no tree, counter or leaf
index of its own. `Seal` signs as a `Send` is carried out, which is after
the `Persist` before it has been written; `Open` sets `Verified` from the
`Verifier` for a received `commitment_signed`, and the ledger then checks
the height and the digest. A `Signer` is asked twice for the same height
only with the same digest, to retransmit, and must return a signature it may
release again; a stateful scheme that randomizes its signatures needs to
keep the first one. The unit tests use an in-package fake whose signature is a
plain string, and which errors if one height is ever signed with two digests
(property P4).

`sigadapter.go` closes the seam with package `chansig`. `SignerOf` and
`VerifierOf` turn a `chansig.Node` into a `Signer` or `Verifier`, and
`DigestMessages` is the one conversion between the two packages, because the
ledger names a commitment by a `Digest` string and `chansig` signs the two
signature hashes of a commitment transaction, one for each leaf of the funding
tree (`funding_ecc` and `funding_hybrid`). It returns two tagged SHA-256 hashes
of the string, one per leaf, which stand in for those signature hashes of a
transaction this repository does not build. The signature crosses the seam in
`chansig`'s flat encoding, the two 200-byte MuSig2 partial signatures with
nonces and then the SHRINCS signature, which `VerifierOf` parses before it
verifies. `SignerOf` also takes a function that returns the peer's MuSig2
verification nonces for a height. The nonce exchange is not in the ledger's
messages, so the driver supplies them from outside the machine; the
simulation reads them from the peer's `chansig.Node`. The adapter holds no key
and keeps no state. The simulation below runs through it with real keys, and
`TestSigAdapter` checks a signature made through it.

The wire form `Wire` carries the digest next to the signature, as the
ledger's message does. A real `commitment_signed` carries only the
signature, and the receiver verifies it over the commitment it computes,
which is the same check.

## Transition table

`Transitions` in `table.go` is a `protofsm.TransitionTable`. The table
below is rendered from it by `RenderMarkdown`, and `TestReadmeTable` fails
if the two differ.

<!-- transition table: generated, run go test ./chanfsm/ -run TestReadmeTable -update -->

| From State | Event | To State | Outbox Messages | Description |
|------------|-------|----------|-----------------|-------------|
| *HoldIdle | AddHTLC | *Building | Send | U1, U2: send update_add_htlc. |
| *HoldIdle | FulfillHTLC | *Building | Send | U1, U3: send update_fulfill_htlc. |
| *HoldIdle | FailHTLC | *Building | Send | U1, U3: send update_fail_htlc. |
| *HoldIdle | FulfillHTLC | *HoldIdle | Refused | U3: the HTLC is not the peer's, not irrevocably committed, or already removed in this turn. |
| *HoldIdle | FailHTLC | *HoldIdle | Refused | U3: the HTLC is not the peer's, not irrevocably committed, or already removed in this turn. |
| *HoldIdle | AddHTLC | *HoldIdle | Refused | Bound on offers: the node cannot afford the add. |
| *HoldIdle | PeerNoop | *WaitIdle | Send | N2: hand over the idle turn with yield. |
| *HoldIdle | SignCommitment | *HoldIdle | Refused | C1: no empty turns. |
| *HoldIdle | RequestTurn | *HoldIdle | Refused | N1: the node holds the turn. |
| *HoldIdle | PeerUpdate | *Failed (terminal) | FailChannel | U4, C6, R3, N5: the peer does not hold the turn and asked for nothing. |
| *HoldIdle | PeerCommitSig | *Failed (terminal) | FailChannel | U4, C6, R3, N5: the peer does not hold the turn and asked for nothing. |
| *HoldIdle | PeerRevokeAndAck | *Failed (terminal) | FailChannel | U4, C6, R3, N5: the peer does not hold the turn and asked for nothing. |
| *HoldIdle | PeerYield | *Failed (terminal) | FailChannel | U4, C6, R3, N5: the peer does not hold the turn and asked for nothing. |
| *HoldIdle | PeerReestablish | *Failed (terminal) | FailChannel | G4: channel_reestablish outside reconnection. |
| *Building | AddHTLC | *Building | Send | U1, U2: send update_add_htlc. |
| *Building | FulfillHTLC | *Building | Send | U1, U3: send update_fulfill_htlc. |
| *Building | FailHTLC | *Building | Send | U1, U3: send update_fail_htlc. |
| *Building | FulfillHTLC | *Building | Refused | U3: the HTLC is not the peer's, not irrevocably committed, or already removed in this turn. |
| *Building | FailHTLC | *Building | Refused | U3: the HTLC is not the peer's, not irrevocably committed, or already removed in this turn. |
| *Building | AddHTLC | *Building | Refused | Bound on offers: the node cannot afford the add. |
| *Building | SignCommitment | *Signed | Persist, Send | C1, C5, S2: persist the turn, then send commitment_signed. |
| *Building | PeerNoop | *Building |  | N3: the turn has started; ignore the request. |
| *Building | RequestTurn | *Building | Refused | N1: the node holds the turn. |
| *Building | PeerUpdate | *Failed (terminal) | FailChannel | U4, C6, R3, N5: the peer does not hold the turn and asked for nothing. |
| *Building | PeerCommitSig | *Failed (terminal) | FailChannel | U4, C6, R3, N5: the peer does not hold the turn and asked for nothing. |
| *Building | PeerRevokeAndAck | *Failed (terminal) | FailChannel | U4, C6, R3, N5: the peer does not hold the turn and asked for nothing. |
| *Building | PeerYield | *Failed (terminal) | FailChannel | U4, C6, R3, N5: the peer does not hold the turn and asked for nothing. |
| *Building | PeerReestablish | *Failed (terminal) | FailChannel | G4: channel_reestablish outside reconnection. |
| *Signed | PeerRevokeAndAck | *Revoked | Persist | R3, S2: the peer revoked; persist. |
| *Signed | PeerNoop | *Signed |  | N3: ignore the request. |
| *Signed | AddHTLC | *Signed | Refused | U1, C1: the node has signed for this turn. |
| *Signed | FulfillHTLC | *Signed | Refused | U1, C1: the node has signed for this turn. |
| *Signed | FailHTLC | *Signed | Refused | U1, C1: the node has signed for this turn. |
| *Signed | SignCommitment | *Signed | Refused | U1, C1: the node has signed for this turn. |
| *Signed | RequestTurn | *Signed | Refused | N1: the node holds the turn. |
| *Signed | PeerUpdate | *Failed (terminal) | FailChannel | U4, C6, R3, N5: out of turn, or a revoke_and_ack for another height. |
| *Signed | PeerCommitSig | *Failed (terminal) | FailChannel | U4, C6, R3, N5: out of turn, or a revoke_and_ack for another height. |
| *Signed | PeerRevokeAndAck | *Failed (terminal) | FailChannel | U4, C6, R3, N5: out of turn, or a revoke_and_ack for another height. |
| *Signed | PeerYield | *Failed (terminal) | FailChannel | U4, C6, R3, N5: out of turn, or a revoke_and_ack for another height. |
| *Signed | PeerReestablish | *Failed (terminal) | FailChannel | G4: channel_reestablish outside reconnection. |
| *Revoked | PeerCommitSig | *WaitIdle | Persist, Send | R1, R2, S2: accept the answer, persist, then send the revoke_and_ack that ends the turn. |
| *Revoked | PeerNoop | *Revoked |  | N3: ignore the request. |
| *Revoked | AddHTLC | *Revoked | Refused | U1, C1: the node has signed for this turn. |
| *Revoked | FulfillHTLC | *Revoked | Refused | U1, C1: the node has signed for this turn. |
| *Revoked | FailHTLC | *Revoked | Refused | U1, C1: the node has signed for this turn. |
| *Revoked | SignCommitment | *Revoked | Refused | U1, C1: the node has signed for this turn. |
| *Revoked | RequestTurn | *Revoked | Refused | N1: the node holds the turn. |
| *Revoked | PeerUpdate | *Failed (terminal) | FailChannel | U4, C7, R3, N5: out of turn, or a commitment_signed that fails C7. |
| *Revoked | PeerCommitSig | *Failed (terminal) | FailChannel | U4, C7, R3, N5: out of turn, or a commitment_signed that fails C7. |
| *Revoked | PeerRevokeAndAck | *Failed (terminal) | FailChannel | U4, C7, R3, N5: out of turn, or a commitment_signed that fails C7. |
| *Revoked | PeerYield | *Failed (terminal) | FailChannel | U4, C7, R3, N5: out of turn, or a commitment_signed that fails C7. |
| *Revoked | PeerReestablish | *Failed (terminal) | FailChannel | G4: channel_reestablish outside reconnection. |
| *WaitIdle | RequestTurn | *WaitIdle | Send | N1: send update_noop. |
| *WaitIdle | PeerUpdate | *Following |  | U5, U6, U7: the peer's turn starts. |
| *WaitIdle | PeerNoop | *WaitIdle |  | N3: a request that crossed a turn transfer; ignore it. |
| *WaitIdle | PeerYield | *HoldIdle |  | N5: our request is answered; take the turn. |
| *WaitIdle | AddHTLC | *WaitIdle | Refused | U1, C3: the node does not hold the turn. |
| *WaitIdle | FulfillHTLC | *WaitIdle | Refused | U1, C3: the node does not hold the turn. |
| *WaitIdle | FailHTLC | *WaitIdle | Refused | U1, C3: the node does not hold the turn. |
| *WaitIdle | SignCommitment | *WaitIdle | Refused | U1, C3: the node does not hold the turn. |
| *WaitIdle | RequestTurn | *WaitIdle | Refused | N1: a request is outstanding. |
| *WaitIdle | PeerUpdate | *Failed (terminal) | FailChannel | U5, U6, C8, R3, N5: a bad update or one that breaks the bound on offers, an empty turn, an unexpected revoke_and_ack or yield. |
| *WaitIdle | PeerCommitSig | *Failed (terminal) | FailChannel | U5, U6, C8, R3, N5: a bad update or one that breaks the bound on offers, an empty turn, an unexpected revoke_and_ack or yield. |
| *WaitIdle | PeerRevokeAndAck | *Failed (terminal) | FailChannel | U5, U6, C8, R3, N5: a bad update or one that breaks the bound on offers, an empty turn, an unexpected revoke_and_ack or yield. |
| *WaitIdle | PeerYield | *Failed (terminal) | FailChannel | U5, U6, C8, R3, N5: a bad update or one that breaks the bound on offers, an empty turn, an unexpected revoke_and_ack or yield. |
| *WaitIdle | PeerReestablish | *Failed (terminal) | FailChannel | G4: channel_reestablish outside reconnection. |
| *Following | PeerUpdate | *Following |  | U5, U6: another update of the peer's turn. |
| *Following | PeerCommitSig | *Answered | Persist, Send | C2, C7, R1, S2: accept, persist, then send revoke_and_ack and commitment_signed. |
| *Following | PeerNoop | *Following |  | N3: ignore the request. |
| *Following | AddHTLC | *Following | Refused | U1, C3: the node does not hold the turn. |
| *Following | FulfillHTLC | *Following | Refused | U1, C3: the node does not hold the turn. |
| *Following | FailHTLC | *Following | Refused | U1, C3: the node does not hold the turn. |
| *Following | SignCommitment | *Following | Refused | U1, C3: the node does not hold the turn. |
| *Following | RequestTurn | *Following | Refused | N1: the peer's turn is under way. |
| *Following | PeerUpdate | *Failed (terminal) | FailChannel | U5, U6, C7, R3, N5: a bad update, one that breaks the bound on offers, or a bad signature, an unexpected revoke_and_ack or yield. |
| *Following | PeerCommitSig | *Failed (terminal) | FailChannel | U5, U6, C7, R3, N5: a bad update, one that breaks the bound on offers, or a bad signature, an unexpected revoke_and_ack or yield. |
| *Following | PeerRevokeAndAck | *Failed (terminal) | FailChannel | U5, U6, C7, R3, N5: a bad update, one that breaks the bound on offers, or a bad signature, an unexpected revoke_and_ack or yield. |
| *Following | PeerYield | *Failed (terminal) | FailChannel | U5, U6, C7, R3, N5: a bad update, one that breaks the bound on offers, or a bad signature, an unexpected revoke_and_ack or yield. |
| *Following | PeerReestablish | *Failed (terminal) | FailChannel | G4: channel_reestablish outside reconnection. |
| *Answered | PeerRevokeAndAck | *HoldIdle | Persist | R3, S2: the peer's turn ends; persist and take the turn. |
| *Answered | PeerNoop | *Answered |  | N3: ignore the request. |
| *Answered | AddHTLC | *Answered | Refused | U1, C3: the node does not hold the turn. |
| *Answered | FulfillHTLC | *Answered | Refused | U1, C3: the node does not hold the turn. |
| *Answered | FailHTLC | *Answered | Refused | U1, C3: the node does not hold the turn. |
| *Answered | SignCommitment | *Answered | Refused | U1, C3: the node does not hold the turn. |
| *Answered | RequestTurn | *Answered | Refused | N1: the peer's turn is under way. |
| *Answered | PeerUpdate | *Failed (terminal) | FailChannel | U4, C6, R3, N5: out of turn, or a revoke_and_ack for another height. |
| *Answered | PeerCommitSig | *Failed (terminal) | FailChannel | U4, C6, R3, N5: out of turn, or a revoke_and_ack for another height. |
| *Answered | PeerRevokeAndAck | *Failed (terminal) | FailChannel | U4, C6, R3, N5: out of turn, or a revoke_and_ack for another height. |
| *Answered | PeerYield | *Failed (terminal) | FailChannel | U4, C6, R3, N5: out of turn, or a revoke_and_ack for another height. |
| *Answered | PeerReestablish | *Failed (terminal) | FailChannel | G4: channel_reestablish outside reconnection. |
| *Disconnected | Connect | *Reestablishing | Send | E2: send channel_reestablish. |
| *Disconnected | AddHTLC | *Disconnected | Refused | No ledger until reestablished. |
| *Disconnected | FulfillHTLC | *Disconnected | Refused | No ledger until reestablished. |
| *Disconnected | FailHTLC | *Disconnected | Refused | No ledger until reestablished. |
| *Disconnected | SignCommitment | *Disconnected | Refused | No ledger until reestablished. |
| *Disconnected | RequestTurn | *Disconnected | Refused | No ledger until reestablished. |
| *Reestablishing | PeerReestablish | *HoldIdle |  | E6, Resume: no turn unfinished, lesser node id. |
| *Reestablishing | PeerReestablish | *WaitIdle |  | E6, Resume or Await: no turn unfinished and greater node id, or the peer's turn is unfinished. |
| *Reestablishing | PeerReestablish | *WaitIdle | Send | E5, ResendRevocation: resend the revoke_and_ack that ended our turn. |
| *Reestablishing | PeerReestablish | *Signed |  | E3, Await: the peer has our commitment_signed and resends its answer. |
| *Reestablishing | PeerReestablish | *Signed | Send | E3, ReplayTurn: replay the turn's updates and the same commitment_signed. |
| *Reestablishing | PeerReestablish | *Revoked |  | E3, Await: the peer resends its commitment_signed. |
| *Reestablishing | PeerReestablish | *Answered |  | E4, Await: the peer has our whole answer. |
| *Reestablishing | PeerReestablish | *Answered | Send | E4, ResendAnswer: resend the part of our answer the peer lacks. |
| *Reestablishing | PeerReestablish | *Failed (terminal) | FailChannel | E7: the peer's channel_reestablish cannot be reconciled. |
| *Reestablishing | AddHTLC | *Reestablishing | Refused | No ledger until reestablished. |
| *Reestablishing | FulfillHTLC | *Reestablishing | Refused | No ledger until reestablished. |
| *Reestablishing | FailHTLC | *Reestablishing | Refused | No ledger until reestablished. |
| *Reestablishing | SignCommitment | *Reestablishing | Refused | No ledger until reestablished. |
| *Reestablishing | RequestTurn | *Reestablishing | Refused | No ledger until reestablished. |
| *Reestablishing | PeerUpdate | *Failed (terminal) | FailChannel | BOLT 2: channel_reestablish must come first. |
| *Reestablishing | PeerCommitSig | *Failed (terminal) | FailChannel | BOLT 2: channel_reestablish must come first. |
| *Reestablishing | PeerRevokeAndAck | *Failed (terminal) | FailChannel | BOLT 2: channel_reestablish must come first. |
| *Reestablishing | PeerNoop | *Failed (terminal) | FailChannel | BOLT 2: channel_reestablish must come first. |
| *Reestablishing | PeerYield | *Failed (terminal) | FailChannel | BOLT 2: channel_reestablish must come first. |
| *Failed | AddHTLC | *Failed (terminal) | Refused | Refused: the channel failed. |
| *Failed | FulfillHTLC | *Failed (terminal) | Refused | Refused: the channel failed. |
| *Failed | FailHTLC | *Failed (terminal) | Refused | Refused: the channel failed. |
| *Failed | SignCommitment | *Failed (terminal) | Refused | Refused: the channel failed. |
| *Failed | RequestTurn | *Failed (terminal) | Refused | Refused: the channel failed. |
| *Failed | PeerUpdate | *Failed (terminal) |  | Dropped: the channel failed. |
| *Failed | PeerCommitSig | *Failed (terminal) |  | Dropped: the channel failed. |
| *Failed | PeerRevokeAndAck | *Failed (terminal) |  | Dropped: the channel failed. |
| *Failed | PeerNoop | *Failed (terminal) |  | Dropped: the channel failed. |
| *Failed | PeerYield | *Failed (terminal) |  | Dropped: the channel failed. |
| *Failed | PeerReestablish | *Failed (terminal) |  | Dropped: the channel failed. |
| *Failed | Connect | *Failed (terminal) |  | Dropped: the channel failed. |

<!-- end of transition table -->

## Tests

| Test | What it checks |
|---|---|
| `TestTableConformance` | Random runs of two nodes with disconnections, restarts and corrupted signatures, then every sampled state probed with every command, the messages the runs sent and malformed peer messages. Every transition is checked against the table as it happens, every table entry must be taken, and every `SyncPlan` must be produced. An honest run must never fail (P8). |
| `TestTableHasNoDuplicates`, `TestTableListsEveryPhase`, `TestUnlistedTransitionFails` | The table's shape: no two entries alike, a state for every ledger phase, and an unlisted transition rejected. |
| `TestFigure1Turn`, `TestFigure2Yield`, `TestFigure3LostAnswer` | The spec's three figures, step by step, with each step's effects. |
| `TestReconnectionTable`, `TestReconnectionE7` | Every row of the reconnection table, from pairs of persisted states taken from a real turn. |
| `TestRefusalsKeepState`, `TestViolationsFail`, `TestBadSignatureFails`, `TestFailedAbsorbs`, `TestOffline` | Refusals come back with the state unchanged, violations fail the channel, a bad signature fails it with nothing persisted or sent, and the states without a ledger behave as listed. |
| `TestSealSignsOnlyCommitments`, `TestOpenVerifies` | The signature seam. |
| `TestLockKindCarried` | An `AddHTLC`'s `Lock` reaches the message, both nodes' tables and a restart from disk. The machine has no state or transition for it. |

`TestTableConformance` logged, on 2026-12-07 after `Disconnect` was removed:
"40 runs: 9366 transitions taken, 10 runs failed on a corrupted signature;
141 sampled states, 521178 probe transitions". `make check`, which runs
`go test -race -count=1 -cover ./...`, reported 97.6% of statements for the
package in the same change. On 2026-12-12, after `AddHTLC` gained a `Lock`
that the runs and the probe draw from both kinds, it logged "40 runs: 9877
transitions taken, 6 runs failed on a corrupted signature; 145 sampled
states, 756429 probe transitions", and `make check` again reported 97.6%.

## The simulation and the replay bridge

`dst_test.go` (`TestSimulation`) is a deterministic simulation test. Two
machines, one per node, run under one seeded scheduler on one goroutine with no
clock. Each node has a disk, a real `chansig` signer and verifier behind the
adapter, with a real SHRINCS tree of depth 4 (16 leaves), and a driver that
carries out one effect at a time. A step of the scheduler is a local command,
the delivery of the next message in one direction, one effect of a node, a
failed write, a cut, a crash, a restart or a reconnection. Because effects are
carried out one per step, a crash lands before a `Persist` is written, between a
`Persist` and the `Send` after it, and between two messages of one `Send`. A
crashed node keeps only its disk. A cut and a failed write take the same path
back: the driver discards the machine and continues from `Restart` with its
disk. A failed write also carries out no later effect of its event and drops
the connection, since a machine in `Disconnected` must send
`channel_reestablish` first. After every step the simulation checks `PersistDiscipline`,
`TurnExclusive`, `Agreement`, `OneInFlight` and `BothHalves` under the names of
the ledger harness, `NoLeafReuse` and `ExactReplay` as events happen, and after
the run, with faults off, turn liveness: a node that asks for the turn gets it.
A failing run prints its seed and transcript, and `CHANFSM_DST_SEED` replays
one. `TestSimulationDeterminism` checks that a seed
gives the same transcript twice.

Two byzantine events can happen once per run, chosen by the seed: a flipped bit
in a signature in flight, and a validly signed `commitment_signed` the peer
sends out of turn. Each must fail the channel.

One run of `go test ./chanfsm -run 'TestSimulation$' -v` on 2026-12-14 (100
seeds of 200 to 800 steps), copied from its log:

```text
100 runs, 42438 steps, 697 turns; crashes: 528 idle, 110 before a write, 59 between a write and its send, 354 before a send, 438 mid-send; 95 failed writes; 91 cuts, 1455 reconnections; 260 commitment_signed resent, 378 re-signed byte-identical; failed on 9 corrupted and 26 injected messages; 11 reached the last leaf; 54 liveness checks passed; 76 of 126 table entries taken
```

The test requires each kind of crash, a failed write, resends,
byte-identical re-signing, both failures, a liveness check and a run that
reaches the last leaf to occur at least once.

Every signature is made and checked with P-521 MuSig2 and SHRINCS, and a
MuSig2 check costs tens of milliseconds (see
[../chansig/README.md](../chansig/README.md)). So `TestSimulation` spreads its
seeds over 16 parallel subtests, each with its own keys, and runs 32 seeds
instead of 100 under the race detector (`dst_race_test.go`). The simulation
runs on one goroutine, so the race detector has nothing to find in it, and it
slows the P-521 arithmetic about tenfold. The 32 seeds still meet every
requirement above: one run under `-race` logged 4 corrupted and 10 injected
messages failed and 2 runs that reached the last leaf. On an Apple M4 Max,
`go test -count=1 ./chanfsm/` took 1.6 s in one run with the secp256k1
stand-in and three modes, and 8.1 s and 3.6 s in two runs with P-521; `go
test -race -count=1 ./chanfsm/` took 31.4 s in one run before, and 43.7 s and
25.9 s in two runs after. The spread between the two runs after is larger
than the change, so these say only that the package did not get much
slower.

The failed-write step was checked against a driver that keeps its machine
after a failed write, which the driver contract allowed until the
failed-write rule was added to the `Persist` row. This check was made when
`chansig` had three signature modes, and was not rerun after it moved to
P-521 MuSig2. On a scratch copy, that variant failed every mode at the step after
its first failed write with "PersistDiscipline: B in Signed differs from its
disk", the check of a quiet node's machine against its disk in `check`. With
that check also turned off, 200 seeds in each of the ECC and PQC modes found
no leaf reuse and no signature over a commitment the disk did not record: the
kept machine stalled (`TurnLiveness`), was failed by its peer at
reconnection (`HonestNeverFails`), or was handed a `Connect` it rejects. With
`Disconnect` gone, a lost connection always restarts from the disk, so a
kept machine has no path to sign from memory. The same variant on the tree
before the change, where `Disconnect` rebuilt from memory, failed 52 of the
400 seeds in the signer's check of rule S2 (for example PQC seed 1:
"PersistDiscipline: B signs height 10 before its disk records it"), and with
that check off too, seed 107 failed in both modes with `NoLeafReuse`: one leaf
asked to sign height 3 over two digests, the case of issue 23.

`TestSimulationLastLeaf` pins what happens at the end of the tree. Leaf 15
signs; at height 16 the signer returns its error and nothing of that `Send`
goes out. The turn is already persisted, so the machine stays in `Signed`, and
after a reconnection it replays the turn and fails to sign again. The channel
neither advances nor fails. What should happen is open (issue 3 of the
repository).

`pmodel_bridge_test.go` (`TestPModelBridge`) replays the runs recorded by the P
model in `pmodel/traces/` into this machine and compares what it emits with
what the model's node printed, line by line, with three differences by design
mapped explicitly. The model and the machine were written separately from the
same spec, so each checks the other. See [../pmodel/README.md](../pmodel/README.md).

What the simulation does not reach. Random runs take 76 of the 126 table
entries, not all, so the rest are covered only by `TestTableConformance`, which
takes every entry on purpose. Receiver checks against messages an honest peer
never sends, and every `channel_reestablish` rejection (E7), are covered only
by those other tests, since the simulation's peers are honest apart from its two
byzantine events. The simulation uses depth 4, not the depth a channel would
use. It models a write that fails and says so, but not a lost write, one
that completed and is later gone (issue 6).

## What is not covered

Nothing persists the `Failed` state, so a restarted node forgets that its
channel failed. There is no forwarding (P9), no data loss recovery, no `error`
message, no timer and no limit on the commitment number. Nothing here is a
security proof.

One transition is not in the spec: a peer message other than
`channel_reestablish` while reestablishing fails the channel with
`ErrReestablishFirst`. BOLT 2 requires `channel_reestablish` first, and a
`ledger.Restored` has no way to take any other message, so the machine has
to do something; the spec does not say what.

## The protofsm dependency

The module requires `github.com/lightningnetwork/lnd` at commit
`8bbd1ddbfbb0340038b00887452872ff07388360`, the head of pull request 11229,
and imports `protofsm` from it. The package uses `State`,
`StateTransition`, `EmittedEvent`, `ApplyEvents` and `TransitionTable`, and
none of its goroutine-based `StateMachine`.
