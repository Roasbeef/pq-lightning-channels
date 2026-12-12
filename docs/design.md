# pq-lightning-channels: design draft

Date: 2026-12-07. Status: draft for the owner to rule on. The owner's
rulings of 2026-12-07 on the funding tree and on the funding key's leaf
index are applied, and the owner's direction of 2026-12-07 on signature
modes is in the section "Signature modes". What is implemented is the core
channel state machine and the commitment signature, not a transaction, a script
or a channel (see "Verification and the reference implementation"), and
nothing here is proven. The base-layer proposal it builds on is itself a
high-level design with no BIP text yet, so every script below is an assumption
about what that proposal will allow.

## Sources, and how much of each was read

| Source | What it is | Read |
|---|---|---|
| [Delving 3338](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) | The base-layer proposal: a Merkle tree of scripts with two leaf versions | All seven posts as of 2026-12-08 00:47 UTC |
| [SHRINCS](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md) | The hash-based signature scheme | Overview, performance, rationale, parameters. Not the algorithms or the state-management section |
| [BOLTs PR 1330](https://github.com/lightning/bolts/pull/1330) | Zero-fee taproot channels on v3 transactions, feature 82/83, open | Summarized from the diff by a research pass |
| [BOLTs PR 1228](https://github.com/lightning/bolts/pull/1228) | Zero-fee commitments, feature 40/41, merged 2026-05-04 | Same |
| [BOLTs PR 995](https://github.com/lightning/bolts/pull/995) | Simple taproot channels, merged 2026-05-04 | Same |
| [BOLTs PR 1340](https://github.com/lightning/bolts/pull/1340) | Upgrade channel type when splicing, open | Same |
| [BOLTs PR 1324](https://github.com/lightning/bolts/pull/1324) | TLVs for splicing taproot channels, open | Same |
| [BOLTs PR 1371](https://github.com/lightning/bolts/pull/1371) | Gossip version 2, open | Same |
| [BOLTs PR 867](https://github.com/lightning/bolts/pull/867) | `option_simplified_update`, turn-taking updates, closed 2026-05-30 with a request to revive it | Same |
| lnd PRs [11269](https://github.com/lightningnetwork/lnd/pull/11269) to [11274](https://github.com/lightningnetwork/lnd/pull/11274) | The `chanfsm` stack: ledger, state machine and actor, simulation test, Lean proofs, P models | PR descriptions and the package README, read directly |

The BOLT facts were gathered from the pull requests on 2026-12-07 and have
not been checked a second time against the diffs. Sizes marked
"arithmetic" are computed here and were not produced by code.

## What the base layer gives us

The proposal is a new output type that commits to the root of a Merkle
tree of scripts. There is no key path. Leaves come in two versions:

- **PQC leaves.** A signature is SHRINCS, or a hybrid of SHRINCS and
  P-521.
- **ECC leaves.** A signature is P-521.

There is no secp256k1 in the new output type. ECC leaves may be disabled by
a later soft fork, and a Tripwire sets that expectation in consensus. The
proposal says wallets must provide a SHRINCS path so that funds are not
stranded when that happens, and in the thread the authors confirm the
intended shape: zero or more ECC leaves and at least one PQC leaf in the
same tree.

SHRINCS has a 48-byte public key and two ways to sign under it. A stateful
signature is 548 to 4,619 bytes and needs a leaf index that never
repeats. A stateless signature is 5,777 bytes and needs no state. A
verifier accepts either.

Three properties of SHRINCS shape everything below.

1. **No aggregation.** Two parties means two signatures.
2. **No key derivation by tweak.** There is no way to add a tweak to a
   public key and get the matching private key. Lightning's per-commitment
   key derivation and its revocation keys are built on exactly that.
3. **Signatures are large and stateless signing is slow.** A stateless
   signature costs 1,707,229 SHA-256 compressions on average.

## Design in one paragraph

The channel is PR 1330's channel, moved onto the new output type. Every
output is a script tree with two halves. The ECC half is PR 1330's
scripts with P-521 keys, and it is what the channel uses day to day: a
MuSig2 signature for the funding output, small witnesses, familiar
machinery. The PQC half mirrors it with SHRINCS keys. On every state
update, each side sends the signatures for both halves, so that at every
moment each side holds a complete, valid exit that uses hash-based
signatures only. If ECC leaves are disabled, the channel does not need to
close. It stops exchanging ECC signatures and carries on.

## Starting point: PR 1330

Taken from PR 1330 unchanged:

- Commitment and HTLC transactions are version 3 and pay zero fee.
- One shared anchor, the pay-to-anchor script `OP_1 <0x4e73>`, spendable
  by anyone. Its amount is the trimmed and rounded value, capped at 240
  satoshis. It has no key, so it needs no change for this design.
- No `update_fee`. Fees come from a child of the anchor, and from added
  inputs on HTLC transactions.
- The remote's HTLC signatures use `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`.
- No one-block delay on `to_remote`, so it can also pay for the
  commitment.
- HTLC second-level transactions are spent with two plain signatures, not
  MuSig2.

Changed, because there is no key path:

- PR 1330 puts the revocation key in the internal key of `to_local` and of
  the HTLC outputs, and spends `to_remote` by key path. Here each of those
  becomes a leaf.
- PR 1330's funding output is a MuSig2 key spent by key path. Here it is a
  MuSig2 key in an ECC leaf.

## The funding output

The funding tree has exactly three leaves.

```mermaid
flowchart TD
    root["Funding output: Merkle root"]
    ecc["ECC leaf<br/>P_agg OP_CHECKSIG<br/>P_agg = MuSig2 of both P-521 funding keys"]
    pqc["PQC leaf<br/>pq_funding_A OP_CHECKSIGVERIFY<br/>pq_funding_B OP_CHECKSIG"]
    both["Combined leaf<br/>P_agg OP_CHECKSIGVERIFY<br/>pq_funding_A OP_CHECKSIGVERIFY<br/>pq_funding_B OP_CHECKSIG"]
    root --> ecc
    root --> n1[" "]
    n1 --> pqc
    n1 --> both
```

The ECC leaf is one P-521 Schnorr signature made with MuSig2. The PQC leaf
is a two-of-two with one SHRINCS signature each. The combined leaf needs
both: the MuSig2 signature and the two SHRINCS signatures. The scripts,
the leaf versions and the leaf hashes are assumptions, since the base layer
has no BIP text. In particular the combined leaf assumes that one leaf can
check a P-521 signature and SHRINCS signatures together; the proposal
describes a hybrid as a kind of signature in a PQC leaf, not as separate
checks.

The tree has no other leaf, so its root follows from the four funding keys
alone. A channel announcement reveals the three leaves and the funding keys
sign it, as BOLTs PR 1371 does with `merkle_root_hash`. That proof is
specified in pq-lightning-gossip (`docs/spec/pq-gossip.md`, "The
funding-key proof").

The ECC leaf sits one level above the other two, so the path that is used
most has the shortest proof.

MuSig2 is still worth using without a key path. It makes the common spend
one signature and one key where a script two-of-two would be two of each.
What it needs is a MuSig2 specified for P-521. The 521-bit group order is
awkward for nonce and challenge derivation, since no standard hash has an
output that wide; the Delving thread raises this. An experimental draft now
exists in the libp521 repository (`docs/wiki/specs/musig2.md`, read
2026-12-11): it expands SHAKE256 output for the wide scalars, and gives a
66-byte x-only key, a 134-byte nonce pair, a 66-byte partial signature and a
132-byte final signature. It is unreviewed and makes no claim that the BIP 327
security argument carries over. This design depends on that work and does not
attempt it. The sizes elsewhere in this draft still assume a 67-byte key.

## Keys

Each party has two sets of channel keys.

| Purpose | ECC half (P-521) | PQC half (SHRINCS) |
|---|---|---|
| Funding | `funding_pubkey`, in the MuSig2 key | `pq_funding_key`, fixed until the next splice |
| Revocation | `revocation_basepoint`, tweaked per commitment as today | `pq_revocation_key`, fixed. Revocation is by hash, see below |
| Delayed payment | `delayed_payment_basepoint`, tweaked | `pq_delayed_key`, fixed |
| HTLC | `htlc_basepoint`, tweaked | `pq_htlc_key`, fresh for each commitment |
| Payment (`to_remote`) | `payment_basepoint`, static | `pq_payment_key`, fixed |

The ECC column is PR 1330's key set on a different curve. P-521 is a
prime-order curve, so the tweak derivations carry over in principle, with
the same caveat about hashing to a 521-bit scalar.

The PQC column cannot be derived per commitment. Three consequences.

**Revocation is by hash.** The per-commitment secret and its shachain stay
exactly as they are. In a PQC leaf the revocation condition is "the
remote's fixed revocation key signs, and the witness contains the
per-commitment secret":

```text
OP_SHA256 <SHA256(per_commitment_secret)> OP_EQUALVERIFY
<remote pq_revocation_key> OP_CHECKSIG
```

Only the remote can use it, because its signature is required, and only
after the local side has revealed the secret in `revoke_and_ack`. This is
the revocation-hash construction Lightning used before revocation keys.

**The HTLC key is fresh for each commitment, and stateful.** This is the
key that signs second-level HTLC transactions for the other side, one per
HTLC, on every update. The sender of `commitment_signed` generates a new
SHRINCS key for that commitment, with a stateful tree just large enough
for the HTLCs in it, and includes the public key in the message. Each leaf
signs one HTLC transaction. The key is derived from a channel seed, the
commitment number and a hash of the transactions it signs, so a
retransmission reproduces the same signatures and a different set of
transactions can never reuse a leaf. It is never used again, so there is
no long-lived counter to protect.

**Fixed keys that sign rarely use the stateful path.** `pq_delayed_key`,
`pq_payment_key` and `pq_revocation_key` sign only when a commitment is on
chain. If the node has lost state, it signs statelessly.

## Commitment outputs

Each output is one tree with ECC leaves and PQC leaves for the same
conditions.

**`to_local`**

| Leaf | Version | Script |
|---|---|---|
| Delay | ECC | `<local_delayedpubkey> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| Revocation | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| Delay | PQC | `<local pq_delayed_key> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| Revocation | PQC | the hash construction above |

**`to_remote`**

| Leaf | Version | Script |
|---|---|---|
| Payment | ECC | `<remotepubkey> OP_CHECKSIG` |
| Payment | PQC | `<remote pq_payment_key> OP_CHECKSIG` |

**HTLC outputs.** Six leaves: timeout, success and revocation, in each
version. The ECC leaves are PR 1330's. The PQC timeout and success leaves
are the same scripts with `pq_htlc_key` for both parties, and the PQC
revocation leaf is the hash construction.

One change applies to both versions. Today's scripts check the payment
preimage against a 160-bit hash. In this channel type the scripts check
`OP_SHA256 <payment_hash>` in full. A 160-bit hash leaves about 80 bits
against a quantum preimage search, which is below the level of everything
else here, and the 12 extra bytes are inside a leaf.

**Second-level HTLC transactions** pay to a tree with the same four leaves
as `to_local`.

**The anchor** is PR 1330's, unchanged.

## What is signed on each update

`commitment_signed` carries, for the receiver's new commitment:

| Signature | Key | Count | Size each |
|---|---|---:|---:|
| MuSig2 partial signature and nonce | P-521 funding key | 1 | about 200 |
| HTLC signatures, ECC leaves | P-521 HTLC key | N | about 132 |
| Commitment signature, PQC leaf | `pq_funding_key` | 1 | about 855 stateful, 5,777 stateless |
| `pq_htlc_key` for this commitment | | 1 | 48 |
| HTLC signatures, PQC leaves | this commitment's `pq_htlc_key` | N | about 645 |

N is the number of untrimmed HTLCs. All sizes are arithmetic. The P-521
sizes assume a 66-byte scalar and a 67-byte compressed point; the proposal
has not fixed an encoding. The stateful SHRINCS sizes assume a balanced
tree, about 533 + 16d bytes at depth d, with d = 20 for the funding key
and d = 7 for a per-commitment HTLC key.

The receiver verifies every signature in both halves before it revokes its
previous commitment. A state for which the PQC half is missing or invalid
is not a state.

The ECC and PQC signatures are over the same transactions. A witness is
not part of a transaction id, so the commitment has one id whichever leaf
spends the funding output, and the second-level transactions signed for it
are valid either way.

### The funding key's budget

`pq_funding_key` is fixed in the funding output and signs once per update.
There are two ways to run it.

*Stateful.* Leaf *n* of a node's `pq_funding_key` signs the peer's
commitment number *n*: the commitment number is the leaf index. There is
no separate counter to persist. A node already writes the commitment it
signs before it releases the signature (spec rule S2), and turn taking
with exact replay gives one transaction per commitment number, so a
retransmission signs the same message with the same leaf. A node whose
channel state rolls back loses funds today, and `channel_reestablish`
already stops a node that is behind its peer from signing (spec rule E7).

A tree does not have 2^48 leaves, the range of BOLT 2's commitment
numbers. All of a tree's leaves are generated when the key is made. A
balanced tree of depth 20 has about a million, at about 855 bytes a
signature, and costs 547,649,022 compressions to generate (from the
SHRINCS spec's table). Depth 16 has 65,536 and costs 34,502,142. Once the
commitment number passes the last leaf, the channel splices to fresh
funding keys or signs statelessly.

*Stateless.* 5,777 bytes and about 1.7 million compressions per update,
with a budget of 2^40 that no channel will reach. The SHRINCS spec itself
suggests this for Lightning, on the grounds that the size only matters in
a force close. That is true on chain. It is not true on the wire or in
CPU: every update pays for it.

Recommendation: stateful by default, stateless after the last leaf and
after any restore from a backup. Stateful signing through `pqsig` has been
measured, once on one machine: 7.1 ms at depth 8, 28 ms at depth 10 and 127 ms
at depth 12, and in a separate single run at depth 20 key generation took 48.0
s, one signature 55.2 s (854 bytes) and verification 95 microseconds. The
implementation recomputed the tree on every signature. With the SHRINCS node
cache, which `pqsig` now turns on, a signature takes tens of microseconds except
the first in each 1,024-leaf bottom subtree, and at depth 20 the worst
signature seen in the library's own run was 52 ms; key generation there took
8.36 s. The figures and their provenance are on the wiki's
[cost of signing](wiki/concepts/cost-of-signing.md) page. Stateless signing was
measured at 94 ms.

### Message size bounds the HTLC count

A Lightning message is at most 65,535 bytes. With stateful HTLC
signatures at about 645 bytes plus about 132 for the ECC signature, one
`commitment_signed` holds roughly 80 HTLCs (arithmetic). PR 1330 already
lowers `max_accepted_htlcs` to 114 for the 10 kvB limit on version 3
transactions. So this channel type either lowers the limit further, to
about 80, or splits `commitment_signed` across messages the way splicing
already batches it. With stateless HTLC signatures the bound would be 11,
which is why the per-commitment stateful key is in the design.

## Signature modes

The owner's direction of 2026-12-07 is that a channel can rely on the ECC
signature at every level and also carry SHRINCS signatures, so that it can fall
back to them. That is the hybrid mode. ECC-only and PQC-only are the other two
modes. They match the three funding leaves: the ECC half spends the ECC leaf and
the PQC half spends the PQC leaf, and a hybrid signature carries both halves.
When a hybrid channel spends through the combined leaf is open (see the
funding output). A channel type names its mode.

The mode is not part of the signed message, so each half of a hybrid signature
stands alone and a change of mode never makes a leaf sign two messages. Downgrade
protection is the verifier's configured mode: a hybrid verifier requires both
halves. The `chansig` package implements the three behind one signer and one
verifier, and its README has the encoding, the sizes and the costs;
[the wiki page](wiki/concepts/signature-modes.md) summarizes them.

Two parts are stand-ins and are marked as such. The ECC half is secp256k1
Schnorr where this design has P-521, and a single-signer signature where this
design has a MuSig2 partial signature. How a channel negotiates its mode, and
whether it may change it, is not written down (see
[open questions](wiki/open-questions.md)).

## The update protocol: turn taking

Today's BOLT 2 lets both sides propose updates and sign commitments at
the same time. Each side can then hold a commitment the other has not
seen the inputs to, and most of the difficulty in implementing a channel
is in that. This channel type does not inherit it. It uses the turn-taking
protocol from PR 867, `option_simplified_update`, which was closed in a
cleanup of stale pull requests with the note that someone should bring it
back.

The rules, from PR 867's text:

- The nodes track whose turn it is. The first turn goes to the node with
  the lesser node id.
- A turn is: updates and `commitment_signed` from the node whose turn it
  is, then `revoke_and_ack` and `commitment_signed` from the other, then
  `revoke_and_ack` from the first. Both commitments are updated, and the
  updates are locked in on both sides, before anything else happens.
- Sending `revoke_and_ack` gives up the turn, and receiving it takes the
  turn. So turns alternate with no extra message in a busy channel.
- A node that wants to send out of turn asks, and the other replies with
  `yield` if it has not started its own turn. If it has, the request is
  ignored and the asker's changes are dropped, to be sent again later.
- On reconnection, a node whose turn was unfinished must retransmit the
  same updates. If neither turn is unfinished, the turn goes to the lesser
  node id.

```mermaid
sequenceDiagram
    participant A as A (has the turn)
    participant B
    A->>B: update_add_htlc (one or more)
    A->>B: commitment_signed (ECC and PQC halves)
    B->>A: revoke_and_ack
    B->>A: commitment_signed (ECC and PQC halves)
    A->>B: revoke_and_ack
    Note over A,B: the turn passes to B
```

PR 867 lists the benefits as: only one commitment is in flight at a time,
reconnection replays the turn exactly, and commitments at the same height
always match. For this channel type each of those is worth more than it
is today.

**Exact replay is what makes stateful signing safe.** A stateful SHRINCS
leaf must never sign two different messages. Under today's protocol a
reconnection can lead a node to sign a different commitment at the same
height. Under turn taking, a retransmission is the same updates, so the
same transactions, so the same signatures from the same leaves. The rule
"an unfinished turn retransmits the same updates" is the rule the
signature scheme needs.

**One commitment in flight means one leaf in flight.** Leaf *n* of
`pq_funding_key` signs commitment number *n*, and each turn signs each
node's next commitment once, at a point both sides agree on. There is no
window in which two unrevoked commitments each hold a signature whose leaf
the signer has to track.

**The same holds for MuSig2 nonces.** The nonce bookkeeping in the simple
taproot channels spec, with a list of nonces per active commitment in
`revoke_and_ack` and `channel_reestablish`, exists because several
commitments can be pending. With one in flight it reduces to one nonce
each way per turn.

**Batching is natural.** Every signature in this design is expensive in
bytes or in hashing, and a turn carries any number of updates under one
pair of commitment signatures.

Two changes to PR 867 for this channel type:

1. **No `commitment_signed` out of turn.** PR 867 lets a node send updates
   and a signature optimistically while it waits for `yield`. If the other
   side has started its own turn, that signature is ignored. Here an
   ignored signature would be a spent stateful leaf over a transaction
   that never existed. An out-of-turn node sends only `update_noop`, and
   sends updates and signs only after it receives `yield`. (Settled in
   [the spec](spec/turn-protocol.md), section 9, point 2; this sentence
   first allowed updates before `yield`.)
2. **No fee rule.** PR 867 requires `update_fee` to be alone in its
   commitment. Zero-fee commitments have no `update_fee`, so the rule and
   the cases it creates are gone.

Writing the spec found that a third change is needed (spec section
9, point 6). PR 867 decides whose turn is unfinished on reconnection from
BOLT 2's two `channel_reestablish` counters, but when the holder's
`commitment_signed` was never received, the other node's counters are the
same as at rest, and so are the holder's. `channel_reestablish` therefore
carries one more field, `turn_unfinished`. With the field removed, TLC finds both
nodes holding the turn.

The cost is latency. A node that wants to send while the other holds the
turn waits for the turn to end or for a `yield`. PR 867 gives no numbers
for this and its review never measured it. It should be measured here
before the spec is fixed, since stateless signing, if a node is on that
path, already adds time to every turn.

## Verification and the reference implementation

The plan follows the `chanfsm` stack in lnd (PRs 11269 to 11274), which
does this for today's protocol: a pure model of the protocol state, a
state machine over it, and several independent checks that each tie back
to the code. This repository builds the core channel state machine only,
as a reference. It does not build a link, a switch, or a wallet.

| Layer | What it is | Modelled on |
|---|---|---|
| Ledger | A value model of the protocol state: the update log, the two commitments, and whose turn it is. The commitment number doubles as the stateful leaf index. No amounts, scripts or signatures. Every method returns a new ledger | lnd 11270 |
| State machine | `protofsm` states over the ledger. A transition returns the next state and a list of effects as values, and never signs or sends. A transition table lists every transition, and the tests fail on one that is not listed | lnd 11271 |
| Simulation test | Both ends as real state machines in a deterministic scheduler, driven by a random workload with disconnections and crashes at every write, with a check that the same seed gives the same transcript | lnd 11272 |
| P models | Two node machines and a world that drives them, with monitors, and counterexample profiles that each remove one rule and must be caught. A bridge replays recorded runs into the Go state machine | lnd 11274 |
| PlusCal model | The turn protocol alone, small enough to check exhaustively with TLC for a bounded number of updates | new here |
| Spec | Requirements derived from the models, each citing the model lines, the code and the evidence | lnd 11274's `SPEC.md` |

Turn taking should make the state machine much smaller than lnd's. That
one has `Synced` and `AwaitingRevocation` as resting states because either
side can sign at any time. Here the resting states are "my turn, idle" and
"their turn, idle", and a turn in progress is a short fixed sequence.

The state list is now settled, in
[docs/spec/turn-protocol.md](spec/turn-protocol.md): seven phases per node,
HoldIdle, Building, Signed and Revoked for the turn holder and WaitIdle,
Following and Answered for the other node, plus reestablishing and failed.
The PlusCal model in `tla/` and the Go package `ledger/` implement the same
rules, and the spec maps each rule to both. Stage one of the table above is
done: the ledger and the PlusCal model. Stage two has the state machine
(`chanfsm/`, with its transition table and signature seam), the SHRINCS and
commitment signature packages (`pqsig/`, `chansig/`) and the P models
(`pmodel/`, a monitor per property and a counterexample profile per TLA+
mutant). The simulation test and the bridge that replays P traces into the Go
state machine are in the tree (`chanfsm/dst_test.go`,
`chanfsm/pmodel_bridge_test.go`).

Properties to state and check, in the models first. The spec's section
10 refines these into the checkable statements P1 to P9 that TLC and the
ledger's property tests check; forwarding (7 here, P9 there) is not checked
yet.

1. **One commitment in flight.** At most one unrevoked commitment exists
   per side, at every step, including across restarts.
2. **Agreement.** When no turn is in progress, both sides hold the same
   update set at the same height.
3. **Both halves or neither.** A node never revokes a commitment before it
   holds valid signatures for the next one in both the ECC and the PQC
   half.
4. **No leaf signs twice.** For `pq_funding_key`, whose leaf index is the
   commitment number, no commitment number is signed with two different
   messages, across any sequence of retransmissions, yields,
   disconnections and crashes. This is the property the design leans on
   most and it is new to this channel type.
5. **Exact replay.** After a reconnection, an unfinished turn's
   retransmission is byte-identical.
6. **Turn liveness.** If both nodes are honest and connected, a node that
   wants the turn gets it.
7. **Forwarding.** Every locked-in update is handed on exactly once. lnd
   PR 11273 proves this in Lean for today's protocol; the same proof over
   a simpler ledger is optional here and comes after the models.

P and PlusCal overlap, and each is used for what it is good at. PlusCal
with TLC explores every interleaving of a small instance, which suits the
turn and yield rules, where the bugs are races. P runs much longer random
executions with crashes and a hostile peer, and its recorded runs can be
replayed into the Go code, which ties the model to the implementation.

## Force close

While ECC leaves are enabled, a force close uses the ECC leaves and looks
like PR 1330's, with witnesses a few hundred bytes larger for the P-521
signatures and the Merkle proofs.

Through the PQC leaves, with stateful signatures (arithmetic):

| Spend | Witness |
|---|---:|
| Funding output | two signatures of about 855, a 100-byte script, a proof: about 1.9 KB |
| `to_local` after the delay | one signature of 548 or a little more, script, proof: about 0.7 KB |
| HTLC second level | about 645 from the remote, about 565 local, script, proof: about 1.4 KB |

With stateless signatures the funding spend is about 11.7 KB of witness.

### Witness sizes for each spend

The tables below extend the three rows above to every spend, through each
kind of leaf. All of it is arithmetic on assumed scripts and encodings; no
transaction has been built. Sizes are in bytes. The witness total is the
signatures, any other stack items, the script and the Merkle proof, with
their length prefixes. The last column is the witness total divided by four,
rounded up, so it leaves out the 41 bytes of the input that are not witness.

The assumptions are these. A P-521 signature is 132 bytes and a key is 67. A
SHRINCS key is 48 bytes and a stateful signature is 533 + 16d: 853 for the
funding key at depth 20 and 645 for a per-commitment HTLC key at depth 7.
The local signature on a second-level transaction is taken as 565, and a
fixed key that signs rarely as 548, its smallest signature. The proof is one
byte of leaf version and 32 bytes for each level, with no internal key. The
funding tree's ECC leaf is at depth 1 and its other leaves at depth 2; the
four-leaf trees are taken at depth 2 and the six-leaf HTLC trees at depth 3,
though the shape of the HTLC tree is not fixed. The HTLC scripts are PR
1330's version 3 scripts, read from its diff on 2026-12-11, with the full
SHA-256 check in place of the 160-bit one.

Funding output:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| ECC leaf (MuSig2) | 132 | 69 | 33 | 238 | 60 |
| PQC leaf, stateful | 1,706 | 100 | 65 | 1,880 | 470 |
| Combined leaf, stateful | 1,838 | 169 | 65 | 2,082 | 521 |
| PQC leaf, stateless | 11,554 | 100 | 65 | 11,728 | 2,932 |

HTLC spends. The success rows also carry the 32-byte preimage, which is in
the total and not in the signature column:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| Offered, timeout through the HTLC-timeout transaction, ECC | 264 | 138 | 97 | 504 | 126 |
| Offered, timeout through the HTLC-timeout transaction, PQC | 1,210 | 100 | 97 | 1,416 | 354 |
| Offered, success by the remote, ECC | 132 | 108 | 97 | 374 | 94 |
| Offered, success by the remote, PQC | 645 | 89 | 97 | 870 | 218 |
| Received, success through the HTLC-success transaction, ECC | 264 | 177 | 97 | 576 | 144 |
| Received, success through the HTLC-success transaction, PQC | 1,210 | 139 | 97 | 1,488 | 372 |
| Received, timeout by the remote, ECC | 132 | 74 | 97 | 307 | 77 |
| Received, timeout by the remote, PQC | 645 | 55 | 97 | 803 | 201 |
| Second-level output after the delay, ECC | 132 | 73 | 65 | 274 | 69 |
| Second-level output after the delay, PQC | 548 | 54 | 65 | 673 | 169 |

Revocation spends. The PQC rows also carry the 32-byte per-commitment
secret:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| `to_local`, ECC | 132 | 69 | 65 | 270 | 68 |
| `to_local`, PQC | 548 | 85 | 65 | 737 | 185 |
| HTLC output, ECC | 132 | 69 | 97 | 302 | 76 |
| HTLC output, PQC | 548 | 85 | 97 | 769 | 193 |
| Second-level output, ECC | 132 | 69 | 65 | 270 | 68 |
| Second-level output, PQC | 548 | 85 | 65 | 737 | 185 |

A fixed key that has lost its state signs statelessly, and its 548 becomes
5,777.

**Fee bumping needs attention.** The commitment pays no fee; a child that
spends the anchor pays it. That child also spends one of the node's own
outputs. Version 3 rules limit the child to 1,000 virtual bytes (BIP 431,
recalled, not re-read). A wallet input signed with a stateless SHRINCS
signature is 5,777 witness bytes, which is about 1,444 virtual bytes on its
own. So in a world where only PQC leaves work, a node cannot bump its
commitment with a statelessly signed input. It needs wallet outputs it
can spend with stateful signatures, kept ready for this purpose, unless
the consensus change discounts these witnesses or the relay limit changes.
This is the most serious constraint found in this draft and it should go to
the authors of the base-layer proposal.

The size limit on the commitment itself also needs recomputing for this
channel type: the funding witness is larger, and every output script is 34
bytes if the new witness program is 32 bytes.

## When ECC leaves are disabled

Because both halves are signed on every update, disabling ECC leaves does
not strand a channel and does not force it to close. Both sides stop
sending ECC signatures and nonces. Updates, force closes and cooperative
closes go through PQC leaves. A cooperative close is then two fresh
SHRINCS signatures, which can be stateful and small.

Until then, the channel's funds are exactly as safe as P-521. Anyone who
can forge a P-521 signature can spend the funding output through its ECC
leaf. That is inherent in having an ECC leaf, and it is the base-layer
proposal's own trade.

## Moving existing channels

PR 1340 lets a splice change the channel type: the initiator names the new
type in `splice_init` and the responder echoes it in `splice_ack`. That is
the migration path. A splice already replaces the funding output, so it
can replace the funding keys with the two key sets above, and the same
mechanism later renews a stateful funding key that is running out of
leaves. PR 1324's nonce fields for splicing taproot channels are needed
for the ECC half as they are.

The channel type needs a feature bit. Which, and whether it depends on
82/83, is for the BOLT issue.

## Watchtowers

A tower needs a signed justice transaction per revoked state. In the PQC
half that is a SHRINCS signature by `pq_revocation_key` per state, made in
advance. That key then signs once per update, like the funding key, and
has the same choice between a large stateful tree and stateless
signatures. A node that does not use a tower signs with it only on a
breach.

## Variants the owner may want

**A PQC-only channel type.** No ECC leaves anywhere, hybrid signatures in
the PQC leaves. It removes the dependence on P-521 for safety today, and
removes MuSig2 and half the signatures per update. It costs two SHRINCS
signatures on chain for every close, including cooperative ones. It could
be a second channel type sharing all of the PQC machinery.

**Hash revocation in the ECC half too.** One revocation mechanism in place
of two, at 32 more witness bytes on a penalty spend. It moves the ECC half
away from PR 1330, which costs review. Not recommended for the first
draft.

**MuSig2 for the second-level HTLC transactions, in the ECC half.** A
sketch, not adopted. PR 1330 spends a second-level transaction with two plain
signatures. With one commitment in flight the two could become one MuSig2
signature, as the funding spend is. By the arithmetic of the size tables, the
ECC witness of an HTLC-timeout spend would fall from 504 bytes to about 300,
roughly 50 virtual bytes for each HTLC in a force close. The PQC half is
unchanged, since SHRINCS does not aggregate.

The nonces would follow the simple taproot channels pattern. Each HTLC
transaction needs a signing nonce from the node that signs it for its peer
and a verification nonce from the node that will broadcast it. The signing
nonce travels with the partial signature in `commitment_signed`. The
verification nonce has to reach the signer first, so it is sent ahead,
before the transaction is known: for an HTLC already in the commitment, in the
message that ends the previous turn; for a new HTLC, in `update_add_htlc`
from the node that adds it, and from a few spare nonces the other node keeps
on deposit. A node completes its own half only when it broadcasts, so its
verification nonce can be derived from a seed, the commitment number and the
HTLC id, by the argument that makes the commitment number a safe leaf index. A
signing nonce must not be derived that way: its partial signature depends on
the peer's nonce, so a retransmission resends the stored bytes.

The costs are these. Every live HTLC needs four fresh nonces on every turn,
because both commitments change: about 668 bytes for each HTLC and turn (four
134-byte nonces and two 66-byte partial signatures) against 264 for two plain
signatures each way. The saving is on chain and only in a force close through
ECC leaves, which are the leaves expected to be disabled. And an aggregate
signature has one sighash flag, so the whole signature would be
`SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`; once it is in a mempool anyone can
rebuild the transaction around that input and output, where today only the
broadcaster can. None of this has been modelled.

**No second-level HTLC transactions in the PQC half.** This would remove
the N signatures per update. It was considered and rejected: without the
second level, the HTLC timeout and the revocation delay cannot be
separated, and every hop's CLTV delta would have to exceed its
`to_self_delay`.

## Open questions

- What the new script actually offers: the opcodes, the sighash flags for
  SHRINCS signatures, the witness program size, whether a signature can be
  checked against data on the stack. A way to verify one signature over a
  Merkle root of several transactions would remove the per-HTLC
  signatures.
- MuSig2 on P-521, and tweak derivation on P-521.
- The fee-bumping constraint above.
- `max_accepted_htlcs` for this type, or batching.
- Whether a per-commitment HTLC key may reuse one stateless component
  across commitments to avoid regenerating it each time. The SHRINCS
  spec's cheapest key generation is 309,054 compressions, most of it the
  stateless component. This needs the part of the spec that was not read,
  and probably its authors.
- When a channel spends the funding output through the combined leaf
  rather than the ECC or the PQC leaf. The three-leaf tree is settled; its
  use is not written down here.
- How the leaf index relates to the commitment number after a splice to
  fresh funding keys. Commitment numbers continue across a splice (BOLT 2
  splicing, recalled, not re-read), and a fresh tree starts at leaf 0, so
  the mapping needs an offset fixed at the splice or some other rule.
- Signing times beyond depth 12 other than one run at depth 20 and the
  `shrincs` module's own runs with the node cache, and the latency of a turn
  with real signatures, which is unmeasured.
- The latency cost of turn taking, measured. For now an idle node keeps
  the turn until asked (spec section 9, point 5); whether it should hand
  the turn back early is open until the cost is measured.
- Which `protofsm` API to build on. lnd PR 11229, which adds the typed
  outbox and the transition table that the `chanfsm` stack uses, is still
  open.

## Proposed repository layout

```text
pq-lightning-channels/
  docs/
    design.md     This file.
    spec/         The draft channel type, in BOLT form.
    SPEC.md       Requirements derived from the models.
  ledger/      The value model of the protocol state.
  chanfsm/     The protofsm state machine and its transition table.
  pqsig/       The SHRINCS half of commitment_signed.
  chansig/     The commitment signature in three modes.
  script/      Script and tree construction for each output.
  commitment/  Commitment and HTLC transaction construction and signing.
  pmodel/      The P models and their recorded runs. The bridge is in `chanfsm`.
  tla/         The PlusCal model of the turn protocol.
  testdata/    Vectors.
```

The same rule as pq-sphinx: the transaction code is written against the
signature interface and never names a scheme, so that a different
hash-based scheme, or different parameters, is a new implementation of the
interface and not a rewrite. The ledger and the state machine know nothing
about signatures beyond the commitment number and the digest, so they can
be built and checked before the base-layer script is final.
