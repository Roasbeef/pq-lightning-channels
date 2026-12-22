# pq-lightning-channels: design draft

Date: 2026-12-07, revised 2026-12-11 and, for the hybrid funding leaf,
2026-12-21. Status: draft for the owner to rule on.
The owner's ruling of 2026-12-07 on the funding key's leaf index is applied.
The owner's rulings of 2026-12-11 are applied throughout: no leaf is spent by
SHRINCS signatures alone, the funding tree has two leaves, both sets of
signatures are exchanged on every update, only ECC leaves are expected to be
disabled, a reserve of funding-key leaves signs what has no commitment number,
and a node that lost its counter signs statelessly at its own cost. They
replace the three-leaf funding tree and the three signature modes of
2026-12-07. What is implemented is the core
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

This design assumes that only the ECC leaf version is disabled, and that a
P-521 signature checked inside a PQC leaf, as half of a hybrid, stays valid
afterwards (an owner's ruling, 2026-12-11, stated as an assumption about the
base layer). Every PQC leaf in this design is such a hybrid.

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
output is a script tree with two kinds of leaf. An ECC leaf is PR 1330's
script with P-521 keys, and it is what the channel uses day to day: a
MuSig2 signature for the funding output, small witnesses, familiar
machinery. A hybrid leaf is the same condition with each key check followed
by a SHRINCS key check, so that each signer gives a P-521 signature and a
SHRINCS signature. No leaf is spent by SHRINCS signatures alone (an owner's
ruling, 2026-12-11). On every state update, each side sends the signatures
for both kinds of leaf, so that at every moment each side holds a complete,
valid exit through hybrid leaves. The nodes expect to publish only the
ECC-leaf signatures, and publish the hybrid ones if they must. If ECC leaves
are disabled, the channel does not need to close. It stops exchanging
ECC-leaf signatures and carries on with the hybrid ones.

The reason for the ruling, as argued and not proven: a hybrid leaf is secure
if either scheme is. A pure SHRINCS leaf beside it only lowers the bar to
SHRINCS alone, and a hybrid leaf beside a pure SHRINCS leaf is never the
rational spend, since it costs more and gives the spender nothing.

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
  MuSig2 key in an ECC leaf, and the SHA-256 of the same key in the hybrid
  leaf, whose witness carries the key.

## The funding output

The funding tree has exactly two leaves, both at depth 1 (an owner's ruling,
2026-12-11). It replaces the tree of the ruling of 2026-12-07, which had a
third leaf that two SHRINCS signatures spent alone.

```mermaid
flowchart TD
    root["Funding output: Merkle root"]
    ecc["funding_ecc, ECC leaf<br/>P_agg OP_CHECKSIG<br/>P_agg = MuSig2 of both P-521 funding keys"]
    hyb["funding_hybrid, hybrid leaf<br/>OP_DUP OP_SHA256 SHA256(P_agg)<br/>OP_EQUALVERIFY OP_CHECKSIGVERIFY<br/>pq_funding_1 OP_CHECKSIGVERIFY<br/>pq_funding_2 OP_CHECKSIG"]
    root --> ecc
    root --> hyb
```

The ECC leaf is one P-521 Schnorr signature made with MuSig2. The hybrid leaf
needs a MuSig2 signature under the same aggregate key and one SHRINCS
signature from each node. It holds the SHA-256 of the key and takes the key
from the witness (an owner's ruling, 2026-12-21), because a channel
announcement reveals this leaf and must not publish `P_agg` while the channel
is open. The scripts, the leaf versions and the leaf hashes
are assumptions, since the base layer has no BIP text. In particular the
hybrid leaf assumes that one PQC leaf can check a P-521 key and SHRINCS keys
with separate checks; the proposal describes a hybrid as a kind of signature
in a PQC leaf, not as separate checks. If the base layer gives its own hybrid
key type, the leaf takes that form.

The tree has no other leaf, so its root follows from the four funding keys
alone. A channel announcement reveals the hybrid leaf and the hash of the ECC
leaf, which is enough to rebuild the root, and the funding keys sign it, as
BOLTs PR 1371 does with `merkle_root_hash`. That proof is specified
in pq-lightning-gossip (`docs/spec/pq-gossip.md`, "The funding-key proof"),
where it is still stated against the earlier tree and needs revising.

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
attempt it. Since the hybrid leaf checks a MuSig2 signature too, the dependence
lasts for the life of the channel, not only until ECC leaves are disabled.

A signature is assumed to commit to the leaf it is in, as BIP 342 extends BIP
341's signature message with the leaf hash (recalled, not re-read). The
MuSig2 signature for the ECC leaf and the one for the hybrid leaf are then
over different messages, so each commitment needs two MuSig2 sessions, each
with its own pair of nonces.

## Keys

Each party has two sets of channel keys.

| Purpose | P-521 | SHRINCS |
|---|---|---|
| Funding | `funding_pubkey`, in the MuSig2 key | `pq_funding_key`, fixed until the next splice |
| Revocation | `revocation_basepoint`, tweaked per commitment as today | `pq_revocation_key`, fixed, with a hash check, see below |
| Delayed payment | `delayed_payment_basepoint`, tweaked | `pq_delayed_key`, fixed |
| HTLC | `htlc_basepoint`, tweaked | `pq_htlc_key`, fresh for each commitment |
| Payment (`to_remote`, and direct HTLC spends) | `payment_basepoint`, static | `pq_payment_key`, fixed |

The P-521 column is PR 1330's key set on a different curve. P-521 is a
prime-order curve, so the tweak derivations carry over in principle, with
the same caveat about hashing to a 521-bit scalar. The P-521 keys appear in
ECC leaves and in hybrid leaves, and a hybrid leaf uses the same tweaked
per-commitment key as the ECC leaf for the same condition. The SHRINCS keys
appear only in hybrid leaves.

The SHRINCS column cannot be derived per commitment. Three consequences.

**The revocation hash.** The per-commitment secret and its shachain stay
exactly as they are. In a hybrid leaf the revocation condition is "the
revocation key signs, the witness contains the per-commitment secret, and
the remote's fixed SHRINCS revocation key signs":

```text
<revocation_pubkey> OP_CHECKSIGVERIFY
OP_SHA256 <SHA256(per_commitment_secret)> OP_EQUALVERIFY
<remote pq_revocation_key> OP_CHECKSIG
```

Only the remote can use it, and only after the local side has revealed the
secret in `revoke_and_ack`. The hash check is the revocation-hash
construction Lightning used before revocation keys. The node that signs a
commitment needs the hash before it signs, so the hash travels where BOLT 2
sends the per-commitment point (provisional, kept by the owner on
2026-12-11).

**The HTLC keys are fresh for each commitment, and stateful.** A two-key
HTLC leaf holds one SHRINCS key from each node.

The signer's key signs second-level HTLC transactions for the other side,
one per HTLC, on every update. The sender of `commitment_signed` generates a
new SHRINCS key for that commitment, with a stateful tree that has exactly
one leaf for each second-level transaction, and includes the public key in
the message. It derives the key from a channel seed, the commitment number
and a hash of the commitment's contents other than the SHRINCS HTLC keys:
the balances, and for each untrimmed HTLC its id, direction, amount, payment
hash and expiry. So a retransmission reproduces the same signatures and a
different commitment at the same number gets a different key and can never
reuse a leaf. The hash leaves the keys out because the transactions the key
signs spend outputs whose scripts contain it; an earlier edition of this
draft hashed "the transactions it signs", which is circular. The key is
never used again, so there is no long-lived counter to protect.

The owner's key is also per commitment. The owner derives it and sends it
ahead, with the revocation hash, and it signs at most once for each HTLC,
when the owner broadcasts that commitment.

Both are provisional rules made on the owner's direction of 2026-12-11 to
close the gaps the spec draft found.

**Fixed keys that sign rarely use the stateful path.** `pq_delayed_key`,
`pq_payment_key` and `pq_revocation_key` sign only when a commitment is on
chain, each from its own counter. The remote node's direct spends of an HTLC
output, the success path of an offered HTLC and the timeout path of a
received one, are signed in the hybrid leaf by its fixed `pq_payment_key` and
not by a per-commitment key (provisional, the owner's direction of
2026-12-11). If a node has lost a counter, it signs statelessly with that key
and bears the cost of the larger signature (an owner's ruling, 2026-12-11).

## Commitment outputs

Each output is one tree with ECC leaves and hybrid leaves for the same
conditions. There is no leaf with SHRINCS keys alone on any output (an
owner's ruling, 2026-12-11). The hybrid scripts below are the forms given
with the ruling. They are provisional and rest on the assumption stated for
the funding output: separate checks of a P-521 key and a SHRINCS key in one
PQC leaf.

**`to_local`**

| Leaf | Kind | Script |
|---|---|---|
| Delay | ECC | `<local_delayedpubkey> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| Revocation | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| Delay | hybrid | `<local_delayedpubkey> OP_CHECKSIGVERIFY <local pq_delayed_key> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| Revocation | hybrid | the revocation script above |

**`to_remote`**

| Leaf | Kind | Script |
|---|---|---|
| Payment | ECC | `<remotepubkey> OP_CHECKSIG` |
| Payment | hybrid | `<remotepubkey> OP_CHECKSIGVERIFY <remote pq_payment_key> OP_CHECKSIG` |

**HTLC outputs.** Six leaves: timeout, success and revocation, of each kind.
The ECC leaves are PR 1330's. A hybrid timeout or success leaf is PR 1330's
version 3 script with each key check followed by the matching SHRINCS key
check: the per-commitment `pq_htlc_key` of the same node in a two-key leaf,
and the remote's `pq_payment_key` in a leaf the remote spends directly. The
hybrid revocation leaf is the revocation script above. The spec lists every
script ([spec, document 3](spec/03-transactions-and-scripts.md), section 4).

One change applies to every HTLC leaf. Today's scripts check the payment
preimage against a 160-bit hash. In this channel type the scripts check
`OP_SHA256 <payment_hash>` in full. A 160-bit hash leaves about 80 bits
against a quantum preimage search, which is below the level of everything
else here, and the 12 extra bytes are inside a leaf.

**Second-level HTLC transactions** pay to a tree with the same four leaves
as `to_local`. Through a hybrid leaf they are spent with plain P-521
signatures and SHRINCS signatures, not MuSig2.

**The anchor** is PR 1330's, unchanged.

**Tree shapes.** The funding tree and `to_remote` have two leaves at depth
1. `to_local` and the second-level output have four at depth 2. An HTLC tree
is the branch of its ECC half and its hybrid half, with the timeout and
success leaves at depth 3 and the revocation leaf of each half at depth 2
(provisional, fixed in the spec).

Every tree with a revocation leaf differs from one commitment to the next,
through the revocation hash and the tweaked P-521 keys. `to_remote` is the
same in every commitment on purpose, so that a node that lost its state can
find its output.

## What is signed on each update

Both sets of signatures are exchanged on every update (an owner's ruling,
2026-12-11). Since a signature commits to its leaf, the P-521 signature for
an ECC leaf and the one for the hybrid leaf are separate signatures.
`commitment_signed` carries, for the receiver's new commitment:

| Signature | Key | For leaf | Count | Size each |
|---|---|---|---:|---:|
| MuSig2 partial signature and nonce | P-521 funding key | funding, ECC | 1 | 200 |
| MuSig2 partial signature and nonce | P-521 funding key | funding, hybrid | 1 | 200 |
| Commitment signature | `pq_funding_key` | funding, hybrid | 1 | 854 stateful at depth 20, 5,777 stateless |
| `pq_htlc_key` for this commitment | | | 1 | 48 |
| HTLC signatures | P-521 HTLC key | HTLC, ECC | N | 132 |
| HTLC signatures | P-521 HTLC key | HTLC, hybrid | N | 132 |
| HTLC signatures | this commitment's `pq_htlc_key` | HTLC, hybrid | N | 644 at depth 7 |

N is the number of untrimmed HTLCs. All sizes are arithmetic. The P-521
sizes are the libp521 draft's: a 66-byte partial signature with a 134-byte
nonce pair, and a 132-byte signature. The proposal has not fixed an
encoding. The stateful SHRINCS sizes assume a balanced tree,
531 + ceil(d/8) + 16d bytes at depth d, with d = 20 for the funding key and
d = 7 for a per-commitment HTLC key. The formula is the encoding `pqsig`
tests and measures; the spec's README, under "Encodings", says how. Earlier
editions of this draft used 533 + 16d, which is exact only from depth 9 to
16, and so gave 853 and 645.

The receiver verifies every signature of both sets before it revokes its
previous commitment. A state for which the hybrid-leaf signatures are
missing or invalid is not a state.

All of the signatures are over the same transactions. A witness is not part
of a transaction id, so the commitment has one id whichever leaf spends the
funding output, and the second-level transactions signed for it are valid
either way.

### The funding key's budget

`pq_funding_key` is fixed in the funding output and signs once per update.
There are two ways to run it.

*Stateful.* Leaf *n* of a node's `pq_funding_key` signs the peer's
commitment number *n*: the commitment number is the leaf index. There is
no separate counter to persist for commitments. A node already writes the commitment it
signs before it releases the signature (spec rule S2), and turn taking
with exact replay gives one transaction per commitment number, so a
retransmission signs the same message with the same leaf. A node whose
channel state rolls back loses funds today, and `channel_reestablish`
already stops a node that is behind its peer from signing (spec rule E7).

A tree does not have 2^48 leaves, the range of BOLT 2's commitment
numbers. All of a tree's leaves are generated when the key is made. A
balanced tree of depth 20 has about a million, at 854 bytes a
signature, and costs 547,649,022 compressions to generate (from the
SHRINCS spec's table). Depth 16 has 65,536 and costs 34,502,142.

The top R leaves of the tree are a reserve (an owner's ruling, 2026-12-11).
They sign what has no commitment number: a closing transaction, one leaf for
each closing signature a node makes as closer or closee under the simplified
close with RBF, and a node's own commitment when it broadcasts through the
hybrid funding leaf. Commitment numbers stop at 2^d - R. Each reserved leaf
is used under the same persist-before-release rule as a commitment leaf
(spec rule S2), which needs a small persisted record of the reserve. R is
provisional at 1,024, one bottom subtree of the SHRINCS node cache. A cap on
closing signatures per close is needed so that a peer cannot spend a node's
reserve with fee bumps, and its value is open.

Past the last usable leaf, a channel may either splice to fresh funding keys
or sign statelessly. Both are allowed (an owner's ruling, 2026-12-11). The
mechanism of each is open.

*Stateless.* 5,777 bytes and about 1.7 million compressions per update,
with a budget of 2^40 that no channel will reach. The SHRINCS spec itself
suggests this for Lightning, on the grounds that the size only matters in
a force close. That is true on chain. It is not true on the wire or in
CPU: every update pays for it.

Recommendation: stateful by default, stateless after the last leaf and
after any restore from a backup. A node that has lost its counter signs
statelessly with its own keys and bears the cost: the 5,777-byte signatures
are its own and the peer's stay stateful (an owner's ruling, 2026-12-11). Stateful signing through `pqsig` has been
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

A Lightning message is at most 65,535 bytes. Each HTLC adds two P-521
signatures of 132 bytes and a stateful SHRINCS signature of 644, which
with a two-byte length is 910 bytes, and the rest of the message is
1,424 bytes. One `commitment_signed` therefore holds 70 HTLCs (a theorem of
the [Lean package on btclean](formal/chain/README.md) about codecs of the
spec's provisional fields). PR 1330 already lowers `max_accepted_htlcs` to 114 for the 10 kvB
limit on version 3 transactions. So this channel type either lowers the
limit further, to about 70, or splits `commitment_signed` across messages
the way splicing already batches it. With stateless HTLC signatures the
bound would be 10, which is why the per-commitment stateful key is in the
design. Before the rulings of 2026-12-11, with one P-521 signature for each
HTLC, these figures were roughly 80 and 11.

### Leaf reuse and the hybrid leaf

This is reasoning in prose and not a proof. When a leaf could be spent by
SHRINCS signatures alone, a reused SHRINCS leaf could by itself hand the
peer a spend. With no such leaf, every leaf that holds a SHRINCS key also
needs a P-521 signature, and for the funding output that is a MuSig2
signature the peer cannot make alone. So a reused SHRINCS leaf does not by
itself let the peer spend. That holds only while P-521 is unbroken, which is
the case the SHRINCS signatures exist not to depend on. The persist rules
stay as they are.

## Signature modes

The owner's direction of 2026-12-07 named three modes, hybrid, ECC-only and
PQC-only, matching the three funding leaves of that date. The rulings of
2026-12-11 replace them. With no leaf spent by SHRINCS alone, there is no
PQC-only mode, and since both sets of signatures are exchanged on every
update there is no ECC-only mode. A channel is in one of two states.

| State | Signatures exchanged on an update |
|---|---|
| ECC leaves enabled | the ECC-leaf signatures and the hybrid-leaf signatures |
| ECC leaves disabled | the hybrid-leaf signatures only |

The state is not part of what a signature signs. The hybrid-leaf signatures
are the same in both states, so the change of state never makes a leaf sign
two messages. While ECC leaves are enabled the protection against a peer
that withholds the hybrid set is the receiver's check: it requires both.

The Go package `chansig` has not followed. It still implements the three
modes of 2026-12-07 behind one signer and one verifier, and it is not
changed by this revision. Its PQC mode, a SHRINCS signature alone, matches
no leaf of this design. Its Hybrid mode carries one P-521 stand-in signature
and one SHRINCS signature, each standing alone, where the ECC-enabled state
needs two MuSig2 partial signatures and a SHRINCS signature. Its README has
the encoding, the sizes and the costs, and
[the wiki page](wiki/concepts/signature-modes.md) summarizes them.

Two parts of `chansig` were stand-ins already and are marked as such. Its
ECC half is secp256k1 Schnorr where this design has P-521, and a
single-signer signature where this design has a MuSig2 partial signature.
How the two nodes agree that ECC leaves are disabled is not written down
(see [open questions](wiki/open-questions.md)).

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
    A->>B: commitment_signed (ECC-leaf and hybrid-leaf signatures)
    B->>A: revoke_and_ack
    B->>A: commitment_signed (ECC-leaf and hybrid-leaf signatures)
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
commitments can be pending. With one in flight it reduces to one nonce for
each funding leaf, so two, each way per turn.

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
   [the turn protocol](spec/01-turn-protocol.md), section 9, point 2; this
   sentence first allowed updates before `yield`.)
2. **No fee rule.** PR 867 requires `update_fee` to be alone in its
   commitment. Zero-fee commitments have no `update_fee`, so the rule and
   the cases it creates are gone.

Writing the spec found that a third change is needed (turn protocol,
section 9, point 6). PR 867 decides whose turn is unfinished on reconnection from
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

### Points the turn protocol settles

[The turn protocol](spec/01-turn-protocol.md), section 9, settles nine points
that PR 867 or the brief for the first stage left open. The decisions and the
rules that state them are there; the reasons are here. They were moved out of
the spec on 2026-12-12.

1. **What "has started its own turn" means.** The holder has sent at least
   one update in this turn: phase Building, Signed or Revoked. Since a turn's
   first message is always an update (rule C1), this is the same as "has sent
   any message of its turn". It is the only point at which the other node can
   have seen part of the turn.
2. **Whether an out-of-turn node may send updates before `yield`.** No.
   PR 867's optimistic updates need a rule for dropping them when the holder
   starts its own turn, and a rule for which updates a later turn includes;
   this rule needs neither. The cost is small: the requester's
   `commitment_signed` cannot leave before the `yield` arrives in either
   design, so the turn completes after the same number of round trips. What
   is lost is only that the update messages themselves travel after the
   `yield` instead of before it, which matters only when the updates are
   large compared to the round trip. Not measured. Since no honest node
   sends an update out of turn, a holder that receives one fails the channel
   (rule U4). PR 867's two answers, ignore it or yield and process it, exist
   only for the optimistic updates this rule removes.
3. **A `yield` that crosses the holder's own updates.** It cannot happen. A
   holder yields only in HoldIdle (rule N2), so it has sent no update in the
   turn it yields, and after yielding it does not hold the turn and sends no
   update (rule U1). The out-of-turn node sends no updates to be crossed
   (point 2). The race that remains is `update_noop` against the start of
   the holder's turn, and rule N3 settles it: the holder ignores the request
   and the requester gets the turn when that turn ends. A `yield` that
   arrives after an update of the same turn is a violation (rule N5), which
   TLC checks no honest run produces.
4. **Empty turns.** Not allowed (rules C1 and C8). An empty turn would spend
   a leaf of each node's `pq_funding_key` to change nothing, and its only
   use, handing the turn over, is what `yield` is for.
5. **Handing the turn back when the holder has nothing to send.** The turn
   stays with the holder until the other node asks (rule N4). An unsolicited
   `yield` would need rule N5 to accept a `yield` with no request
   outstanding, and so one more case in which the two nodes must agree. The
   cost is that a node that does not hold the turn always pays one round trip
   (`update_noop`, `yield`) before it can send. In a busy channel this rarely
   applies, since each turn hands the turn to the other node. The latency
   cost is open.
6. **What `channel_reestablish` carries.** One TLV, `turn_unfinished` (rule
   E2). BOLT 2's two counters cannot tell the other node that a turn is
   unfinished when the holder's `commitment_signed` was never received. In
   that state (holder persisted HolderSigned, the other node never wrote)
   the other node's persisted state is exactly its state before the turn,
   and the holder's two counters are the same as at rest. PR 867's test, that
   a node's sent `next_commitment_number` exceeds its received
   `next_revocation_number`, is true for both nodes at rest under BOLT 2's
   definitions (*h* + 1 > *h*), so it cannot be used as written. Without the
   field, if the holder is the greater node id, the lesser one takes the turn
   by rule E6 while the holder replays: both hold the turn. Mutant
   `MutNoTurnBit` removes the field and TLC finds exactly that.
7. **An out-of-turn `commitment_signed`.** A protocol violation: the
   receiver fails the channel (rule C6). PR 867 would have it ignored, but an
   ignored signature is a spent leaf over a commitment the signer must then
   never sign differently, and the receiver still holds a valid signature for
   a commitment that the protocol has abandoned. Mutant `MutOutOfTurnSig`
   restores PR 867's rule and TLC finds two commitments in flight at once.
8. **`update_fail_malformed_htlc`.** Folded into `update_fail_htlc`. It
   removes an HTLC under the same conditions and leaves the same state.
9. **The resting turn after reconnection.** It goes to the lesser node id
   (rule E6), as in PR 867. A turn transfer by `yield` is not persisted, so
   this is the only rule both nodes can apply to the same facts. The greater
   node may lose an idle turn on reconnection, which costs it one
   `update_noop` round trip.

## PTLCs

A channel may carry PTLCs beside HTLCs (an owner's ruling, 2026-12-12). A
PTLC's lock is a P-521 point T, and the node that claims it reveals the
scalar t with T = t*G. No script holds the point. The lock is an adaptor
signature: a pre-signature that verifies against T and becomes an ordinary
P-521 signature when t is added, so that publishing the signature publishes
t. The [PTLC document of the spec](spec/04-ptlcs.md) has the scripts, the
transactions and the message fields, and [appendix A](spec/appendix-sizes.md)
the sizes.

**A PTLC is not post-quantum.** A SHRINCS signature cannot be an adaptor
signature, and whoever can compute discrete logarithms on P-521 computes t
from T. So the hybrid leaves of a PTLC output carry the same point lock as
the ECC leaves, and the lock is as strong as P-521 and no stronger. The
SHRINCS keys in those leaves keep a third party out. They do not keep the
claiming node from claiming without having paid for t. While ECC leaves are
enabled this costs nothing, because every output can already be spent by
whoever forges a P-521 signature. Once ECC leaves are disabled a node stops
offering PTLCs and offers HTLCs (the same ruling).

**What changes in the outputs.** A received PTLC is a received HTLC without
the hash check: the owner claims through the PTLC-success transaction, on
which the remote node's P-521 signature starts as a pre-signature under T.
An offered PTLC needs a new transaction. The remote node cannot claim with a
preimage, so it claims with a PTLC-claim transaction that the owner signed
in advance with a pre-signature under T, and that pays the remote node's
`to_remote` tree. The hybrid claim leaf holds the remote node's fixed
`pq_payment_key` and no SHRINCS key of the owner.

**Why turn taking helps.** The owner's pre-signature on the PTLC-claim
transaction is a signature about the owner's own commitment, which HTLCs
never need. In BOLT 2's update protocol a node does not know its own next
commitment when it signs its peer's, so those pre-signatures would travel
later, in `revoke_and_ack` or a new message. With turn taking both
commitments at the next height are fixed when the holder signs, so each
`commitment_signed` carries the sender's claim pre-signatures for its own
commitment beside the signatures for the receiver's, and each node checks
all of it before it revokes. Nothing is added to the turn. A reconnection
replays the stored message, so a pre-signature is never made twice for one
transaction with different nonces. The same property, that both commitments
at the next height are fixed when the holder signs, is what lets the
commitment number be the leaf index and what lets MuSig2 nonces for
second-level transactions be exchanged in step (variants section). This is
argued in prose, and the earlier PTLC proposals for BOLT 2 were not re-read.

**Cost.** By arithmetic, the remote node's claim of an offered PTLC is 502
witness bytes through the ECC leaf and 1,103 through the hybrid leaf,
against 373 and 974 for an HTLC, and the owner's success spend of a received
PTLC is 502 and 1,896 against 574 and 1,970. A PTLC adds 910 bytes to
`commitment_signed`, as an HTLC does, and one the sender offered adds 268
more, since a pre-signature is 133 bytes, so a message holds 54 to 70 PTLCs.

**In the code and the models** a PTLC is an entry of the ledger with a point
lock (the same ruling). The turn protocol treats the two kinds alike, and
the lock kind is part of the digest a commitment signature signs, in the Go
ledger and in the TLA+, P and Lean models. Nothing else about a PTLC is in
the code.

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
[the turn protocol](spec/01-turn-protocol.md): seven phases per node,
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
   half, which are now the ECC-leaf signatures and the hybrid-leaf
   signatures.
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
signatures and the Merkle proofs. These are the signatures the nodes expect
to publish.

Through the hybrid leaves, with stateful signatures (arithmetic, from the
tables below):

| Spend | Witness |
|---|---:|
| Funding output | a MuSig2 signature of 132, the 66-byte `P_agg`, two SHRINCS signatures of 854, a 137-byte script, a proof: about 2.1 KB |
| `to_local` after the delay | a P-521 signature of 132, a SHRINCS signature of 548 or a little more, script, proof: about 0.9 KB |
| HTLC second level | two P-521 signatures, 644 from the remote, 644 local, script, proof: about 1.9 KB |

To spend the funding output through the hybrid leaf a node needs its own
SHRINCS signature on its own commitment, which no update gave it. It makes
that signature at broadcast with a leaf from the reserve (see "The funding
key's budget"), or statelessly if it has lost its counter. With one node
stateless the funding spend is about 7.0 KB of witness, and with both about
11.9 KB.

### Witness sizes for each spend

The tables below give every spend, through each kind of leaf. All of it is
arithmetic on assumed scripts and encodings; no transaction has been built.
They were computed on 2026-12-11 by a script that is not in the repository,
recomputed on 2026-12-12 with the SHRINCS sizes below and on 2026-12-21, by
Lean, for the hybrid funding rows, and replace the tables of the earlier edition, which had rows for leaves
spent by SHRINCS alone and assumed a 67-byte key. Sizes are in bytes. The
witness total is the signatures, any other stack items, the script and the
Merkle proof, with their length prefixes and the item count. The last column
is the witness total divided by four, rounded up, so it leaves out the 41
bytes of the input that are not witness.

The assumptions are these. A P-521 signature is 132 bytes, with no sighash
byte counted, and a key is 66 bytes, the libp521 draft's x-only form. A
SHRINCS key is 48 bytes and a stateful signature is 531 + ceil(d/8) + 16d:
854 for the funding key at depth 20 and 644 for a per-commitment HTLC key at
depth 7, the remote node's and the owner's alike. A fixed key that signs
rarely is taken as 548, its smallest signature. A
stateless signature is 5,777. The proof is one byte of leaf version and 32
bytes for each level, with no internal key. The tree shapes are the spec's:
both funding leaves and both `to_remote` leaves at depth 1, the four-leaf
trees at depth 2, and in the six-leaf HTLC trees the timeout and success
leaves at depth 3 and the revocation leaves at depth 2. The HTLC scripts are
PR 1330's version 3 scripts, read from its diff on 2026-12-11, with the full
SHA-256 check in place of the 160-bit one, and the hybrid scripts are those
of the [spec](spec/03-transactions-and-scripts.md). The spec's [appendix
A](spec/appendix-sizes.md) holds the same tables.

Funding output. The hybrid rows also carry the 66-byte `P_agg`, which is in
the total and not in the signature column:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| ECC leaf (MuSig2) | 132 | 68 | 33 | 237 | 60 |
| Hybrid leaf, stateful | 1,840 | 137 | 33 | 2,087 | 522 |
| Hybrid leaf, one node stateless | 6,763 | 137 | 33 | 7,010 | 1,753 |
| Hybrid leaf, both stateless | 11,686 | 137 | 33 | 11,933 | 2,984 |

Balance outputs:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| `to_local` after the delay, ECC | 132 | 72 | 65 | 273 | 69 |
| `to_local` after the delay, hybrid | 680 | 122 | 65 | 874 | 219 |
| `to_remote`, ECC | 132 | 68 | 33 | 237 | 60 |
| `to_remote`, hybrid | 680 | 118 | 33 | 838 | 210 |

HTLC spends. The success rows also carry the 32-byte preimage, which is in
the total and not in the signature column:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| Offered, timeout through the HTLC-timeout transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Offered, timeout through the HTLC-timeout transaction, hybrid | 1,552 | 236 | 97 | 1,896 | 474 |
| Offered, success by the remote, ECC | 132 | 107 | 97 | 373 | 94 |
| Offered, success by the remote, hybrid | 680 | 157 | 97 | 974 | 244 |
| Received, success through the HTLC-success transaction, ECC | 264 | 175 | 97 | 574 | 144 |
| Received, success through the HTLC-success transaction, hybrid | 1,552 | 275 | 97 | 1,970 | 493 |
| Received, timeout by the remote, ECC | 132 | 73 | 97 | 306 | 77 |
| Received, timeout by the remote, hybrid | 680 | 123 | 97 | 907 | 227 |
| Second-level output after the delay, ECC | 132 | 72 | 65 | 273 | 69 |
| Second-level output after the delay, hybrid | 680 | 122 | 65 | 874 | 219 |

Revocation spends. The hybrid rows also carry the 32-byte per-commitment
secret:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| `to_local`, ECC | 132 | 68 | 65 | 269 | 68 |
| `to_local`, hybrid | 680 | 153 | 65 | 938 | 235 |
| HTLC output, ECC | 132 | 68 | 65 | 269 | 68 |
| HTLC output, hybrid | 680 | 153 | 65 | 938 | 235 |
| Second-level output, ECC | 132 | 68 | 65 | 269 | 68 |
| Second-level output, hybrid | 680 | 153 | 65 | 938 | 235 |

Spends by a node that has lost a fixed key's counter. The SHRINCS signature is
stateless, 5,777 bytes, so each row is one 132-byte P-521 signature and one
stateless signature. The revocation and success rows also carry their 32-byte
secret or preimage:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| `to_local` after the delay, hybrid, stateless | 5,909 | 122 | 65 | 6,103 | 1,526 |
| `to_local` revocation, hybrid, stateless | 5,909 | 153 | 65 | 6,167 | 1,542 |
| `to_remote`, hybrid, stateless | 5,909 | 118 | 33 | 6,067 | 1,517 |
| Offered, success by the remote, hybrid, stateless | 5,909 | 157 | 97 | 6,203 | 1,551 |
| Received, timeout by the remote, hybrid, stateless | 5,909 | 123 | 97 | 6,136 | 1,534 |
| Second-level output after the delay, hybrid, stateless | 5,909 | 122 | 65 | 6,103 | 1,526 |

Each of these inputs is over 1,000 virtual bytes on its own. A node restored
from a backup sweeps `to_remote` this way after its peer force closes, so
while only hybrid leaves work it cannot use `to_remote` as the child that pays
for the version 3 commitment. This is the constraint of the fee bumping constraint below in a
second place.

A fixed key that has lost its counter signs statelessly, and its 548 becomes
5,777. Both per-commitment HTLC keys are taken at depth 7, a tree of 128
leaves, which covers the 70 HTLCs that fit one `commitment_signed`; with 114
HTLCs in each direction a commitment can hold 228, and both keys are then
depth 8 and each signature 660 bytes. Until 2026-12-12 these tables took the
owner's signature as 565, a figure kept from an earlier edition that no rule
of the spec gives.

**Fee bumping needs attention.** The commitment pays no fee; a child that
spends the anchor pays it. That child also spends one of the node's own
outputs. Version 3 rules limit the child to 1,000 virtual bytes (BIP 431,
recalled, not re-read). A wallet input signed with a stateless SHRINCS
signature is 5,777 witness bytes, which is about 1,444 virtual bytes on its
own. So once ECC leaves are disabled, a node cannot bump its commitment with
a statelessly signed input. It needs wallet outputs it can spend with
stateful signatures, kept ready for this purpose, unless the consensus
change discounts these witnesses or the relay limit changes. This is the
most serious constraint found in this draft and it should go to the authors
of the base-layer proposal.

The size limit on the commitment itself also needs recomputing for this
channel type: the funding witness is larger, and every output script is 34
bytes if the new witness program is 32 bytes.

## When ECC leaves are disabled

Only the pure ECC leaves are expected to be disabled (an owner's ruling,
2026-12-11). Because both sets of signatures are exchanged on every update,
disabling them does not strand a channel and does not force it to close.
Both sides stop sending the ECC-leaf signatures and their nonces, and keep
exchanging the hybrid ones. P-521 and MuSig2 therefore stay for the life of
the channel. Updates, force closes and cooperative closes go through hybrid
leaves.

A cooperative close is then a MuSig2 signature for the hybrid funding leaf
and one fresh SHRINCS signature from each node, each made with a leaf from
the reserve, so stateful and small. The nodes exchange these hybrid-leaf
signatures at every close, including while ECC leaves are enabled, when they
expect to publish only the ECC-leaf one (an owner's ruling, 2026-12-11). A
close therefore always spends reserved leaves. A node that has lost its counter signs
its closing signatures statelessly: it is the one whose signature is 5,777
bytes, and as closer it pays the fee for its own larger witness. The peer's
signatures stay stateful (an owner's ruling, 2026-12-11).

Until then, the channel's funds are exactly as safe as P-521. Anyone who
can forge a P-521 signature can spend the funding output through its ECC
leaf. That is inherent in having an ECC leaf, and it is the base-layer
proposal's own trade. After ECC leaves are disabled, a spend needs both a
P-521 signature and SHRINCS signatures.

## Moving existing channels

PR 1340 lets a splice change the channel type: the initiator names the new
type in `splice_init` and the responder echoes it in `splice_ack`. That is
the migration path. A splice already replaces the funding output, so it
can replace the funding keys with the two key sets above, and the same
mechanism later renews a stateful funding key that is running out of
leaves. PR 1324's nonce fields for splicing taproot channels are needed
for the MuSig2 signatures as they are.

The channel type needs a feature bit. Which, and whether it depends on
82/83, is for the BOLT issue.

## Watchtowers

A tower needs a signed justice transaction per revoked state. Through a
hybrid leaf that includes a SHRINCS signature by `pq_revocation_key` per
state, made in advance. That key then signs once per update, like the funding key, and
has the same choice between a large stateful tree and stateless
signatures. A node that does not use a tower signs with it only on a
breach.

## Variants the owner may want

**A hybrid-only channel type.** No ECC leaves anywhere, only the hybrid
leaves. This is the channel as it is after ECC leaves are disabled, chosen
from the start. It removes the reliance on P-521 alone for safety today, and
removes one of the two MuSig2 sessions and one of the two P-521 signatures
for each HTLC on every update. It keeps MuSig2. It costs two SHRINCS
signatures on chain for every close, including cooperative ones. It could be
a second channel type sharing all of the machinery. An earlier edition
described this variant as PQC-only, with MuSig2 removed, which no longer
fits: there is no leaf spent by SHRINCS alone.

**A nonce in each script, to vary the leaves per commitment.** Not adopted.
It is not needed: every tree with a revocation leaf already differs per
commitment through the revocation hash and the tweaked P-521 keys, which are
still tweaked per commitment. `to_remote` is static on purpose, so that a
node that lost its state can find its output.

**A hash beside the point in a PTLC's hybrid leaves.** Not adopted. Each hop
would get H_i = SHA256(t_i) beside T_i, and the hybrid leaves would check
the preimage as well as the adaptor signature, so that the lock would
survive a break of P-521. A forwarding node cannot check that the hash it is
given matches the point it is given without a zero-knowledge proof of that
relation. Without the proof, once P-521 is broken, a sender that built the
hashes dishonestly and a later hop can take money from the hop between
them. And a payment whose every hop shares a hash-linked secret is an HTLC
payment with more steps.

**The hash check in the ECC revocation leaf too.** One revocation script in
place of two, at 32 more witness bytes on a penalty spend. It moves the ECC
leaves away from PR 1330, which costs review. Not recommended for the first
draft.

**MuSig2 for the second-level HTLC transactions, in the ECC leaves.** A
sketch, not adopted. PR 1330 spends a second-level transaction with two plain
signatures. With one commitment in flight the two could become one MuSig2
signature, as the funding spend is. By the arithmetic of the size tables, the
ECC witness of an HTLC-timeout spend would fall from 504 bytes to about 300,
roughly 50 virtual bytes for each HTLC in a force close. The hybrid leaves
are unchanged: by ruling they use plain P-521 signatures, and SHRINCS does
not aggregate.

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

**No second-level HTLC transactions through the hybrid leaves.** This would
remove 2N signatures per update. It was considered and rejected: without the
second level, the HTLC timeout and the revocation delay cannot be
separated, and every hop's CLTV delta would have to exceed its
`to_self_delay`.

## Open questions

- What the new script actually offers: the opcodes, the sighash flags for
  SHRINCS signatures (the spec assumes those of P-521 signatures, rule BL6,
  because the remote's SHRINCS signature on a second-level transaction must
  leave room for a fee input), the witness program size, whether a signature can be
  checked against data on the stack. A way to verify one signature over a
  Merkle root of several transactions would remove the per-HTLC
  signatures.
- MuSig2 on P-521, and tweak derivation on P-521.
- Whether a PQC leaf can check a P-521 key and a SHRINCS key with separate
  checks, which every hybrid leaf assumes, or what the base layer's own
  hybrid key looks like.
- Whether a P-521 check inside a PQC leaf survives the disabling of ECC
  leaves, which the design assumes.
- The fee-bumping constraint above.
- `max_accepted_htlcs` for this type, or batching.
- Whether a per-commitment HTLC key may reuse one stateless component
  across commitments to avoid regenerating it each time. The SHRINCS
  spec's cheapest key generation is 309,054 compressions, most of it the
  stateless component. This needs the part of the spec that was not read,
  and probably its authors.
- The size of the reserve of funding-key leaves, provisional at 1,024, the
  cap on closing signatures in one close, and who pays when the closee is
  the node that signs statelessly.
- How the two nodes agree that ECC leaves are disabled.
- PTLCs: the adaptor signature on P-521 is a libp521 draft with no security
  proof, what happens to a PTLC offered or pending when ECC
  leaves are disabled, and how the point and the per-hop tweak travel in
  the onion.
- How the leaf index relates to the commitment number after a splice to
  fresh funding keys. Commitment numbers continue across a splice (BOLT 2
  splicing, recalled, not re-read), and a fresh tree starts at leaf 0, so
  the mapping needs an offset fixed at the splice or some other rule.
- Signing times beyond depth 12 other than one run at depth 20 and the
  `shrincs` module's own runs with the node cache, and the latency of a turn
  with real signatures, which is unmeasured.
- The latency cost of turn taking, measured. For now an idle node keeps
  the turn until asked (turn protocol, section 9, point 5); whether it should hand
  the turn back early is open until the cost is measured.
- Which `protofsm` API to build on. lnd PR 11229, which adds the typed
  outbox and the transition table that the `chanfsm` stack uses, is still
  open.

## Proposed repository layout

```text
pq-lightning-channels/
  docs/
    design.md     This file.
    spec/         The draft channel type, in BOLT form: four documents and two appendices.
    SPEC.md       Requirements derived from the models.
  ledger/      The value model of the protocol state.
  chanfsm/     The protofsm state machine and its transition table.
  pqsig/       The SHRINCS half of commitment_signed.
  chansig/     The funding-output signatures of commitment_signed: P-521 MuSig2 and SHRINCS.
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
