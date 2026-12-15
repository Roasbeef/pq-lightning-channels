---
title: Keys, their derivation and what is exchanged
type: concept
updated: 2026-12-14
sources: [docs/formal/chain/README.md, docs/formal/chain/PqChain/Shrincs/Keys.lean, docs/spec/02-funding-and-messages.md, docs/spec/README.md, docs/design.md, pqsig/pqsig.go]
---

# Keys, their derivation and what is exchanged

Each node has two sets of channel keys, one on P-521 and one of SHRINCS keys,
and the two sets rotate in different ways. A P-521 key can be tweaked, so the
P-521 keys of a commitment are derived from a base point and a per-commitment
point as BOLT 3 does it. A SHRINCS key cannot be tweaked (spec README,
"Encodings"), so a SHRINCS key is either fixed for the life of the funding
output or generated new for one commitment. This page says which key is
which, what each is derived from, and which message carries it. The rules are
KY1 to KY13 and the message requirements MO, MF, MR, MC and MV of [document
2 of the spec](../../spec/02-funding-and-messages.md). Most of them are marked
provisional there. The P-521 derivations of KY1 to KY3 and the shachain are
modelled in Lean, with the hash to a scalar as a parameter, and so is the
nonce flow of KY12 and KY13 for one node ([P-521 in the Lean
package](../implementation/p521-lean.md)). Since 2026-12-14 so are the
SHRINCS keys' generation and counters, KY3 to KY11, over btclean's
transcription of btcd's signer, with the derivations the spec leaves open as
named parameters ([the SHRINCS keys and their
counters](../../formal/chain/README.md#the-shrincs-keys-and-their-counters)).

## The keys of one node

| Purpose | P-521 | SHRINCS | How the SHRINCS key changes |
|---|---|---|---|
| Funding | `funding_pubkey`, in the MuSig2 key | `pq_funding_key` | fixed until the next splice |
| Revocation | `revocation_basepoint`, tweaked | `pq_revocation_key` | fixed |
| Delayed payment | `delayed_payment_basepoint`, tweaked | `pq_delayed_key` | fixed |
| Payment | `payment_basepoint`, not tweaked | `pq_payment_key` | fixed |
| HTLC | `htlc_basepoint`, tweaked | `pq_htlc_key` | one new key for each commitment |

The table is the one of section 2 of document 2. A hybrid leaf uses the same
tweaked P-521 key as the ECC leaf for the same condition (rule KY1), and adds
the SHRINCS key beside it.

## What is fixed when the channel opens

`open_channel` and `accept_channel` each carry the sender's fixed keys, in two
TLV fields (rules MO1 and MO2).

| Field | Contents | Bytes |
|---|---|---:|
| `p521_channel_keys` | `funding_pubkey`, `revocation_basepoint`, `payment_basepoint`, `delayed_payment_basepoint`, `htlc_basepoint`, `first_per_commitment_point`, each a 67-byte point | 402 |
| `pq_channel_keys` | `pq_funding_key`, `pq_revocation_key`, `pq_delayed_key`, `pq_payment_key`, each 48 bytes, then one byte `pq_funding_depth` | 193 |

The byte counts are the sums of the lengths in the TLV table of section 4
(arithmetic). The four SHRINCS keys must not change while the funding output
is unspent (rule KY3). `pq_funding_depth` is the depth of the sender's
`pq_funding_key` tree, which the public key does not carry and a verifier
needs ([the commitment number is the leaf
index](commitment-number-is-leaf.md)).

The fixed SHRINCS keys sign at different times. `pq_funding_key` signs on
every update: leaf *n* signs the peer's commitment number *n* (rule KY4).
`pq_revocation_key`, `pq_delayed_key` and `pq_payment_key` sign only when a
commitment is on chain, each from a counter of its own, and statelessly if
that counter may be lost (rule KY5). `pq_payment_key` also signs the remote
node's direct spends of an HTLC output (rule KY11).

## What changes with each commitment

For each of its own commitments a node, the owner, has four things that the
other node, the signer, must hold before it can sign that commitment.

| Value | Size | What it is derived from | Where it appears |
|---|---:|---|---|
| Per-commitment point | 67 | the per-commitment secret, read as a scalar, times the P-521 generator (rule KY2) | the tweak of every tweaked P-521 key |
| `per_commitment_hash` | 32 | SHA-256 of the per-commitment secret (rule KY6) | the hybrid revocation leaf of every output |
| The owner's HTLC key, `local_pq_htlc_key` | 48 | a seed and the commitment number (rule KY10) | the hybrid two-key leaf of every HTLC output |
| Two MuSig2 verification nonces | 134 each | a secret, the commitment number and the leaf (rule KY13, a SHOULD) | the two funding-leaf signing sessions |

The per-commitment secret and its shachain are BOLT 3's, unchanged (rule
KY2). How a 32-byte secret becomes a P-521 scalar is not specified (open
point 3 of the spec).

The signer adds a fifth value of its own when it signs: the signer's HTLC
key, `pq_htlc_key`, which the commitment's scripts call `remote_pq_htlc_key`
(rule KY8). It is 48 bytes and travels in `commitment_signed` with the
signatures made under it.

### The revocation hash takes the place of a tweak

An ECC revocation leaf is spent with the private key of `revocation_pubkey`,
which the remote node can compute once it has the per-commitment secret. A
SHRINCS key has no such derivation. The hybrid revocation leaf therefore
names the remote node's fixed `pq_revocation_key` and checks the secret
itself against `per_commitment_hash` (rule KY6). The same shachain feeds both:
one secret gives the point for the ECC leaves and the hash for the hybrid
leaves.

### The two HTLC keys

Every HTLC output has a two-key leaf that is spent by a second-level
transaction signed by both nodes. In the hybrid leaf each node signs with a
P-521 key and a SHRINCS key, so a commitment has two SHRINCS HTLC keys, one
from each node. Each is a single key whose tree has one leaf for each HTLC
output, and leaf *i* signs the second-level transaction of the *i*-th HTLC
output and nothing else (rules KY8 and KY10). A node does not send one key
for each HTLC.

| | The signer's key | The owner's key |
|---|---|---|
| Name in the scripts | `remote_pq_htlc_key` | `local_pq_htlc_key` |
| Generated by | the node that signs the commitment | the node that holds it |
| Derived from | a channel seed, the commitment number and a hash of the commitment's contents | a seed and the commitment number |
| Sent in | `commitment_signed`, as `pq_htlc_key` | `channel_ready` and `revoke_and_ack`, as `next_pq_htlc_key` |
| Leaves | one for each second-level transaction of the commitment | at least the sum of the two nodes' `max_accepted_htlcs` |
| Signs | at once, every HTLC | only if the owner broadcasts the commitment |

The two derivations differ because the two nodes know different things when
they generate. The signer knows the commitment it is about to sign, so it
hashes the contents: the two balances, and for each untrimmed HTLC its id,
direction, amount, payment hash and expiry (rule KY9). A retransmission of
the same commitment then gives the same key and the same signatures, and a
different commitment at the same number gives a different key, so no leaf can
sign two messages. The hash leaves out the SHRINCS HTLC keys, because the
transactions the key signs spend outputs whose scripts contain it. The owner
sends its key one state ahead, before the contents exist, so it can use only
the commitment number and must take a tree large enough for any commitment.
That is argued safe because a node accepts one commitment for each of its own
commitment numbers (rule KY10, citing rule C7 of the turn protocol). Both
derivations are local. The peer cannot check them, and the spec fixes no
function or encoding for them.

Neither key keeps a counter. The commitment number selects the key and the
position of the HTLC output selects the leaf, so an HTLC that stays on the
commitment for many states is signed again in each state by that state's
keys. The bound is on the HTLC outputs of one commitment, not on how long an
HTLC lives.

### The size of an HTLC signature

A stateful SHRINCS signature under a balanced tree of depth *d* is
531 + ceil(*d*/8) + 16*d* bytes (spec README, "Encodings"), so the depth of
an HTLC key sets the size of every signature under it.

| Depth | HTLC outputs covered | One SHRINCS HTLC signature | Signatures of one second-level transaction, hybrid leaf |
|---:|---:|---:|---:|
| 1 | 2 | 548 | 1,360 |
| 7 | 128 | 644 | 1,552 |
| 8 | 256 | 660 | 1,584 |

The third column is the formula. The fourth is two P-521 signatures of 132
bytes and two SHRINCS signatures, with both HTLC keys at the same depth
(arithmetic; the figure at depth 7 is the one in [appendix
A](../../spec/appendix-sizes.md)). The signer's key needs only as many leaves
as the commitment has HTLC outputs, so on a commitment with few HTLCs its
signatures can be smaller than the owner's, whose tree is sized ahead of time.
The size tables do not use that and take depth 7 for both.

## What each message carries

The first diagram is the opening. Commitment 0 has no HTLC output, since no
HTLC can be added before the channel is ready, so no HTLC key is exchanged
for it (argued from the message rules, which list none).

```mermaid
sequenceDiagram
    participant O as Opener
    participant A as Accepter
    O->>A: open_channel (fixed P-521 keys, fixed SHRINCS keys and depth, first point, hash and two nonces for commitment 0)
    A->>O: accept_channel (the same fields)
    O->>A: funding_created (two MuSig2 partial signatures, SHRINCS signature by leaf 0)
    A->>O: funding_signed (two MuSig2 partial signatures, SHRINCS signature by leaf 0)
    O->>A: channel_ready (point, hash, owner's HTLC key and two nonces for commitment 1)
    A->>O: channel_ready (point, hash, owner's HTLC key and two nonces for commitment 1)
```

The second is one turn held by A, from commitment *n* to *n* + 1. Before it
starts each node already holds the other's point, hash, owner's HTLC key and
nonces for commitment *n* + 1, from `channel_ready` or from an earlier
`revoke_and_ack`.

```mermaid
sequenceDiagram
    participant A as A (holds the turn)
    participant B as B
    Note left of A: derive the signer's HTLC key for B's commitment n+1 from its contents
    A->>B: commitment_signed (signatures, and pq_htlc_key for B's commitment n+1)
    Note right of B: derive the signer's HTLC key for A's commitment n+1
    B->>A: revoke_and_ack (secret of B's commitment n, and point, hash, owner's HTLC key and nonces for B's commitment n+2)
    B->>A: commitment_signed (signatures, and pq_htlc_key for A's commitment n+1)
    A->>B: revoke_and_ack (secret of A's commitment n, and point, hash, owner's HTLC key and nonces for A's commitment n+2)
```

| Message | Fixed keys | For the sender's own commitment | For the receiver's commitment |
|---|---|---|---|
| `open_channel`, `accept_channel` | `p521_channel_keys`, `pq_channel_keys` | `per_commitment_hash`, `next_local_nonce`, `next_hybrid_nonce`, all for commitment 0 | none |
| `funding_created`, `funding_signed` | none | none | the three funding signatures for commitment 0 |
| `channel_ready` | none | `next_per_commitment_point521`, `per_commitment_hash`, `next_pq_htlc_key`, `next_local_nonce`, `next_hybrid_nonce`, all for commitment 1 | none |
| `commitment_signed` | none | none | the three funding signatures, `pq_htlc_key`, and three signatures for each HTLC |
| `revoke_and_ack` | none | the secret of the commitment it revokes, and `next_per_commitment_point521`, `per_commitment_hash`, `next_pq_htlc_key`, `next_local_nonces`, `next_hybrid_nonces` for the next commitment the peer has no values for | none |

The rows are rules MO1 to MO4, MF2 and MF3, MR1, MC2 to MC5, and MV1 and
MV2. When a node revokes commitment *k* the next-commitment values are for
commitment *k* + 2, which the spec states from memory of BOLT 2 and did not
re-read. The receiver of `revoke_and_ack` checks the secret both ways: its
SHA-256 must equal the hash it held, and it must generate the point it held
(rule MV3).

## What the keys cost to generate

Each node generates two SHRINCS keys in a turn: the signer's key for the
peer's commitment, and its own owner's key for the commitment two ahead. One
run on 2026-12-13 measured `pqsig.GenerateKey` on an Apple M4 Max with
`GOMAXPROCS` set to 1, three runs of 300 iterations at each depth, with a
benchmark that is not kept in the repository.

| Depth | Leaves | Key generation |
|---:|---:|---:|
| 1 | 2 | 15.5 ms |
| 7 | 128 | 19.0 ms |
| 8 | 256 | 22.5 ms |

About 15.5 ms of each is the same at every depth. Reading the library, that
part is the root of the stateless half of the key, which every SHRINCS key
commits to whether or not it ever signs statelessly. This was not checked
against the SHRINCS specification. Whether the per-commitment HTLC keys
may share one stateless component, which would remove that part, is [an open
question](../open-questions.md) tracked in issue 17. A signature under either
key took about 25 microseconds in the same run. The signing times of the
funding key are on [the cost of signing](cost-of-signing.md).

## What is not specified or checked

The derivation functions are not specified: how a secret becomes a P-521
scalar, and what a node hashes for either HTLC key. The Lean models take
each as a named parameter and derive the keys from it, and the theorems that
a fresh HTLC key shares no leaf with another assume, by name, that the
derivations have no collision on the keys a node makes. Rule KY8's "exactly
one leaf for each second-level transaction" cannot hold for a commitment with
one HTLC output, since btcd's smallest tree with a stateful leaf has two
leaves (`one_leaf_stateless`, a Lean theorem); the model asks for at least
as many leaves as outputs.
The Lean codecs check the lengths of the key fields and nothing about the
keys themselves ([verification layers](verification-layers.md)). The depth of
the owner's HTLC key is not settled: the size tables take depth 7, which
holds 128 HTLC outputs, and `max_accepted_htlcs` of 114 on both sides would
need depth 8 (rule KY10). Nothing here says the scheme is secure.
