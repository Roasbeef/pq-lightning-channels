---
title: "Spec 2: funding and messages"
type: spec
updated: 2026-12-12
sources: [docs/spec/channel.md, docs/design.md, docs/raw/2026-12-11-owner-rulings.md, docs/formal/chain/README.md]
---

# 2. Funding and messages

Status: draft, 2026-12-11. The feature bit, each node's keys, how the funding
key's leaves are spent, the fields the channel adds to BOLT 2's messages,
channel establishment, reestablishment and closing. When a node may send
`commitment_signed`, `revoke_and_ack` or `channel_reestablish` is the
[turn protocol](01-turn-protocol.md)'s rules, cited by identifier, and what the
signatures are over is [document 3](03-transactions-and-scripts.md).

No code builds these messages. The wire encodings are the one part with a
formal artifact, the [Lean package on btclean](../formal/chain/README.md),
whose theorems are about encodings and check no signature, key or point; each
section says what it covers.

## 1. Feature bits and channel type

No formal model yet. Every value here is a placeholder: the number, and
whether the bit depends on bits 82 and 83 of PR 1330, is for the BOLT issue
(open point 9).

| Bits | Name | Description | Context | Dependencies |
|---|---|---|---|---|
| TBD | `option_pq_channels` (placeholder name) | Node supports this channel type | IN | `option_channel_type`, `option_simple_close`, and the [turn protocol](01-turn-protocol.md) (the dependencies other than the turn protocol are those PR 1330 gives its own bit, provisional here) |

- **FB1.** A channel of this type MUST be opened with explicit channel type
  negotiation, as PR 1330 requires of its type.
- **FB2.** There is one channel type. It does not name a signature mode. A
  channel is in one of two states, ECC leaves enabled or ECC leaves disabled,
  and the state follows the base layer ([document 3, section
  9](03-transactions-and-scripts.md#9-ecc-leaves-enabled-and-disabled)).

Throughout the specification the channel type is assumed negotiated, and
unless a sentence says otherwise ECC leaves are enabled.

## 2. Keys

The P-521 keys are modelled in Lean in `PqChain.Ecc`, and the SHRINCS keys'
generation and counters in `PqChain.Shrincs.Keys`, with every derivation this
section leaves open as a named parameter (the rule map, section 10). Each node has two sets of channel keys (design draft,
"Keys"). The P-521 keys appear in ECC leaves and in hybrid leaves; the SHRINCS
keys appear only in hybrid leaves.

| Purpose | P-521 | SHRINCS |
|---|---|---|
| Funding | `funding_pubkey`, in the MuSig2 key | `pq_funding_key`, fixed until the next splice |
| Revocation | `revocation_basepoint`, tweaked per commitment | `pq_revocation_key`, fixed, with a hash check |
| Delayed payment | `delayed_payment_basepoint`, tweaked | `pq_delayed_key`, fixed |
| HTLC | `htlc_basepoint`, tweaked | `pq_htlc_key`, fresh for each commitment |
| Payment (`to_remote`, and the remote node's direct HTLC spends) | `payment_basepoint`, static | `pq_payment_key`, fixed |

### 2.1 The P-521 keys

- **KY1.** The P-521 keys are PR 1330's key set on P-521. For a commitment with
  per-commitment point `per_commitment_point`, the keys `local_delayedpubkey`,
  `local_htlcpubkey`, `remote_htlcpubkey` and `revocation_pubkey` are derived
  as BOLT 3 derives them, with the hash to a scalar of the
  [README](README.md#encodings). `remotepubkey` is the remote node's
  `payment_basepoint`, untweaked. A hybrid leaf uses the same tweaked keys as
  the ECC leaf for the same condition.
- **KY2.** The per-commitment secret and its shachain are BOLT 3's, unchanged.
  The per-commitment point is the secret, read as a scalar, times the P-521
  generator. How a 32-byte secret becomes a P-521 scalar is part of the
  unspecified derivation (open point 3). Provisional.

### 2.2 The SHRINCS keys

- **KY3.** `pq_funding_key`, `pq_revocation_key`, `pq_delayed_key` and
  `pq_payment_key` are sent once, when the channel opens, and MUST NOT change
  while the funding output is unspent.
- **KY4.** `pq_funding_key` is a stateful SHRINCS key. Leaf *n* signs the
  peer's commitment number *n*, and the top leaves are a reserve ([section
  3](#3-the-commitment-number-as-the-leaf-index)).
- **KY5.** `pq_delayed_key`, `pq_payment_key` and `pq_revocation_key` sign only
  when a commitment is on chain. A node SHOULD sign with them statefully, from
  a counter of its own for each key, and MUST sign statelessly if it may have
  lost that counter. The node that lost it bears the cost of the larger
  signature (an owner's ruling, 2026-12-11).
- **KY6.** **The revocation hash.** For each commitment the owner has a
  `per_commitment_hash`:

  ```text
  per_commitment_hash = SHA256(per_commitment_secret)
  ```

  The hybrid revocation leaf of every output of that commitment is

  ```text
  <revocation_pubkey> OP_CHECKSIGVERIFY
  OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY
  <remote_pq_revocation_key> OP_CHECKSIG
  ```

  where `remote_pq_revocation_key` is the fixed `pq_revocation_key` of the node
  that does not own the commitment. Only that node can use the leaf, and only
  after the owner has revealed the secret in `revoke_and_ack`: the secret gives
  it the private key of `revocation_pubkey`, and the script checks the secret
  itself beside its SHRINCS signature.
- **KY7.** The signer of a commitment needs the owner's `per_commitment_hash`
  before it signs, as it needs the per-commitment point. It travels where
  BOLT 2 sends the per-commitment point, in the TLV `per_commitment_hash`
  ([section 4](#4-tlv-types)). Provisional.
- **KY8.** **The signer's HTLC key is fresh for each commitment.** The node
  that signs a commitment generates a new stateful SHRINCS key for it,
  `pq_htlc_key`, and sends the public key in `commitment_signed`. In the
  commitment's scripts this key is `remote_pq_htlc_key`. Its tree has exactly
  one leaf for each second-level transaction of the commitment, and leaf *i*
  signs the second-level transaction of the *i*-th HTLC output. It signs
  nothing else.
- **KY9.** The signer MUST derive that key from a channel seed, the commitment
  number, and a hash of the commitment's contents other than the SHRINCS HTLC
  keys: the two balances, and for each untrimmed HTLC its id, direction,
  amount, payment hash and expiry. A retransmission of the commitment then
  produces the same key and the same signatures, and a different commitment at
  the same number gets a different key, so it cannot reuse a leaf. The hash
  leaves out the keys because the transactions the key signs spend outputs
  whose scripts contain it. Provisional. The derivation is local and the peer
  cannot check it, so the encoding of what is hashed is the node's own.
- **KY10.** **The owner's HTLC key.** The owner of a commitment has its own
  per-commitment SHRINCS key in the two-key HTLC leaves, `local_pq_htlc_key`.
  The owner derives it and sends it ahead of time, as `next_pq_htlc_key`, in
  the messages that carry the next `per_commitment_hash`. It signs at most
  once for each HTLC, when the owner broadcasts that commitment, and leaf *i*
  signs the second-level transaction of the *i*-th HTLC output. Provisional.
  The owner sends the key before it knows the commitment's contents, so it
  derives the key from a seed and the commitment number alone, and chooses a
  tree large enough for `max_accepted_htlcs` in each direction: its leaves
  number at least the sum of the two nodes' limits, the most HTLC outputs its
  commitment can hold. With both limits at 114 that is 228 leaves and depth
  8, and with a sum of at most 128 it is depth 7, the depth the size tables
  take ([appendix A](appendix-sizes.md#1-method-and-assumptions)). That is safe
  on the same argument as rule LF2: a node accepts one commitment for each of
  its own commitment numbers (turn protocol, rule C7).
- **KY11.** **The remote node's direct spends** of an HTLC output, the success
  path of an offered HTLC and the timeout path of a received HTLC, are signed
  in the hybrid leaf by the remote node's fixed `pq_payment_key`, under rule
  KY5, and not by a per-commitment key. Provisional.

### 2.3 Nonces

The terms, and why each commitment has two MuSig2 sessions, are in the
[README](README.md#nonces).

- **KY12.** A node MUST NOT use a MuSig2 secret nonce for two different
  signing sessions. A node that owns commitment *k* MUST complete at most one
  partial signature for *k* in each of its two sessions.
- **KY13.** A node SHOULD derive its two verification nonces for commitment
  *k* deterministically from a secret, *k* and the leaf, as the simple taproot
  channels BOLT recommends with its counter-based scheme, so that it stores no
  secret nonce and so that it sends the same nonces for *k* after a
  reconnection (rule MC8). A signing nonce MUST NOT be derived that way, since
  its partial signature depends on the peer's nonce (design draft, variants
  section, which states the argument for second-level nonces).

## 3. The commitment number as the leaf index

A leaf of `pq_funding_key` must never sign twice, and the turn protocol gives
each leaf one message. This section adds the reserve, the bounds of the tree,
and what happens past its end. Let *d* be the depth of a node's
`pq_funding_key` tree and *R* the size of the reserve.

LF1 and LF2 are property P4 of the turn protocol (`NoLeafReuse` in TLA+ and P,
`ledger_no_leaf_reuse` in Lean) and the Lean leaf theorem
`no_leaf_reuse_record` ([`Record.lean`](../formal/lean/PqChannels/Leaf/Record.lean)).
The Lean package on btclean ties LF1 to a SHRINCS signer:
`funding_no_leaf_reuse` proves from `ledger_no_leaf_reuse` that a signer
whose counter is the ledger's height uses no one-time leaf of
`pq_funding_key` for two commitment signatures
([SHRINCS](../formal/chain/README.md#the-funding-signer-and-the-ledger)).
Every model takes leaves to be unbounded, so LF3 to LF10 have no formal model
yet.

- **LF1.** Leaf *n* of a node's `pq_funding_key` signs the peer's commitment
  number *n*, starting with commitment 0 during funding. There is no separate
  counter for commitments (turn protocol, section 2 and rule C4, an owner's
  ruling of 2026-12-07).
- **LF2.** A leaf MUST NOT sign two different messages. The turn protocol
  gives this from rule S2 (persist before the signature is released), from
  exact replay (rules E3, E4 and E8) and from rule E7. It assumes a completed
  write is never lost (open point 7).
- **LF3.** **The reserve.** The top *R* leaves of each `pq_funding_key`,
  indexes 2^*d* - *R* to 2^*d* - 1, are reserved for signatures that have no
  commitment number (an owner's ruling, 2026-12-11). There are two kinds: a
  closing signature, one leaf for each closing signature the node makes as
  closer or closee ([section 9](#9-cooperative-close)), and the node's
  signature on its own commitment when it broadcasts through `funding_hybrid`
  ([document 3, section 8](03-transactions-and-scripts.md#8-force-close-and-fee-bumping)).
  *R* is 1,024, one bottom subtree of the SHRINCS node cache. Provisional.
- **LF4.** Commitment numbers stop at 2^*d* - *R*: leaf *n* signs commitment
  *n* only for *n* below 2^*d* - *R*. The depth MUST leave at least one such
  leaf, so with *R* = 1,024 the depth is at least 11 (arithmetic).
- **LF5.** A node MUST use each reserved leaf at most once, under the same
  rule as S2: it persists which reserved leaf signs which message before it
  releases the signature, and a second request for the same message returns
  the stored signature. Which unused reserved leaf a node takes is its own
  choice. This needs a persisted record of the reserve, which is the one
  counter this design keeps.
- **LF6.** A balanced tree of depth 20 has 1,048,576 leaves and a signature
  of 854 bytes, and depth 16 has 65,536 leaves and a signature of 789 bytes
  (the formula of the [README](README.md#encodings), measured at both
  depths).
  BOLT 2's commitment numbers range to 2^48, which no tree covers.
- **LF7.** Past the last usable leaf, which is commitment number 2^*d* - *R* -
  1 for commitments and the last reserved leaf for the reserve, a channel may
  either splice to fresh funding keys or sign statelessly. Both are allowed
  (an owner's ruling, 2026-12-11). A stateless commitment signature past the
  last commitment leaf is one of the two cases in which rules C4 and MC3 do
  not name a leaf. How the nodes agree on a splice, and how a
  peer learns that signatures will be stateless, is not specified (open point
  4). In the reference code the signer refuses past the last leaf of the
  whole tree, knows no reserve, and the channel stalls.
- **LF8.** A node that has lost its counter, or may have, MUST sign statelessly
  with its own keys, and bears the cost: the 5,777-byte signature is its own,
  and the peer's signatures stay stateful (an owner's ruling, 2026-12-11).
  For `pq_funding_key` the counter is the node's record of which leaves it
  has released: the commitments it has signed (rule S2) and the reserve (rule
  LF5). This is the other case in which rules C4 and MC3 do not name a leaf:
  such a node signs a commitment statelessly and MUST NOT use leaf *n*. A
  stateless signature under `pq_funding_key` is valid to a base-layer verifier
  at any commitment number. The reference state machine never asks for one.
- **LF9.** After a splice to fresh funding keys a new tree starts at leaf 0
  while commitment numbers continue, so the mapping needs an offset or another
  rule (open point 4).
- **LF10.** A channel announcement has no commitment number and no reserved
  leaf is assigned to it here (open point 12).

Why a reused leaf is still costly with no pure SHRINCS leaf, argued in prose,
is in the design draft, ["Leaf reuse and the hybrid
leaf"](../design.md#leaf-reuse-and-the-hybrid-leaf). It does not relax LF2.

## 4. TLV types

The base is PR 1330's use of `open_channel`, `accept_channel`,
`funding_created`, `funding_signed`, `channel_ready`, `commitment_signed`,
`revoke_and_ack`, `channel_reestablish`, `shutdown`, `closing_complete` and
`closing_sig`. The update messages, `update_noop` and `yield` are in the turn
protocol.

A TLV type number belongs to one message's TLV stream. The table below holds
the types of every message but the three closing messages, and a number in it
means the same in each message that carries it, as PR 1330 arranges its own
types. `shutdown`, `closing_complete` and `closing_sig` number their own
streams, as they do in PR 1330, and are in [section
4.1](#41-the-closing-messages).

Every type number is a placeholder. Types 2, 4 and 22 are the simple taproot
channels BOLT's numbers for the same roles, kept with P-521 lengths. The
numbers from 40 up are free choices made here. All are provisional. The last
column names the field's codec in
[`Fields.lean`](../formal/chain/PqChain/Wire/Fields.lean); each satisfies the
round-trip and canonical-decoding laws (`instCodecField`), and the encodings
of its values are those of [`Prim.lean`](../formal/chain/PqChain/Wire/Prim.lean).
[Document 4](04-ptlcs.md) adds types 66 to 72.

| Type | Name | Data | Appears in | Lean |
|---:|---|---|---|---|
| 2 | `partial_signature_with_nonce` | `66*byte` partial signature, `134*byte` public nonce, for `funding_ecc` | `funding_created`, `funding_signed`, `commitment_signed` | `PartialSignatureWithNonce` |
| 4 | `next_local_nonce` | `134*byte` public nonce, for `funding_ecc` | `open_channel`, `accept_channel`, `channel_ready` | `NextLocalNonce` |
| 22 | `next_local_nonces` | a list of entries, each `32*byte` `funding_txid` and `134*byte` public nonce, for `funding_ecc` | `revoke_and_ack`, `channel_reestablish` | `NextLocalNonces` |
| 40 | `p521_channel_keys` | six `point521`, 67 bytes each: `funding_pubkey`, `revocation_basepoint`, `payment_basepoint`, `delayed_payment_basepoint`, `htlc_basepoint`, `first_per_commitment_point` | `open_channel`, `accept_channel` | `P521ChannelKeysTlv` |
| 42 | `pq_channel_keys` | four `48*byte` keys: `pq_funding_key`, `pq_revocation_key`, `pq_delayed_key`, `pq_payment_key`, then `byte` `pq_funding_depth` | `open_channel`, `accept_channel` | `PqChannelKeysTlv` |
| 44 | `per_commitment_hash` | `32*byte` | `open_channel`, `accept_channel` (first), `channel_ready`, `revoke_and_ack` (next) | `PerCommitmentHash` |
| 46 | `next_pq_htlc_key` | `48*byte` | `channel_ready`, `revoke_and_ack` | `NextPqHtlcKey` |
| 48 | `next_per_commitment_point521` | `point521` | `channel_ready`, `revoke_and_ack` | `NextPerCommitmentPoint521` |
| 50 | `pq_commitment_signature` | a SHRINCS signature, variable length, for `funding_hybrid` | `funding_created`, `funding_signed`, `commitment_signed` | `PqCommitmentSignature` |
| 52 | `pq_htlc_key` | `48*byte` | `commitment_signed` | `PqHtlcKey` |
| 54 | `p521_htlc_signatures` | `num*132*byte`, for the ECC two-key leaves | `commitment_signed` | `P521HtlcSignatures` |
| 56 | `pq_htlc_signatures` | a list of entries, each `u16` length and a SHRINCS signature | `commitment_signed` | `PqHtlcSignatures` |
| 58 | `hybrid_partial_signature_with_nonce` | as type 2, for `funding_hybrid` | `funding_created`, `funding_signed`, `commitment_signed` | `HybridPartialSignatureWithNonce` |
| 60 | `next_hybrid_nonce` | as type 4, for `funding_hybrid` | `open_channel`, `accept_channel`, `channel_ready` | `NextHybridNonce` |
| 62 | `next_hybrid_nonces` | as type 22, for `funding_hybrid` | `revoke_and_ack`, `channel_reestablish` | `NextHybridNonces` |
| 64 | `hybrid_p521_htlc_signatures` | `num*132*byte`, for the hybrid two-key leaves | `commitment_signed` | `HybridP521HtlcSignatures` |
| 74 | `turn_unfinished` | no bytes: a flag, present when set (turn protocol, rule E2) | `channel_reestablish` | `TurnUnfinished` |

BOLT 2's fixed fields that hold a secp256k1 point or signature have no meaning
in this channel type. Provisional: a sender sets each such field to zero bytes
and a receiver ignores it, as the simple taproot channels BOLT does with the
`signature` field. The fields are the six points of `open_channel` and
`accept_channel`, `second_per_commitment_point` of `channel_ready`,
`next_per_commitment_point` of `revoke_and_ack`, `signature` of
`funding_created`, `funding_signed` and `commitment_signed`, and
`my_current_per_commitment_point` of `channel_reestablish`. Whether the channel
type should define new messages instead is open (open point 10).

In the requirements below, "the ECC-leaf fields" are types 2, 4, 22 and 54 of
the table above, and in the closing messages type 8 of `shutdown` and types 5,
6, 7 and 22 of `closing_complete` and `closing_sig`: the signatures and nonces
that serve ECC leaves only. Every other field is needed while the channel
lives, including the P-521 keys and the hybrid-leaf MuSig2 fields. When ECC
leaves are disabled the ECC-leaf fields are absent ([document
3, section 9](03-transactions-and-scripts.md#9-ecc-leaves-enabled-and-disabled)).
The requirements are written for ECC leaves enabled. The turn protocol's
ECC-leaf signatures of `commitment_signed` are the ECC-leaf fields, and its
hybrid-leaf signatures are types 50, 52, 56, 58 and 64.

The TLV sets of `open_channel` and `accept_channel` (`OpenChannelTlvs`),
`funding_created` and `funding_signed` (`FundingCreatedTlvs`),
`channel_ready` (`ChannelReadyTlvs`), `commitment_signed`
(`CommitmentSignedTlvs`), `revoke_and_ack` (`RevokeAndAckTlvs`),
`channel_reestablish` (`ChannelReestablishTlvs`), `shutdown` (`ShutdownTlvs`),
`closing_complete` (`ClosingCompleteTlvs`) and `closing_sig`
(`ClosingSigTlvs`) are schemas in
[`Messages.lean`](../formal/chain/PqChain/Wire/Messages.lean), each carrying
its round-trip proof. Where this text is silent on the encoding, the choices
the Lean package made are listed in [its
README](../formal/chain/README.md#choices-where-the-spec-is-silent-or-ambiguous).

### 4.1 The closing messages

The types 5, 6, 7 and 8, and the 22 of `closing_sig`, are PR 1330's numbers
for the same roles, with P-521 lengths. The others are free choices made here:
each hybrid field is the number of its ECC-leaf field plus 40. All are
placeholders and provisional. A number here is read in its own message: type
22 is `next_closee_nonce` in `closing_sig` and `next_local_nonces` in
`revoke_and_ack`, and type 6 holds 200 bytes in `closing_complete` and 66 in
`closing_sig`.

`shutdown` carries the sender's closee nonces, one for each funding leaf:

| Type | Name | Data | Lean |
|---:|---|---|---|
| 8 | `shutdown_nonce` | `134*byte` public nonce, for `funding_ecc` | `ShutdownNonce` |
| 48 | `shutdown_hybrid_nonce` | `134*byte` public nonce, for `funding_hybrid` | `ShutdownHybridNonce` |

`closing_complete` and `closing_sig` name the closing transaction a signature
is for by the type that carries it, as PR 1330 does: `closer_no_closee`,
`no_closer_closee` and `closer_and_closee`, for a transaction with the
closer's output only, the closee's only, or both. In `closing_complete`, from
the closer:

| Type | Name | Data | Lean |
|---:|---|---|---|
| 5 | `closer_no_closee` | `66*byte` partial signature and `134*byte` closer nonce, for `funding_ecc` | `CloserSig 5` |
| 6 | `no_closer_closee` | as type 5 | `CloserSig 6` |
| 7 | `closer_and_closee` | as type 5 | `CloserSig 7` |
| 45 | `hybrid_closer_no_closee` | the hybrid set for the transaction of type 5: `66*byte` partial signature and `134*byte` closer nonce for `funding_hybrid`, then the closer's SHRINCS signature, which runs to the end of the value | `HybridCloserSigField 45` |
| 46 | `hybrid_no_closer_closee` | as type 45, for the transaction of type 6 | `HybridCloserSigField 46` |
| 47 | `hybrid_closer_and_closee` | as type 45, for the transaction of type 7 | `HybridCloserSigField 47` |

In `closing_sig`, from the closee:

| Type | Name | Data | Lean |
|---:|---|---|---|
| 5 | `closer_no_closee` | `66*byte` partial signature, for `funding_ecc` | `CloseeSig 5` |
| 6 | `no_closer_closee` | as type 5 | `CloseeSig 6` |
| 7 | `closer_and_closee` | as type 5 | `CloseeSig 7` |
| 22 | `next_closee_nonce` | `134*byte` public nonce, for `funding_ecc` | `NextCloseeNonce` |
| 45 | `hybrid_closer_no_closee` | the hybrid set for the transaction of type 5: `66*byte` partial signature for `funding_hybrid`, then the closee's SHRINCS signature, which runs to the end of the value | `HybridCloseeSigField 45` |
| 46 | `hybrid_no_closer_closee` | as type 45, for the transaction of type 6 | `HybridCloseeSigField 46` |
| 47 | `hybrid_closer_and_closee` | as type 45, for the transaction of type 7 | `HybridCloseeSigField 47` |
| 62 | `next_closee_hybrid_nonce` | `134*byte` public nonce, for `funding_hybrid` | `NextCloseeHybridNonce` |

A hybrid set is one value so that its MuSig2 part and its SHRINCS signature
cannot be sent apart. With an 854-byte SHRINCS signature the closer's set is
1,054 bytes and the closee's 920, and with a stateless one they are 5,977 and
5,843 (`HybridCloserSig.encode_length` and `HybridCloseeSig.encode_length` in
`Fields.lean`, with the sizes of the [README](README.md#encodings)). The
requirements are in [section 9](#9-cooperative-close).

## 5. Channel establishment

No formal model yet of the flow. The fields are those of section 4.

```mermaid
sequenceDiagram
    participant O as Opener
    participant A as Accepter
    O->>A: open_channel (keys, per_commitment_hash, next_local_nonce, next_hybrid_nonce)
    A->>O: accept_channel (the same fields)
    Note over O: build the funding output and A's commitment 0
    O->>A: funding_created (two partial signatures with nonces, pq_commitment_signature by leaf 0)
    Note over A: verify all three, build O's commitment 0
    A->>O: funding_signed (two partial signatures with nonces, pq_commitment_signature by leaf 0)
    Note over O: verify all three, broadcast the funding transaction
    O->>A: channel_ready (next point, hash, HTLC key and two nonces for commitment 1)
    A->>O: channel_ready (next point, hash, HTLC key and two nonces for commitment 1)
    Note over O,A: the node with the lesser node id holds the first turn (G1)
```

### 5.1 `open_channel` and `accept_channel`

Each carries `p521_channel_keys`, `pq_channel_keys`, `per_commitment_hash`,
`next_local_nonce` and `next_hybrid_nonce`.

The sender:

- **MO1.** MUST set `p521_channel_keys` to its six P-521 points and
  `pq_channel_keys` to its four fixed SHRINCS keys.
- **MO2.** MUST set `pq_funding_depth` to the depth of its `pq_funding_key`
  tree, which MUST be large enough to leave commitment leaves below the
  reserve (rule LF4).
- **MO3.** MUST set `per_commitment_hash` to the SHA-256 of the per-commitment
  secret of its commitment 0.
- **MO4.** MUST set `next_local_nonce` and `next_hybrid_nonce` to its two
  verification nonces for its commitment 0, each made with `NonceGen`, and the
  two MUST differ.
- **MO5.** MUST set `feerate_per_kw` to 0 and MUST NOT set the
  `announce_channel` bit unless the gossip of pq-lightning-gossip is in use
  (PR 1330 forbids the bit outright for its type. Provisional).
- **MO6.** MUST NOT set `max_accepted_htlcs` above 114, PR 1330's limit for
  version 3 transactions. One `commitment_signed` holds 70 HTLCs by the
  arithmetic of [appendix A](appendix-sizes.md#4-the-size-of-commitment_signed),
  so a lower limit follows from the message size if the message is not split,
  and the final value is not decided (open point 6).

The receiver MUST fail the channel if:

- **MO7.** any of the five fields is absent, a `point521` is not a valid P-521
  point, the two points of a nonce are not valid points, or a field has the
  wrong length.
- **MO8.** `feerate_per_kw` is not 0, or `max_accepted_htlcs` is greater than
  114.
- **MO9.** the two `funding_pubkey`s are equal, or the two `pq_funding_key`s
  are equal. (The libp521 draft's `KeyAgg` rejects duplicate keys. The second
  half is provisional, so that rule FO2's order is defined.)
- **MO10.** `pq_funding_depth` leaves no commitment leaf below the reserve
  (rule LF4).

A receiver MAY refuse a `pq_funding_depth` it considers too small or too large.
What depths a node must accept is not specified (open point 4). Of MO7 the Lean
codec checks only the lengths.

### 5.2 `funding_created` and `funding_signed`

Each carries `partial_signature_with_nonce`,
`hybrid_partial_signature_with_nonce` and `pq_commitment_signature`, for the
receiver's commitment 0.

The sender:

- **MF1.** MUST compute `P_agg` (rule FO1), the funding root (rule FO5) and
  the receiver's commitment 0.
- **MF2.** MUST, for each of the two funding leaves, make a fresh signing
  nonce, aggregate it with the receiver's verification nonce for that leaf
  using `NonceAgg`, and sign the receiver's commitment 0 with `Sign` for a
  spend of that leaf. The `funding_ecc` signature and its nonce go in
  `partial_signature_with_nonce`, and the `funding_hybrid` ones in
  `hybrid_partial_signature_with_nonce`.
- **MF3.** MUST sign the receiver's commitment 0 with leaf 0 of its
  `pq_funding_key`, for a spend of the leaf `funding_hybrid`, and send the
  signature in `pq_commitment_signature`.
- **MF4.** MUST persist what it signed before it sends the message, as rule S2
  of the turn protocol requires of every commitment signature. (The turn
  protocol's rules begin at height 0 after funding. Applying S2 to funding is
  provisional.)

The receiver:

- **MF5.** MUST fail the channel if any of the three fields is absent.
- **MF6.** MUST verify each partial signature with `PartialSigVerify`, against
  the aggregate of its own verification nonce for that leaf and the sender's
  signing nonce, and MUST verify `pq_commitment_signature` under the sender's
  `pq_funding_key`, all over its own commitment 0. If any fails it MUST fail
  the channel.
- **MF7.** The opener MUST NOT broadcast the funding transaction before MF6
  succeeds for `funding_signed`.

### 5.3 `channel_ready`

It carries `next_per_commitment_point521`, `per_commitment_hash`,
`next_pq_htlc_key`, `next_local_nonce` and `next_hybrid_nonce`, all for the
sender's commitment 1.

- **MR1.** The sender MUST set the five fields for its commitment 1: the
  per-commitment point, the SHA-256 of the per-commitment secret, its own HTLC
  key (rule KY10) and its two verification nonces.
- **MR2.** The receiver MUST fail the channel if a field is absent or
  malformed.

## 6. `commitment_signed`

It carries `partial_signature_with_nonce`,
`hybrid_partial_signature_with_nonce`, `pq_commitment_signature`,
`pq_htlc_key`, `p521_htlc_signatures`, `hybrid_p521_htlc_signatures` and
`pq_htlc_signatures`, for the receiver's commitment at its current height plus
one. When a node may send it is the turn protocol's rules C1 to C3, and what
each signature covers is [document 3, section
7](03-transactions-and-scripts.md#7-what-is-signed-on-each-update).

The message is a Lean codec with both laws
(`CommitmentSigned.instWholeCodecCommitmentSigned` in
[`CommitmentSigned.lean`](../formal/chain/PqChain/Wire/CommitmentSigned.lean)),
and the count in MC7 is the theorem `htlc_capacity` in
[`Sizes.lean`](../formal/chain/PqChain/Wire/Sizes.lean). MC6 and MC8 are the
turn protocol's ordering, with its models. No model checks a signature.

The sender:

- **MC1.** MUST set the fixed `signature` field to zero bytes and `num_htlcs`
  to 0. The HTLC signatures do not fit BOLT 2's 64-byte `htlc_signature`.
  Provisional.
- **MC2.** MUST sign the receiver's commitment with two MuSig2 partial
  signatures as in MF2, one for each funding leaf, each with the receiver's
  verification nonce for that leaf and height and a fresh signing nonce.
- **MC3.** MUST sign the receiver's commitment number *n* under its
  `pq_funding_key`, for a spend of `funding_hybrid`: with leaf *n* when the
  signature is stateful, and with no leaf when it is stateless, which rules
  LF7 and LF8 allow or require (turn protocol, rule C4).
- **MC4.** MUST generate the `pq_htlc_key` for this commitment (rules KY8 and
  KY9) and send its public key.
- **MC5.** MUST send, for each untrimmed HTLC of the receiver's commitment, in
  the order of the commitment's HTLC outputs, three signatures over the HTLC's
  second-level transaction: one P-521 signature by its `htlcpubkey` for the
  ECC two-key leaf in `p521_htlc_signatures`, one P-521 signature by the same
  key for the hybrid two-key leaf in `hybrid_p521_htlc_signatures`, and one
  SHRINCS signature by this commitment's `pq_htlc_key` for the hybrid leaf in
  `pq_htlc_signatures`. Each uses `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`,
  which for the SHRINCS signature rests on the assumption of rule BL6 that
  the base layer gives it that flag. The *i*-th SHRINCS signature MUST use
  leaf *i*.
- **MC6.** MUST persist per rule S2 before it sends the message (turn
  protocol, rule C5).
- **MC7.** MUST keep the message within 65,535 bytes. One message holds 70
  HTLCs with stateful HTLC signatures ([appendix
  A](appendix-sizes.md#4-the-size-of-commitment_signed), arithmetic). Whether
  the limit on HTLCs is lowered or the message is split is not decided (open
  point 6).
- **MC8.** When it retransmits a `commitment_signed`, MUST send the bytes it
  sent before (turn protocol, rules C4, E3 and E4). It MUST NOT sign again
  with a new signing nonce. This departs from the simple taproot channels
  BOLT, which signs again after a reconnection. For it to work the receiver's
  verification nonces for that height must not change across the reconnection
  (rule KY13). Provisional: this is the flow proposed on the
  [chansig page](../wiki/implementation/chansig.md) and not yet ruled on (open
  point 3).

The receiver:

- **MC9.** MUST fail the channel if a field is absent, if the three signature
  lists do not each have one entry for each untrimmed HTLC of the commitment it
  computes, or if `pq_htlc_key` is not 48 bytes.
- **MC10.** MUST verify as [document 3, section
  7](03-transactions-and-scripts.md#7-what-is-signed-on-each-update) says,
  which is rule C7 of the turn protocol stated over these fields. If any
  check fails it MUST fail the channel and MUST NOT revoke.

## 7. `revoke_and_ack`

No formal model yet of the secret check (MV3). The message carries BOLT 2's
`per_commitment_secret` for the commitment it revokes, and
`next_per_commitment_point521`, `per_commitment_hash`, `next_pq_htlc_key`,
`next_local_nonces` and `next_hybrid_nonces` for the sender's next commitment
that the peer has no values for: when it revokes commitment *k*, the values
are for commitment *k* + 2, as BOLT 2 does with `next_per_commitment_point`
(recalled, not re-read). When a node sends it is the turn protocol's rules R1
to R3.

The sender:

- **MV1.** MUST set `per_commitment_secret` as in BOLT 2.
- **MV2.** MUST set the five next-commitment fields. Each nonce list has one
  entry for each active funding transaction, which without splicing is one
  entry (PR 1330's form).

The receiver:

- **MV3.** MUST check that `SHA256(per_commitment_secret)` equals the
  `per_commitment_hash` it held for the revoked commitment, and that the secret
  generates the per-commitment point it held, as in BOLT 2. If either check
  fails it MUST fail the channel.
- **MV4.** MUST fail the channel if a next-commitment field is absent or
  malformed.

## 8. `channel_reestablish`

It carries BOLT 2's two counters, `next_local_nonces`, `next_hybrid_nonces`
and, when the sender's turn is unfinished, the turn protocol's
`turn_unfinished` (rule E2), a TLV of type 74 with no value. What the counters
and the flag mean, and what each node retransmits, is the turn protocol's
section 7, with its models.

- **ME1.** The sender MUST set the two nonce lists to its verification nonces
  for the commitment numbered `next_commitment_number`, and they MUST be the
  nonces it sent for that commitment before (rules KY13 and MC8). Provisional.
- **ME2.** The receiver MUST fail the channel if a nonce list is absent or
  malformed, or if `turn_unfinished` is present with a value that is not
  empty.
- **ME3.** What is retransmitted, and by whom, is the turn protocol's table of
  rules E3 to E7. A retransmitted `revoke_and_ack` or `commitment_signed` is
  the original message.

Data loss recovery, BOLT 2's `your_last_per_commitment_secret` and
`my_current_per_commitment_point`, is not specified (turn protocol, section 11,
and open point 8).

## 9. Cooperative close

No formal model yet of the flow. The base is PR 1330's use of `shutdown`,
`closing_complete` and `closing_sig`, the simplified close with RBF. The
fields are those of [section 4.1](#41-the-closing-messages), and their TLV
sets are Lean schemas (`ShutdownTlvs`, `ClosingCompleteTlvs`,
`ClosingSigTlvs`), which check lengths and nothing else.

- **CL1.** While ECC leaves are enabled, a closing transaction spends the
  funding output through `funding_ecc` with one MuSig2 signature. The messages
  are PR 1330's with P-521 sizes: `shutdown` carries `shutdown_nonce`, 134
  bytes, in type 8. `closing_complete` carries a partial signature with the
  closer's nonce, 200 bytes, in PR 1330's TLV types 5, 6 and 7, one for each
  closing transaction the closer signs. `closing_sig` carries a 66-byte
  partial signature in the same types and `next_closee_nonce`, 134 bytes, in
  type 22. The nonce rotation is PR 1330's: the closee's nonce for the first
  closing transaction is its `shutdown_nonce`, and for each later one the
  `next_closee_nonce` of its previous `closing_sig`. The lengths are
  arithmetic from the libp521 draft's sizes.
- **CL2.** While ECC leaves are enabled, the nodes also exchange the
  hybrid-leaf signatures for every closing transaction they sign (an owner's
  ruling, 2026-12-11: the signatures are exchanged on close as on an update,
  and kept off chain unless they are needed). Beside each ECC-leaf partial
  signature it sends, in `closing_complete` or `closing_sig`, a node sends
  the hybrid set for the same closing transaction: a second MuSig2 partial
  signature made for the leaf `funding_hybrid`, with its own nonces, and a
  SHRINCS signature of its `pq_funding_key`. The set travels in type 45, 46
  or 47, the type of the ECC-leaf signature plus 40. The second session has
  a second nonce wherever CL1 carries one: `shutdown_hybrid_nonce` in
  `shutdown`, the closer's nonce inside its hybrid set, and
  `next_closee_hybrid_nonce` in `closing_sig`, rotated as in CL1. A node
  MUST send both for a transaction or neither, and a receiver MUST NOT
  accept a closing signature for one leaf without the other for the same
  transaction, as rule MD1 requires of an update. The type numbers and the
  layout of the set are provisional. The nodes expect to publish the closing
  transaction through `funding_ecc`.
- **CL3.** When ECC leaves are disabled, a closing transaction spends the
  funding output through `funding_hybrid`. The nodes send the hybrid-leaf
  fields of CL2 under the same type numbers and no longer send the ECC-leaf
  fields: type 8 of `shutdown`, and types 5, 6, 7 and 22 of the two closing
  messages.
- **CL4.** Each SHRINCS closing signature uses one reserved leaf (rules LF3
  and LF5), whether the node signs as closer or as closee, for each
  transaction and each fee it signs, and whether or not ECC leaves are
  enabled. Every cooperative close therefore spends reserved leaves, which
  is why the cap of CL6 is needed from the first close.
- **CL5.** A node that has lost its counter signs its closing signatures
  statelessly, 5,777 bytes each, and as closer it pays the fee for its own
  larger witness. The peer's signatures stay stateful (an owner's ruling,
  2026-12-11). Who pays when the node that lost state is the closee, whose
  signature sits in a transaction the closer pays for, is not specified (open
  point 11).
- **CL6.** A node needs a cap on the closing signatures it makes in one close,
  so that a peer cannot spend its reserve with fee bumps (an owner's ruling,
  2026-12-11). The value of the cap, and what a node does when it is reached,
  is open (open point 11).
- **CL7.** The forms a closing output script may take are not specified.

## 10. Rule map

Few rules of this document are implemented. The Go package `pqwire` encodes
and decodes the TLVs of the nine messages, tested against vectors from the
Lean decoders; no Go code sends or receives a message.
The map says where each group of rules comes from and which turn-protocol rules
and packages it touches. "Rulings" means the owner's rulings of 2026-12-11.

| Rules | Design draft section, or rulings | Turn protocol | Code today | Formal |
|---|---|---|---|---|
| FB1, FB2 | "Moving existing channels", "Signature modes", rulings | none | `chansig` has no modes and signs both leaves on every update | none |
| KY1, KY2 | "Keys", P-521 column | none | none | Lean `PqChain.Ecc`, with the hash to a scalar as a parameter: `derivePriv_spec`, `revocation_of_secret`, `revocation_signs`, `generate_derive`, BOLT 3's shachain vectors |
| KY3 to KY7 | "Keys", SHRINCS column and "The revocation hash", rulings | C4 for KY4 | `pqsig` for KY4 | as LF1 for KY4, and Lean `funding_no_leaf_reuse` for KY4's signer; Lean `commitKeys_fixed` for KY3; KY3 to KY5 generated by `LayoutKey.generate` in `PqChain.Shrincs.Keys`, with the seeds and layouts as named parameters: `fixed_no_leaf_reuse`, `lost_stateless` for KY5 |
| KY8 to KY11 | "Keys", "The HTLC keys are fresh for each commitment", rulings | section 11 lists it as not specified | none | Lean `PqChain.Shrincs.Keys`, with KY9's hash and the derivations of KY9 and KY10 as named parameters and their collision freedom as named hypotheses: `signer_leaves`, `signerKey_of_hash`, `signer_no_leaf_reuse` (KY8, KY9), `own_unique`, `owner_leaves`, `owner_no_leaf_reuse` (KY10), `commitKeysOf_keys` (KY11); `one_leaf_stateless` shows KY8's "exactly one leaf" cannot hold for one HTLC output |
| KY12, KY13 | "The update protocol" (nonces), variants section | C4, E3, E4 | `chansig`: verification nonces derived from a seed, the height and the leaf; signing nonces derived as BIP 327's deterministic signing, which departs from KY13 as worded | Lean `PqChain.Ecc.MuSig` over libp521's session functions, one node, not model checked: `signOnce_twice`, `runSign_once`, `verificationState_message`, `verification_pair_stable`; the seed derivation is a parameter |
| LF1 to LF10 | "The funding key's budget", rulings | section 2, C4, S2, E7, P4, P5 | `pqsig`, which has no reserve | LF1, LF2: TLA+ and P `NoLeafReuse`, Lean `no_leaf_reuse_record`, `ledger_no_leaf_reuse`, and for a SHRINCS signer whose counter is the ledger's height `funding_no_leaf_reuse` |
| MO1 to MO10, MR1, MR2 | "Keys", "Message size bounds the HTLC count" | G1 | none | field lengths: `OpenChannelTlvs`, `ChannelReadyTlvs` |
| MF1 to MF7 | "The funding output" | S2, and leaf 0 of section 2 | `chansig`, `pqsig` sign a digest | field lengths: `FundingCreatedTlvs` |
| MC1 to MC10 | "What is signed on each update" | C1 to C8, S2, E3, E4 | `chansig` (two partial signatures and a SHRINCS signature over messages the caller supplies), `pqsig`, `chanfsm.Seal` | encoding and size: `CommitmentSigned.encode_length`, `htlc_capacity`; order: the turn protocol's models |
| MV1 to MV4 | "Keys", "The revocation hash" | R1 to R3 | none | field lengths: `RevokeAndAckTlvs` |
| ME1 to ME3 | "The update protocol" | E2 to E8 | `ledger`, `chanfsm` for the counters and `turn_unfinished` | counters and the flag: the turn protocol's models; nonce lists and the flag's bytes: `ChannelReestablishTlvs` |
| CL1 to CL7 | "When ECC leaves are disabled", rulings | section 11 lists shutdown as not specified | none | field lengths: `ShutdownTlvs`, `ClosingCompleteTlvs`, `ClosingSigTlvs` |
