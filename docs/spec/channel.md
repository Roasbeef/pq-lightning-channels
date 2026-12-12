# The channel: keys, outputs, transactions and messages

Status: draft, 2026-12-11, revised the same day for the owner's rulings of
2026-12-11, and on 2026-12-12 to add PTLCs (section 19). This is the normative description of the channel type itself: its
keys, its funding output, its commitment and HTLC transactions, the witnesses
that spend them, and the fields the channel messages carry. It is a
transcription of [docs/design.md](../design.md) into BOLT form, laid out like
the simple taproot channels extension BOLT. Where the design draft or an
owner's ruling decides, this text states the decision as a requirement. Where
both are silent and a concrete value is needed, this text picks the form
nearest to BOLTs pull request 1330 or the simple taproot channels BOLT and
marks it **provisional**; [section 16](#16-provisional-choices) lists every such
choice. Where a question is not settled, [section 17](#17-open-points) lists it.

How the two nodes take turns, what they persist and how they reconnect is the
subject of [the turn protocol](turn-protocol.md). This document does not
restate those rules. It cites them by identifier (C1, C7, S2 and so on).

No code in this repository builds a transaction, a script or a tree, so nothing
here has been built, run or tested. The packages `pqsig` and `chansig` sign and
verify a 32-byte digest and nothing more, and `chansig` still has the three
modes of the earlier design ([section 15](#15-ecc-leaves-enabled-and-disabled)).
Nothing here is a security proof, and nothing about this channel type's
security is proven. The base layer this channel type needs is a proposal with
no BIP text, so every script, leaf version, hash and witness in this document
is an assumption about that proposal.

The key words MUST, MUST NOT, SHOULD, SHOULD NOT and MAY are to be read as in
RFC 2119.

## 1. Sources

| Source | What was read, and when |
|---|---|
| [docs/design.md](../design.md) | In full, 2026-12-11. The source of every decision transcribed here that is not a ruling below. |
| The owner's rulings of 2026-12-11 | Seven rulings and their consequences, recorded in [the raw pointer](../raw/2026-12-11-owner-rulings.md): no pure SHRINCS leaf, a two-leaf funding tree, both sets of signatures on every update, only ECC leaves expected to be disabled, a reserve of funding-key leaves, two ways past the last leaf, and stateless signing after lost state. Cited below as "an owner's ruling, 2026-12-11". |
| [The turn protocol](turn-protocol.md) | In full, 2026-12-11. |
| [Open questions](../wiki/open-questions.md), the concept pages, the [chansig page](../wiki/implementation/chansig.md), [`pqsig/README.md`](../../pqsig/README.md), [`chansig/README.md`](../../chansig/README.md) | The open questions, funding tree, signature modes, commitment number, reconnection and chansig pages in full. The two READMEs for their encodings, sizes and the MuSig2 section, not their test lists. 2026-12-11. |
| [BOLTs PR 1330](https://github.com/lightning/bolts/pull/1330), zero-fee taproot channels on version 3 transactions | The saved diff of `bolt-simple-taproot.md`, lines 1 to 1696 of 2464, read 2026-12-11: everything up to the JSON test vectors. The test vectors were not read. The diff holds the whole extension BOLT with the version 3 forms added, and it is the base that this document changes. |
| [BOLTs PR 995](https://github.com/lightning/bolts/pull/995), simple taproot channels, merged | Fetched with `gh pr diff 995` on 2026-12-11 (head `c25dc05`). Its heading list was read, and its added lines were compared with PR 1330's diff using `diff`: the two differ where PR 1330 adds the version 3 forms, their feature bits and a test vector file, and in one reworded sentence. Its text was otherwise read through PR 1330's diff. |
| libp521 drafts, `docs/wiki/specs/schnorr.md` and `musig2.md` | At commit `7dc20ce`, 2026-12-11: the abstracts, the algorithm names, the key and size statements. Not the algorithms or the Lean text. Both drafts call themselves experimental and unreviewed. |
| The owner's rulings of 2026-12-12 | Two rulings on PTLCs: they are an option while ECC leaves are enabled, with a point lock in both kinds of leaf that is only as strong as P-521, and the ledger records the kind of lock of each entry. Cited in section 19. |
| BIP 431, BOLTs PR 1228, BOLT 2, BOLT 3, BIP 341, BIP 342 | Not read for this document. Statements about them are taken from the design draft, which itself recalls BIP 431 without re-reading it, from PR 1330's text, or from recall, and each is marked where it appears. |

BOLT text is CC-BY 4.0. Script fragments that come from PR 1330 are attributed
to it where they appear.

Sizes are copied from the design draft, the READMEs or the libp521 drafts.
Where this document computes a size, it says the figure is arithmetic.

## 2. Design overview

The channel is PR 1330's channel moved onto an output type that commits to a
Merkle root of scripts and has no key path (design draft, "Design in one
paragraph").

Every output of the channel, except the anchor, is a script tree with two
kinds of leaf. An **ECC leaf** is PR 1330's script with P-521 keys. A **hybrid
leaf** is the same condition with each key check followed by a SHRINCS key
check, so each signer gives a P-521 signature and a SHRINCS signature. There is
no leaf that a SHRINCS signature spends alone (an owner's ruling, 2026-12-11).
The reason given with the ruling: a hybrid leaf is secure if either scheme is,
so a pure SHRINCS leaf beside it only lowers the bar, and a hybrid leaf beside
a pure SHRINCS leaf is never the rational spend. That is an argument in prose
and not a proof.

Since there is no key path, everything PR 1330 puts in an internal key or
spends by key path becomes a leaf: the MuSig2 funding key, the revocation key
of `to_local` and of the HTLC outputs, and the `to_remote` key.

The funding output has two leaves: a MuSig2 key over P-521, and a hybrid leaf
that needs the MuSig2 signature and a SHRINCS signature from each node. On
every update each node sends the signatures for both kinds of leaf. The nodes
expect to publish only the ECC-leaf signatures, and publish the hybrid ones if
they must (an owner's ruling, 2026-12-11).

SHRINCS keys cannot be tweaked, so the SHRINCS side of a hybrid leaf differs
from its P-521 side in three ways. Revocation also checks a hash: the hybrid
revocation leaf checks the per-commitment secret against its SHA-256 and a
signature of a fixed SHRINCS key. The SHRINCS HTLC keys are fresh for each
commitment. The other SHRINCS keys are fixed for the life of the funding
output.

Commitment and HTLC transactions are version 3 and pay no fee. One
pay-to-anchor output carries the fee by a child transaction. There is no
`update_fee` (turn protocol, rule G3). Updates take turns, and the commitment
number is the leaf index of the stateful SHRINCS funding key (turn protocol,
rule C4), with the top leaves of the tree held in reserve for signatures that
have no commitment number.

A channel may also carry PTLCs, whose lock is a P-521 point held by an
adaptor signature. They are an option for as long as ECC leaves are enabled,
and are not post-quantum ([section 19](#19-point-time-locked-contracts)).

```mermaid
flowchart LR
    F["Funding output<br/>2 leaves"]
    C["Commitment transaction<br/>version 3, zero fee"]
    TL["to_local<br/>4 leaves"]
    TR["to_remote<br/>2 leaves"]
    A["Anchor<br/>pay-to-anchor"]
    H["HTLC output<br/>6 leaves"]
    S["HTLC-timeout or HTLC-success<br/>version 3, zero fee"]
    O["Second-level output<br/>4 leaves"]
    F --> C
    C --> TL
    C --> TR
    C --> A
    C --> H
    H --> S
    S --> O
```

## 3. Feature bits and channel type

Every value in this section is a placeholder. The design draft says only that
the channel type needs a feature bit and that the number, and whether it
depends on bits 82 and 83 of PR 1330, is for the BOLT issue (open point 17.9).

| Bits | Name | Description | Context | Dependencies |
|---|---|---|---|---|
| TBD | `option_pq_channels` (placeholder name) | Node supports the channel type of this document | IN | `option_channel_type`, `option_simple_close`, and the turn protocol of [turn-protocol.md](turn-protocol.md) (the dependencies other than the turn protocol are those PR 1330 gives its own bit, provisional here) |

- **FB1.** A channel of this type MUST be opened with explicit channel type
  negotiation, as PR 1330 requires of its type.
- **FB2.** There is one channel type. It does not name a signature mode. A
  channel is in one of two states, ECC leaves enabled or ECC leaves disabled,
  and the state follows the base layer ([section
  15](#15-ecc-leaves-enabled-and-disabled)).

Throughout this document the channel type is assumed negotiated, and unless a
sentence says otherwise ECC leaves are enabled.

## 4. Preliminaries

### 4.1 The base-layer output

The base layer is the proposal of Delving topic 3338: a new output type that
commits to the root of a Merkle tree of scripts, with no key path, whose leaves
come in two versions. In an ECC leaf a signature is a P-521 signature. In a PQC
leaf a signature is SHRINCS, or a hybrid of SHRINCS and P-521. There is no
secp256k1 in the new output type. ECC leaves may be disabled by a later soft
fork. (All from the design draft, "What the base layer gives us".)

The proposal has no BIP text. The rest of this section defines the forms this
document assumes, so that the scripts and witnesses below are concrete. They
are assumptions, every one is provisional, and all of them change when the base
layer is specified (open point 17.1). This is said once here and applies to
every script, hash and witness in the document.

- **BL1.** An output's script is `<pq_version> <merkle_root>`, where
  `pq_version` is the witness version the base layer assigns and `merkle_root`
  is 32 bytes. The script is then 34 bytes, the size the design draft assumes
  for a 32-byte witness program.
- **BL2.** A leaf is a pair (`leaf_version`, `leaf_script`). There are two
  leaf versions, written `ecc_leaf_version` and `pqc_leaf_version`, each one
  byte, values not assigned. This document's ECC leaves have the first and its
  hybrid leaves have the second.
- **BL3.** In a leaf of either version, script evaluation is BIP 342's, with
  the opcodes used below: `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`,
  `OP_CHECKSEQUENCEVERIFY`, `OP_CHECKLOCKTIMEVERIFY`, `OP_SHA256`, `OP_SIZE`,
  `OP_EQUAL` and `OP_EQUALVERIFY`.
- **BL4.** In an ECC leaf, `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` check a P-521
  Schnorr signature against a P-521 key.
- **BL5.** In a PQC leaf, the same opcodes check a SHRINCS signature when the
  key is a 48-byte SHRINCS key, stateful or stateless (a verifier accepts
  either, design draft), and check a P-521 Schnorr signature when the key is a
  P-521 key. Every hybrid leaf in this document depends on this: it assumes a
  PQC leaf can check a P-521 key and a SHRINCS key with separate checks. The
  proposal describes a hybrid as a kind of signature in a PQC leaf, not as
  separate checks. If the base layer instead gives its own hybrid key type,
  each pair of checks below becomes one check of that key (open point 17.2).
- **BL6.** A signature signs the base layer's signature hash of the spending
  transaction for the input and the leaf being spent. The base layer is assumed
  to extend the signature message with the leaf hash for a script spend, as BIP
  342 does to BIP 341's message (recalled, not re-read). So a signature made
  for one leaf is not valid in another, and the P-521 signature in an ECC leaf
  and the one in a hybrid leaf are over different messages, even for the same
  key and the same transaction. The sighash flags of PR 1330 are assumed to
  exist for both leaf versions. The design draft lists the sighash flags for
  SHRINCS signatures as unknown.
- **BL7.** Only the ECC leaf version is expected to be disabled. A P-521
  signature checked inside a PQC leaf is assumed to stay valid after that (an
  owner's ruling, 2026-12-11, stated as an assumption about the base layer).

### 4.2 Leaf and branch hashing

These are BIP 341's forms as the simple taproot channels BOLT states them, with
the leaf versions of BL2. Provisional.

```text
tagged_hash(tag, msg) = SHA256(SHA256(tag) || SHA256(tag) || msg)
leaf_hash(v, script)  = tagged_hash("TapLeaf", v || compact_size(script) || script)
branch(a, b)          = tagged_hash("TapBranch", min(a, b) || max(a, b))
```

`compact_size` is the variable-length integer of the Bitcoin P2P protocol, and
`min` and `max` compare the two 32-byte hashes as byte strings. A branch sorts
its children, so a tree is fixed by which leaves share a branch, not by a left
or right position. Below, `ecc(script)` means `leaf_hash(ecc_leaf_version,
script)` and `pqc(script)` means `leaf_hash(pqc_leaf_version, script)`.

### 4.3 Spending an output

- **BL8.** The witness of a spend is the items the leaf script consumes, then
  the leaf script, then the proof:

  ```text
  <item 1> ... <item n> <leaf_script> <proof>
  proof = leaf_version || sibling_hash_1 || ... || sibling_hash_k
  ```

  The proof is one byte of leaf version and 32 bytes for each level between
  the leaf and the root. There is no internal key and no parity bit. This is
  the form the design draft's size tables assume.

A node that must be able to spend an output unilaterally MUST keep the proof
for each leaf it may use, or what it needs to rebuild it.

### 4.4 Signature schemes and encodings

**SHRINCS.** A public key is 48 bytes. A stateful signature needs a leaf index
that never repeats. With a balanced tree of depth *d* its size is about
533 + 16*d* bytes (design draft, arithmetic), and `pqsig` measured 854 bytes at
depth 20. A stateless signature is 5,777 bytes and needs no state. A key cannot
be tweaked and signatures do not aggregate. (Design draft, from the SHRINCS
specification, of which the algorithms and the state-management section were
not read.)

**P-521 Schnorr.** The libp521 draft gives a 66-byte x-only public key and a
132-byte signature. This document uses that encoding: a P-521 key in a script
is the 66-byte x coordinate, and a P-521 point on the wire is the 67-byte
compressed form (one parity byte, then the x coordinate), written `point521`.
Provisional: the base-layer proposal has not fixed an encoding.

**MuSig2 over P-521.** The libp521 draft gives a 67-byte individual public key,
a 66-byte aggregate x-only key, a 134-byte public nonce pair, a 66-byte partial
signature and a 132-byte final signature that verifies as an ordinary P-521
Schnorr signature. Its algorithms carry BIP 327's names: `KeySort`, `KeyAgg`,
`NonceGen`, `NonceAgg`, `Sign`, `PartialSigVerify` and `PartialSigAgg`. The
draft omits key tweaks, which this channel type does not need, since the
aggregate key sits in a leaf and is not tweaked. The draft is experimental and
unreviewed, and makes no claim that the BIP 327 security argument carries over.
This channel type depends on that work for its whole life, since the hybrid
funding leaf holds the MuSig2 key (open point 17.3).

A partial signature with its signing nonce is the type
`partial_signature_with_nonce`: the 66-byte partial signature, then the
134-byte public nonce, 200 bytes (arithmetic from the draft's sizes).

**Tweak derivation.** The per-commitment P-521 keys are derived as in BOLT 3,
on P-521. The derivations need a hash to a 521-bit scalar, which no document
specifies (open point 17.3). A derived key enters a script as its 66-byte x
coordinate.

### 4.5 Nonces

The terms are the simple taproot channels BOLT's. A node's *verification
nonce* for its own commitment *k* is sent ahead of time, and the peer uses it
to sign commitment *k*. A node's *signing nonce* is made when it signs the
peer's commitment and travels with the partial signature. A node completes its
own commitment's signature, with the secret half of its verification nonce,
only to broadcast.

A commitment is signed for two funding leaves, and by rule BL6 the two
signatures are over different messages. So each commitment has two MuSig2
sessions, one for `funding_ecc` and one for `funding_hybrid`, each with its own
verification nonce and its own signing nonce. Under the turn protocol one
commitment is in flight at a time, so that is two verification nonces each way
per turn.

## 5. Keys

Each node has two sets of channel keys (design draft, "Keys").

| Purpose | P-521 | SHRINCS |
|---|---|---|
| Funding | `funding_pubkey`, in the MuSig2 key | `pq_funding_key`, fixed until the next splice |
| Revocation | `revocation_basepoint`, tweaked per commitment | `pq_revocation_key`, fixed, with a hash check |
| Delayed payment | `delayed_payment_basepoint`, tweaked | `pq_delayed_key`, fixed |
| HTLC | `htlc_basepoint`, tweaked | `pq_htlc_key`, fresh for each commitment |
| Payment (`to_remote`, and the remote node's direct HTLC spends) | `payment_basepoint`, static | `pq_payment_key`, fixed |

The P-521 keys appear in ECC leaves and in hybrid leaves. The SHRINCS keys
appear only in hybrid leaves.

### 5.1 The P-521 keys

- **KY1.** The P-521 keys are PR 1330's key set on P-521. For a commitment with
  per-commitment point `per_commitment_point`, the keys `local_delayedpubkey`,
  `local_htlcpubkey`, `remote_htlcpubkey` and `revocation_pubkey` are derived
  as BOLT 3 derives them, with the hash to a scalar of section 4.4.
  `remotepubkey` is the remote node's `payment_basepoint`, untweaked. A hybrid
  leaf uses the same tweaked keys as the ECC leaf for the same condition.
- **KY2.** The per-commitment secret and its shachain are BOLT 3's, unchanged.
  The per-commitment point is the secret, read as a scalar, times the P-521
  generator. How a 32-byte secret becomes a P-521 scalar is part of the
  unspecified derivation (open point 17.3). Provisional.

### 5.2 The SHRINCS keys

- **KY3.** `pq_funding_key`, `pq_revocation_key`, `pq_delayed_key` and
  `pq_payment_key` are sent once, when the channel opens, and MUST NOT change
  while the funding output is unspent.
- **KY4.** `pq_funding_key` is a stateful SHRINCS key. Leaf *n* signs the
  peer's commitment number *n*, and the top leaves are a reserve ([section
  12](#12-the-commitment-number-as-the-leaf-index)).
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
  ([section 10](#10-messages)). Provisional.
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
  tree large enough for `max_accepted_htlcs` in each direction. That is safe
  on the same argument as rule LF2: a node accepts one commitment for each of
  its own commitment numbers (turn protocol, rule C7).
- **KY11.** **The remote node's direct spends** of an HTLC output, the success
  path of an offered HTLC and the timeout path of a received HTLC, are signed
  in the hybrid leaf by the remote node's fixed `pq_payment_key`, under rule
  KY5, and not by a per-commitment key. Provisional.

### 5.3 Nonces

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

## 6. The funding output

The funding tree has exactly two leaves, both at depth 1 (an owner's ruling,
2026-12-11, which replaces the three-leaf tree of the ruling of 2026-12-07:
the leaf that two SHRINCS signatures spent alone is gone).

```mermaid
flowchart TD
    root["Funding output: merkle_root"]
    ecc["funding_ecc, ECC leaf<br/>P_agg OP_CHECKSIG"]
    hyb["funding_hybrid, hybrid leaf<br/>P_agg OP_CHECKSIGVERIFY<br/>pq_funding_1 OP_CHECKSIGVERIFY<br/>pq_funding_2 OP_CHECKSIG"]
    root --> ecc
    root --> hyb
```

- **FO1.** `P_agg` is the 66-byte aggregate key
  `KeyAgg(KeySort(funding_pubkey_a, funding_pubkey_b))` of the two nodes'
  P-521 `funding_pubkey`s, untweaked. Both leaves hold the same `P_agg`.
- **FO2.** `pq_funding_1` and `pq_funding_2` are the two nodes'
  `pq_funding_key`s, ordered as byte strings, lesser first. Provisional: BOLT 3
  orders the two funding keys of its script the same way.
- **FO3.** The two leaf scripts are:

  ```text
  funding_ecc:
      <P_agg> OP_CHECKSIG

  funding_hybrid:
      <P_agg> OP_CHECKSIGVERIFY
      <pq_funding_1> OP_CHECKSIGVERIFY
      <pq_funding_2> OP_CHECKSIG
  ```

- **FO4.** `funding_ecc` is an ECC leaf. `funding_hybrid` is a PQC leaf, under
  assumption BL5.
- **FO5.** The root is

  ```text
  funding_root = branch(ecc(funding_ecc), pqc(funding_hybrid))
  ```

  The tree has no other leaf, so the root follows from the four funding keys
  alone. pq-lightning-gossip's funding-key proof recomputes the root from those
  keys, and it is stated against the earlier three-leaf tree, so it needs
  revising (open point 17.13).
- **FO6.** The funding output script is `<pq_version> <funding_root>`.

## 7. Commitment transaction

In this section and the next two, *local* is the node that owns the commitment
and may broadcast it, and *remote* is the node that signs it, as in BOLT 3.

- **CT1.** The commitment transaction is version 3 and pays zero fee (design
  draft, from PR 1330).
- **CT2.** It has one input, the funding output. Its locktime and the input's
  sequence encode the obscured commitment number as in BOLT 3. Provisional: the
  obscuring factor is BOLT 3's hash over the two `payment_basepoint`s, taken
  over their 67-byte encodings.
- **CT3.** Its outputs are `to_local`, `to_remote`, one output for each
  untrimmed HTLC, and the anchor, each present under BOLT 3's and PR 1330's
  conditions and ordered as BOLT 3 orders them.
- **CT4.** An HTLC is trimmed when its amount is below the owner's
  `dust_limit_satoshis`. HTLC transactions pay no fee, so the fee rate plays no
  part (PR 1330's text on trimming). The dust limit of the new output type is
  not known (open point 17.1).
- **CT5.** There is no `update_fee`, and `feerate_per_kw` is 0 (turn protocol,
  rule G3, and PR 1330).

Every tree below has the same shape. The ECC leaves form one subtree, the
hybrid leaves form another, and the root is the branch of the two:

```text
root = branch(ecc_half, hybrid_half)
```

The grouping is provisional. Every tree with a revocation leaf differs from
one commitment to the next, through `per_commitment_hash` and the tweaked
P-521 keys. `to_remote` is the same in every commitment, on purpose, so that a
node that lost its state can find its output.

### 7.1 `to_local`

| Leaf | Kind | Script |
|---|---|---|
| `to_local_delay_ecc` | ECC | `<local_delayedpubkey> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| `to_local_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `to_local_delay_hybrid` | hybrid | `<local_delayedpubkey> OP_CHECKSIGVERIFY <local_pq_delayed_key> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| `to_local_revoke_hybrid` | hybrid | `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **CT6.** The root is

  ```text
  to_local_root = branch(
      branch(ecc(to_local_delay_ecc), ecc(to_local_revoke_ecc)),
      branch(pqc(to_local_delay_hybrid), pqc(to_local_revoke_hybrid)))
  ```

  All four leaves are at depth 2.

```mermaid
flowchart TD
    root["to_local: merkle_root"]
    e["ECC half"]
    p["hybrid half"]
    de["delay, ECC<br/>local_delayedpubkey, to_self_delay"]
    re["revocation, ECC<br/>revocation_pubkey"]
    dp["delay, hybrid<br/>local_delayedpubkey, local pq_delayed_key, to_self_delay"]
    rp["revocation, hybrid<br/>revocation_pubkey, per_commitment_hash, remote pq_revocation_key"]
    root --> e
    root --> p
    e --> de
    e --> re
    p --> dp
    p --> rp
```

The ECC delay script is PR 1330's `to_delay_script`. PR 1330 spends the
revocation by key path with the revocation key as the internal key. Here it is
a leaf. The hybrid scripts are an owner's ruling of 2026-12-11 in the forms
given with it, provisional under assumption BL5.

### 7.2 `to_remote`

| Leaf | Kind | Script |
|---|---|---|
| `to_remote_ecc` | ECC | `<remotepubkey> OP_CHECKSIG` |
| `to_remote_hybrid` | hybrid | `<remotepubkey> OP_CHECKSIGVERIFY <remote_pq_payment_key> OP_CHECKSIG` |

- **CT7.** The root is `branch(ecc(to_remote_ecc), pqc(to_remote_hybrid))`.
  Both leaves are at depth 1.
```mermaid
flowchart TD
    root["to_remote: merkle_root"]
    e["payment, ECC<br/>remotepubkey"]
    p["payment, hybrid<br/>remotepubkey, remote pq_payment_key"]
    root --> e
    root --> p
```

- **CT8.** There is no delay on `to_remote`, so the remote node can also use
  it to pay for the commitment (design draft, from PR 1330).

### 7.3 The anchor

- **CT9.** The anchor is PR 1330's, unchanged: the pay-to-anchor script
  `OP_1 <0x4e73>`, spendable by anyone with an empty witness. Its amount is the
  trimmed and rounded value, capped at 240 satoshis (design draft, from the
  summary of PR 1330 and PR 1228; the rule itself is in BOLT 3 and was not read
  here). It has no key, so it does not change for this channel type.

### 7.4 Offered HTLC outputs

An offered HTLC is one the commitment's owner offered. The ECC scripts are PR
1330's version 3 forms, with one change that applies to every HTLC leaf: the
scripts check `OP_SHA256 <payment_hash>` in full where PR 1330 checks
`OP_HASH160 <RIPEMD160(payment_hash)>`. A 160-bit hash leaves about 80 bits
against a quantum preimage search (design draft). A hybrid script is the ECC
script with each key check followed by the matching SHRINCS key check (an
owner's ruling, 2026-12-11).

| Leaf | Kind | Script |
|---|---|---|
| `offered_timeout_ecc` | ECC | `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` |
| `offered_success_ecc` | ECC | `<remote_htlcpubkey> OP_CHECKSIGVERIFY OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUAL` |
| `htlc_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `offered_timeout_hybrid` | hybrid | `<local_htlcpubkey> OP_CHECKSIGVERIFY <local_pq_htlc_key> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_htlc_key> OP_CHECKSIG` |
| `offered_success_hybrid` | hybrid | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_payment_key> OP_CHECKSIGVERIFY OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUAL` |
| `htlc_revoke_hybrid` | hybrid | `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **HT1.** The root is

  ```text
  offered_htlc_root = branch(
      branch(branch(ecc(offered_timeout_ecc), ecc(offered_success_ecc)),
             ecc(htlc_revoke_ecc)),
      branch(branch(pqc(offered_timeout_hybrid), pqc(offered_success_hybrid)),
             pqc(htlc_revoke_hybrid)))
  ```

  The timeout and success leaves are at depth 3 and the revocation leaves at
  depth 2. Provisional.

```mermaid
flowchart TD
    root["offered HTLC output: merkle_root"]
    e["ECC half"]
    p["hybrid half"]
    e2["branch"]
    p2["branch"]
    te["timeout, ECC<br/>local_htlcpubkey, remote_htlcpubkey<br/>spent by the HTLC-timeout transaction"]
    se["success, ECC<br/>remote_htlcpubkey, payment_hash<br/>spent by the remote node directly"]
    re["revocation, ECC<br/>revocation_pubkey"]
    tp["timeout, hybrid<br/>both HTLC keys and both per-commitment pq_htlc_keys<br/>spent by the HTLC-timeout transaction"]
    sp["success, hybrid<br/>remote_htlcpubkey, remote pq_payment_key, payment_hash<br/>spent by the remote node directly"]
    rp["revocation, hybrid<br/>revocation_pubkey, per_commitment_hash, remote pq_revocation_key"]
    root --> e
    root --> p
    e --> e2
    e --> re
    e2 --> te
    e2 --> se
    p --> p2
    p --> rp
    p2 --> tp
    p2 --> sp
```

### 7.5 Received HTLC outputs

A received HTLC is one the remote node offered.

| Leaf | Kind | Script |
|---|---|---|
| `received_timeout_ecc` | ECC | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <cltv_expiry> OP_CHECKLOCKTIMEVERIFY` |
| `received_success_ecc` | ECC | `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUALVERIFY <local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` |
| `htlc_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `received_timeout_hybrid` | hybrid | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_payment_key> OP_CHECKSIGVERIFY <cltv_expiry> OP_CHECKLOCKTIMEVERIFY` |
| `received_success_hybrid` | hybrid | `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUALVERIFY <local_htlcpubkey> OP_CHECKSIGVERIFY <local_pq_htlc_key> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_htlc_key> OP_CHECKSIG` |
| `htlc_revoke_hybrid` | hybrid | `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **HT2.** The root has the shape of HT1, with the received leaves in place of
  the offered ones.
```mermaid
flowchart TD
    root["received HTLC output: merkle_root"]
    e["ECC half"]
    p["hybrid half"]
    e2["branch"]
    p2["branch"]
    se["success, ECC<br/>payment_hash, local_htlcpubkey, remote_htlcpubkey<br/>spent by the HTLC-success transaction"]
    te["timeout, ECC<br/>remote_htlcpubkey, cltv_expiry<br/>spent by the remote node directly"]
    re["revocation, ECC<br/>revocation_pubkey"]
    sp["success, hybrid<br/>payment_hash, both HTLC keys and both per-commitment pq_htlc_keys<br/>spent by the HTLC-success transaction"]
    tp["timeout, hybrid<br/>remote_htlcpubkey, remote pq_payment_key, cltv_expiry<br/>spent by the remote node directly"]
    rp["revocation, hybrid<br/>revocation_pubkey, per_commitment_hash, remote pq_revocation_key"]
    root --> e
    root --> p
    e --> e2
    e --> re
    e2 --> te
    e2 --> se
    p --> p2
    p --> rp
    p2 --> tp
    p2 --> sp
```

- **HT3.** The two leaves the remote node spends directly,
  `offered_success_hybrid` and `received_timeout_hybrid`, hold the remote
  node's fixed `pq_payment_key` (rule KY11). The two-key leaves,
  `offered_timeout_hybrid` and `received_success_hybrid`, hold the two
  per-commitment keys of rules KY8 and KY10, and are spent only by a
  second-level transaction.

## 8. Second-level HTLC transactions

The second level is kept for both kinds of leaf. Without it the HTLC timeout
and the revocation delay cannot be separated (design draft, variants section).

- **HT4.** An HTLC-timeout or HTLC-success transaction has one input and one
  output, is version 3 and pays zero fee, so it is broadcast with other inputs
  that pay its fee, as in PR 1330.

  | Field | HTLC-timeout | HTLC-success |
  |---|---|---|
  | version | 3 | 3 |
  | locktime | `cltv_expiry` | 0 |
  | input | the offered HTLC output | the received HTLC output |
  | input sequence | 0 | 0 |
  | output value | the HTLC amount | the HTLC amount |
  | output script | `<pq_version> <htlc_delay_root>` | the same |

- **HT5.** The output is a tree with the same four leaves as `to_local`, and
  the same shape (rule CT6): the ECC and hybrid delay leaves and the ECC and
  hybrid revocation leaves.
```mermaid
flowchart TD
    tx["HTLC-timeout or HTLC-success transaction<br/>version 3, zero fee, one input, one output"]
    root["second-level output: htlc_delay_root"]
    e["ECC half"]
    p["hybrid half"]
    de["delay, ECC<br/>local_delayedpubkey, to_self_delay"]
    re["revocation, ECC<br/>revocation_pubkey"]
    dp["delay, hybrid<br/>local_delayedpubkey, local pq_delayed_key, to_self_delay"]
    rp["revocation, hybrid<br/>revocation_pubkey, per_commitment_hash, remote pq_revocation_key"]
    tx --> root
    root --> e
    root --> p
    e --> de
    e --> re
    p --> dp
    p --> rp
```

- **HT6.** A second-level transaction spends its HTLC output through the
  two-key leaf of either kind. Through the ECC leaf it carries two plain P-521
  signatures, the remote node's and the owner's. Through the hybrid leaf it
  carries those two keys' P-521 signatures for the hybrid leaf and the two
  per-commitment SHRINCS signatures. The P-521 signatures in the hybrid leaf
  are plain signatures, not MuSig2 (an owner's ruling, 2026-12-11). The remote
  node's signatures use `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` (design draft,
  from PR 1330).
- **HT7.** All of those signatures are over the same transaction. A witness is
  not part of a transaction id, so a second-level transaction signed for a
  commitment is valid whichever leaf spent the funding output (design draft).
  By rule BL6 the signature message still differs by leaf, so the remote node
  signs each second-level transaction twice with its P-521 key, once for each
  leaf.

The design draft sketches a variant that replaces the two P-521 signatures of
the ECC leaf with one MuSig2 signature. It is a sketch and is not adopted.

## 9. Witnesses

Each witness is the stack of rule BL8. `<proof>` is the proof of the leaf
named. Where a script has `OP_CHECKSEQUENCEVERIFY`, the input's sequence MUST
be `to_self_delay`. The remote node's direct timeout spend sets the
transaction's locktime to at least `cltv_expiry`. In a hybrid witness the
SHRINCS signature of a key comes before the P-521 signature of the key it
follows in the script, since the script checks the P-521 key first.

### 9.1 Funding output

| Spend | Leaf | Witness items before the script |
|---|---|---|
| ECC | `funding_ecc` | `<musig2_sig>` |
| Hybrid | `funding_hybrid` | `<pq_sig_2> <pq_sig_1> <musig2_hybrid_sig>` |

`musig2_sig` and `musig2_hybrid_sig` are the 132-byte aggregates of the two
partial signatures of the two sessions of section 4.5. `pq_sig_1` and
`pq_sig_2` are the SHRINCS signatures of `pq_funding_1` and `pq_funding_2`.

### 9.2 Commitment outputs

| Spend | Leaf | Witness items before the script |
|---|---|---|
| `to_local` after the delay, ECC | `to_local_delay_ecc` | `<local_delayedsig>` |
| `to_local` after the delay, hybrid | `to_local_delay_hybrid` | `<local_pq_delayed_sig> <local_delayedsig>` |
| `to_local` revoked, ECC | `to_local_revoke_ecc` | `<revocation_sig>` |
| `to_local` revoked, hybrid | `to_local_revoke_hybrid` | `<remote_pq_revocation_sig> <per_commitment_secret> <revocation_sig>` |
| `to_remote`, ECC | `to_remote_ecc` | `<remote_sig>` |
| `to_remote`, hybrid | `to_remote_hybrid` | `<remote_pq_payment_sig> <remote_sig>` |
| Anchor | none | empty |

### 9.3 HTLC outputs

| Spend | Leaf | Witness items before the script |
|---|---|---|
| Offered, timeout, by HTLC-timeout, ECC | `offered_timeout_ecc` | `<remote_htlcsig> <local_htlcsig>` |
| Offered, timeout, by HTLC-timeout, hybrid | `offered_timeout_hybrid` | `<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig> <local_htlcsig>` |
| Offered, success, by the remote node, ECC | `offered_success_ecc` | `<payment_preimage> <remote_htlcsig>` |
| Offered, success, by the remote node, hybrid | `offered_success_hybrid` | `<payment_preimage> <remote_pq_payment_sig> <remote_htlcsig>` |
| Received, success, by HTLC-success, ECC | `received_success_ecc` | `<remote_htlcsig> <local_htlcsig> <payment_preimage>` |
| Received, success, by HTLC-success, hybrid | `received_success_hybrid` | `<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig> <local_htlcsig> <payment_preimage>` |
| Received, timeout, by the remote node, ECC | `received_timeout_ecc` | `<remote_htlcsig>` |
| Received, timeout, by the remote node, hybrid | `received_timeout_hybrid` | `<remote_pq_payment_sig> <remote_htlcsig>` |
| HTLC output revoked, ECC | `htlc_revoke_ecc` | `<revocation_sig>` |
| HTLC output revoked, hybrid | `htlc_revoke_hybrid` | `<remote_pq_revocation_sig> <per_commitment_secret> <revocation_sig>` |

The two-signature ECC witnesses are PR 1330's
`<remotehtlcsig> <localhtlcsig>` order. The second-level output is spent with
the `to_local` witnesses of section 9.2. The stack orders were derived by hand
from the scripts and have not been run.

### 9.4 Sizes

All of this is arithmetic on the scripts and encodings above. No transaction
has been built. The tables were computed by a script that is not in the
repository, on 2026-12-11, and the same tables are in the design draft's
section "Witness sizes for each spend". Sizes are in bytes. The witness total
is the signatures, any other stack items, the script and the proof, with their
length prefixes and the item count. The last column is the witness total
divided by four, rounded up, so it leaves out the 41 bytes of the input that
are not witness.

The assumptions: a P-521 signature is 132 bytes with no sighash byte counted,
and a P-521 key is 66 bytes. A SHRINCS key is 48 bytes. A stateful funding
signature is 853 (depth 20), a per-commitment HTLC signature by the remote
node is 645 (depth 7), the owner's own HTLC signature is taken as 565, and a
fixed key that signs rarely as 548, its smallest signature. Those are the
design draft's figures. A stateless signature is 5,777. `to_self_delay` is a
two-byte number and `cltv_expiry` a three-byte one.

Funding output:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| ECC leaf (MuSig2) | 132 | 68 | 33 | 237 | 60 |
| Hybrid leaf, stateful | 1,838 | 168 | 33 | 2,049 | 513 |
| Hybrid leaf, one node stateless | 6,762 | 168 | 33 | 6,973 | 1,744 |
| Hybrid leaf, both stateless | 11,686 | 168 | 33 | 11,897 | 2,975 |

Balance outputs:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| `to_local` after the delay, ECC | 132 | 72 | 65 | 273 | 69 |
| `to_local` after the delay, hybrid | 680 | 122 | 65 | 874 | 219 |
| `to_remote`, ECC | 132 | 68 | 33 | 237 | 60 |
| `to_remote`, hybrid | 680 | 118 | 33 | 838 | 210 |

HTLC spends. The success rows also carry the 32-byte preimage, which is in the
total and not in the signature column:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| Offered, timeout through the HTLC-timeout transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Offered, timeout through the HTLC-timeout transaction, hybrid | 1,474 | 236 | 97 | 1,818 | 455 |
| Offered, success by the remote, ECC | 132 | 107 | 97 | 373 | 94 |
| Offered, success by the remote, hybrid | 680 | 157 | 97 | 974 | 244 |
| Received, success through the HTLC-success transaction, ECC | 264 | 175 | 97 | 574 | 144 |
| Received, success through the HTLC-success transaction, hybrid | 1,474 | 275 | 97 | 1,892 | 473 |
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
for the version 3 commitment. This is the constraint of open point 17.14 in a
second place.

A fixed key that has lost its counter signs statelessly, and its 548 becomes
5,777. The 565 for the owner's HTLC signature is the design draft's figure. By
the 533 + 16*d* formula it is a tree of depth 2, and a tree deep enough for
114 HTLCs is depth 7, which is 645 (arithmetic).

### 9.5 Transaction sizes

The tables below add up whole transactions, in virtual bytes, from the witness
sizes of section 9.4. They are arithmetic, computed on 2026-12-11 by a script
that is not in the repository. No transaction has been built. They are in this
document only.

The assumptions: every output of the new type is 43 bytes (a value, a length
and a 34-byte script under rule BL1), every input is 41 bytes plus its witness,
the anchor output is 13 bytes, and a transaction has 10 bytes of version,
counts and locktime and 2 witness bytes of marker and flag. A wallet input is
taken to have the same tree as `to_remote`, one P-521 leaf and one hybrid leaf,
which the base-layer proposal does not fix. The funding transaction has two
wallet inputs and two outputs, the funding output and change. The commitment
has no HTLC outputs. Each sweep is its own transaction with one input and one
output. The three columns are: every spend through an ECC leaf, every spend
through a hybrid leaf with stateful SHRINCS signatures (853 bytes for the
funding key, 548 for any other), and every spend through a hybrid leaf with
stateless ones.

| Transaction | Inputs and outputs | ECC leaves | Hybrid, stateful | Hybrid, stateless |
|---|---|---:|---:|---:|
| Funding | 2 wallet inputs, funding output and change | 297 | 598 | 3,212 |
| Cooperative close | funding input, 2 outputs | 197 | 650 | 3,112 |
| Commitment, no HTLCs | funding input, `to_local`, `to_remote`, anchor | 210 | 663 | 3,125 |
| Fee-paying child | anchor and 1 wallet input, 1 output | 195 | 346 | 1,653 |
| `to_local` sweep after the delay | 1 input, 1 output | 163 | 313 | 1,621 |
| `to_remote` sweep | 1 input, 1 output | 154 | 304 | 1,612 |

Over the life of a channel:

| Path | ECC leaves | Hybrid, stateful | Hybrid, stateless |
|---|---:|---:|---:|
| Open, then cooperative close | 494 | 1,248 | 6,324 |
| Open, then force close | 1,019 | 2,224 | 11,223 |
| Force close alone: commitment, child and both sweeps | 722 | 1,626 | 8,011 |

The stateless column is a worst case, a node that has lost every counter, and
not an expected path. A cooperative close in which one node signs statelessly
and the other statefully is 1,881. The stateless fee-paying child, at 1,653,
is over the 1,000 virtual byte limit on the child of a version 3 transaction
(open point 17.14).

## 10. Messages

The base is PR 1330's use of `open_channel`, `accept_channel`,
`funding_created`, `funding_signed`, `channel_ready`, `commitment_signed`,
`revoke_and_ack`, `channel_reestablish`, `shutdown`, `closing_complete` and
`closing_sig`. The update messages, `update_noop` and `yield` are in the turn
protocol.

### 10.1 TLV types

Every type number below is a placeholder. Types 2, 4, 6, 8 and 22 are the
simple taproot channels BOLT's numbers for the same roles, kept with P-521
lengths. The numbers from 40 up are free choices made here. All are
provisional.

| Type | Name | Data | Appears in |
|---:|---|---|---|
| 2 | `partial_signature_with_nonce` | `66*byte` partial signature, `134*byte` public nonce, for `funding_ecc` | `funding_created`, `funding_signed`, `commitment_signed` |
| 4 | `next_local_nonce` | `134*byte` public nonce, for `funding_ecc` | `open_channel`, `accept_channel`, `channel_ready` |
| 6 | `partial_signature` | `66*byte` partial signature | `closing_sig` (inside its own TLVs) |
| 8 | `shutdown_nonce` | `134*byte` public nonce | `shutdown` |
| 22 | `next_local_nonces` | a list of entries, each `32*byte` `funding_txid` and `134*byte` public nonce, for `funding_ecc` | `revoke_and_ack`, `channel_reestablish` |
| 40 | `p521_channel_keys` | six `point521`, 67 bytes each: `funding_pubkey`, `revocation_basepoint`, `payment_basepoint`, `delayed_payment_basepoint`, `htlc_basepoint`, `first_per_commitment_point` | `open_channel`, `accept_channel` |
| 42 | `pq_channel_keys` | four `48*byte` keys: `pq_funding_key`, `pq_revocation_key`, `pq_delayed_key`, `pq_payment_key`, then `byte` `pq_funding_depth` | `open_channel`, `accept_channel` |
| 44 | `per_commitment_hash` | `32*byte` | `open_channel`, `accept_channel` (first), `channel_ready`, `revoke_and_ack` (next) |
| 46 | `next_pq_htlc_key` | `48*byte` | `channel_ready`, `revoke_and_ack` |
| 48 | `next_per_commitment_point521` | `point521` | `channel_ready`, `revoke_and_ack` |
| 50 | `pq_commitment_signature` | a SHRINCS signature, variable length, for `funding_hybrid` | `funding_created`, `funding_signed`, `commitment_signed` |
| 52 | `pq_htlc_key` | `48*byte` | `commitment_signed` |
| 54 | `p521_htlc_signatures` | `num*132*byte`, for the ECC two-key leaves | `commitment_signed` |
| 56 | `pq_htlc_signatures` | a list of entries, each `u16` length and a SHRINCS signature | `commitment_signed` |
| 58 | `hybrid_partial_signature_with_nonce` | as type 2, for `funding_hybrid` | `funding_created`, `funding_signed`, `commitment_signed` |
| 60 | `next_hybrid_nonce` | as type 4, for `funding_hybrid` | `open_channel`, `accept_channel`, `channel_ready` |
| 62 | `next_hybrid_nonces` | as type 22, for `funding_hybrid` | `revoke_and_ack`, `channel_reestablish` |
| 64 | `hybrid_p521_htlc_signatures` | `num*132*byte`, for the hybrid two-key leaves | `commitment_signed` |

BOLT 2's fixed fields that hold a secp256k1 point or signature have no meaning
in this channel type. Provisional: a sender sets each such field to zero bytes
and a receiver ignores it, as the simple taproot channels BOLT does with the
`signature` field. The fields are the six points of `open_channel` and
`accept_channel`, `second_per_commitment_point` of `channel_ready`,
`next_per_commitment_point` of `revoke_and_ack`, `signature` of
`funding_created`, `funding_signed` and `commitment_signed`, and
`my_current_per_commitment_point` of `channel_reestablish`. Whether the channel
type should define new messages instead is open (open point 17.10).

In the requirements below, "the ECC-leaf fields" are types 2, 4, 22 and 54:
the signatures and nonces that serve ECC leaves only. Every other field is
needed while the channel lives, including the P-521 keys and the hybrid-leaf
MuSig2 fields. When ECC leaves are disabled the ECC-leaf fields are absent
([section 15](#15-ecc-leaves-enabled-and-disabled)). The requirements are
written for ECC leaves enabled.

The turn protocol speaks of the ECC half and the PQC half of
`commitment_signed`. In this document's fields, its ECC half is the ECC-leaf
fields, and its PQC half is the hybrid-leaf fields: types 50, 52, 56, 58 and
64. The turn protocol's text was not changed.

### 10.2 The funding flow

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

### 10.3 `open_channel` and `accept_channel`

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
  arithmetic of section 11, so a lower limit follows from the message size if
  the message is not split, and the final value is not decided (open point
  17.6).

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
What depths a node must accept is not specified (open point 17.4).

### 10.4 `funding_created` and `funding_signed`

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

### 10.5 `channel_ready`

It carries `next_per_commitment_point521`, `per_commitment_hash`,
`next_pq_htlc_key`, `next_local_nonce` and `next_hybrid_nonce`, all for the
sender's commitment 1.

- **MR1.** The sender MUST set the five fields for its commitment 1: the
  per-commitment point, the SHA-256 of the per-commitment secret, its own HTLC
  key (rule KY10) and its two verification nonces.
- **MR2.** The receiver MUST fail the channel if a field is absent or
  malformed.

### 10.6 `commitment_signed`

It carries `partial_signature_with_nonce`,
`hybrid_partial_signature_with_nonce`, `pq_commitment_signature`,
`pq_htlc_key`, `p521_htlc_signatures`, `hybrid_p521_htlc_signatures` and
`pq_htlc_signatures`, for the receiver's commitment at its current height plus
one. When a node may send it is the turn protocol's rules C1 to C3.

The sender:

- **MC1.** MUST set the fixed `signature` field to zero bytes and `num_htlcs`
  to 0. The HTLC signatures do not fit BOLT 2's 64-byte `htlc_signature`.
  Provisional.
- **MC2.** MUST sign the receiver's commitment with two MuSig2 partial
  signatures as in MF2, one for each funding leaf, each with the receiver's
  verification nonce for that leaf and height and a fresh signing nonce.
- **MC3.** MUST sign the receiver's commitment number *n* with leaf *n* of its
  `pq_funding_key` (turn protocol, rule C4), for a spend of `funding_hybrid`.
- **MC4.** MUST generate the `pq_htlc_key` for this commitment (rules KY8 and
  KY9) and send its public key.
- **MC5.** MUST send, for each untrimmed HTLC of the receiver's commitment, in
  the order of the commitment's HTLC outputs, three signatures over the HTLC's
  second-level transaction: one P-521 signature by its `htlcpubkey` for the
  ECC two-key leaf in `p521_htlc_signatures`, one P-521 signature by the same
  key for the hybrid two-key leaf in `hybrid_p521_htlc_signatures`, and one
  SHRINCS signature by this commitment's `pq_htlc_key` for the hybrid leaf in
  `pq_htlc_signatures`. Each uses `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`. The
  *i*-th SHRINCS signature MUST use leaf *i*.
- **MC6.** MUST persist per rule S2 before it sends the message (turn
  protocol, rule C5).
- **MC7.** MUST keep the message within 65,535 bytes. One message holds 70
  HTLCs with stateful HTLC signatures (section 11, arithmetic). Whether the
  limit on HTLCs is lowered or the message is split is not decided (open point
  17.6).
- **MC8.** When it retransmits a `commitment_signed`, MUST send the bytes it
  sent before (turn protocol, rules C4, E3 and E4). It MUST NOT sign again
  with a new signing nonce. This departs from the simple taproot channels
  BOLT, which signs again after a reconnection. For it to work the receiver's
  verification nonces for that height must not change across the reconnection
  (rule KY13). Provisional: this is the flow proposed on the
  [chansig page](../wiki/implementation/chansig.md) and not yet ruled on (open
  point 17.3).

The receiver:

- **MC9.** MUST fail the channel if a field is absent, if the three signature
  lists do not each have one entry for each untrimmed HTLC of the commitment it
  computes, or if `pq_htlc_key` is not 48 bytes.
- **MC10.** MUST verify as [section 11](#11-what-is-signed-on-each-update)
  says, which is rule C7 of the turn protocol stated over these fields. If any
  check fails it MUST fail the channel and MUST NOT revoke.

### 10.7 `revoke_and_ack`

It carries BOLT 2's `per_commitment_secret` for the commitment it revokes, and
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

### 10.8 `channel_reestablish`

It carries BOLT 2's two counters, the turn protocol's `turn_unfinished` (rule
E2), `next_local_nonces` and `next_hybrid_nonces`.

- **ME1.** The sender MUST set the two nonce lists to its verification nonces
  for the commitment numbered `next_commitment_number`, and they MUST be the
  nonces it sent for that commitment before (rules KY13 and MC8). Provisional.
- **ME2.** The receiver MUST fail the channel if a nonce list is absent or
  malformed.
- **ME3.** What is retransmitted, and by whom, is the turn protocol's table of
  rules E3 to E7. A retransmitted `revoke_and_ack` or `commitment_signed` is
  the original message.

Data loss recovery, BOLT 2's `your_last_per_commitment_secret` and
`my_current_per_commitment_point`, is not specified (turn protocol, section
11, and open point 17.8).

### 10.9 `shutdown`, `closing_complete` and `closing_sig`

See [section 13](#13-cooperative-close).

## 11. What is signed on each update

Both sets of signatures are exchanged on every update (an owner's ruling,
2026-12-11). `commitment_signed` carries, for the receiver's new commitment:

| Signature | Key | For leaf | Count | Size each | Field |
|---|---|---|---:|---:|---|
| MuSig2 partial signature and nonce | P-521 funding key | `funding_ecc` | 1 | 200 | `partial_signature_with_nonce` |
| MuSig2 partial signature and nonce | P-521 funding key | `funding_hybrid` | 1 | 200 | `hybrid_partial_signature_with_nonce` |
| SHRINCS commitment signature | `pq_funding_key`, leaf *n* | `funding_hybrid` | 1 | about 855 stateful, 5,777 stateless | `pq_commitment_signature` |
| `pq_htlc_key` for this commitment | | | 1 | 48 | `pq_htlc_key` |
| P-521 HTLC signatures | P-521 HTLC key | ECC two-key leaf | N | 132 | `p521_htlc_signatures` |
| P-521 HTLC signatures | P-521 HTLC key | hybrid two-key leaf | N | 132 | `hybrid_p521_htlc_signatures` |
| SHRINCS HTLC signatures | this commitment's `pq_htlc_key` | hybrid two-key leaf | N | about 645 | `pq_htlc_signatures` |

N is the number of untrimmed HTLCs. The 200 is the sum of the libp521 draft's
66 and 134, the 132 is that draft's signature size, and the SHRINCS sizes are
the design draft's arithmetic for a balanced tree, depth 20 for the funding key
and depth 7 for an HTLC key.

These sizes are computed by the [Lean package on btclean](../formal/chain/README.md) from
codecs of the fields, with an 853-byte commitment signature and 645-byte HTLC
signatures, and the counts are theorems there (`htlc_capacity`,
`stateless_capacity`). Each HTLC adds 911 bytes to the message (two P-521
signatures, a two-byte length and a 645-byte SHRINCS signature), and a message
with *n* HTLCs is 1,423 + 911*n* bytes for *n* from 2 to 101. A message with
no HTLC is 1,417 bytes and with one is 2,330, because a TLV length takes one
byte below 253 and three from 253 on. 70 HTLCs take 65,193 bytes and 71 take
66,104, so a 65,535-byte message holds 70. With stateless HTLC signatures
each HTLC adds 6,043 bytes and the message holds 10. The earlier design, with
one P-521 signature for each HTLC, gave roughly 80 and 11.

- **SG1.** All of the signatures are over the same transactions: one
  commitment transaction, and one second-level transaction for each untrimmed
  HTLC. The signature message differs by leaf (rule BL6).
- **SG2.** The order within one turn is the turn protocol's (rules C1, C2, R1
  and R2, and its figure 1). The holder signs the peer's commitment *h* + 1
  with leaf *h* + 1. The peer verifies, persists, revokes its commitment *h*,
  and signs the holder's commitment *h* + 1 with its own leaf *h* + 1. The
  holder verifies, persists and revokes.
- **SG3.** A node that receives `commitment_signed` MUST make these checks, and
  MUST complete all of them before the write of rule S2 and before it sends
  `revoke_and_ack` (turn protocol, rules C7 and R1):

  1. The message is allowed in the node's phase (rules C6 and C8).
  2. The node computes its commitment at its current height plus one, from its
     current commitment and the turn's updates, with the sender's
     `pq_htlc_key` in the hybrid two-key HTLC leaves, and computes the
     second-level transactions.
  3. The partial signature of `partial_signature_with_nonce` verifies over the
     commitment for the leaf `funding_ecc`.
  4. Each signature in `p521_htlc_signatures` verifies over its second-level
     transaction for the ECC two-key leaf, under the sender's `htlcpubkey`.
  5. The partial signature of `hybrid_partial_signature_with_nonce` verifies
     over the commitment for the leaf `funding_hybrid`.
  6. `pq_commitment_signature` verifies over the commitment for the leaf
     `funding_hybrid`, under the sender's `pq_funding_key`.
  7. Each signature in `hybrid_p521_htlc_signatures` verifies over its
     second-level transaction for the hybrid two-key leaf, under the sender's
     `htlcpubkey`.
  8. Each signature in `pq_htlc_signatures` verifies over its second-level
     transaction for the hybrid two-key leaf, under the sender's `pq_htlc_key`.

  The order of checks 3 to 8 does not change the outcome. A state for which
  the hybrid-leaf signatures are missing or invalid is not a state (design
  draft, and property P3 of the turn protocol). When ECC leaves are disabled,
  checks 3 and 4 are not made.
- **SG4.** The receiver computes the commitment itself, so a signature over a
  different update set fails checks 3, 5 and 6. This is how rule E8 of the turn
  protocol is enforced.

The reference code checks one more thing in check 6: `pqsig.Verify` requires
that a stateful signature name the tree depth the channel fixed and the leaf
whose index is the commitment number. Whether that is a rule of this spec is
open, as is how a stateless signature, which names no leaf, is tied to its
height (turn protocol, section 11, and open point 17.5).

The digest the ledger and `chansig` sign is a stand-in for the transactions of
rule SG1. `chansig` signs a tagged hash of a half number, the height and a
32-byte digest, with a placeholder tag, and has one P-521 stand-in signature
where this section has two partial signatures. On chain each signature must be
over the base layer's signature hash (rule BL6). How the two are reconciled is
open (open point 17.3).

## 12. The commitment number as the leaf index

Let *d* be the depth of a node's `pq_funding_key` tree and *R* the size of the
reserve.

- **LF1.** Leaf *n* of a node's `pq_funding_key` signs the peer's commitment
  number *n*, starting with commitment 0 during funding. There is no separate
  counter for commitments (turn protocol, section 2 and rule C4, an owner's
  ruling of 2026-12-07).
- **LF2.** A leaf MUST NOT sign two different messages. The turn protocol
  gives this from rule S2 (persist before the signature is released), from
  exact replay (rules E3, E4 and E8) and from rule E7. It assumes a completed
  write is never lost (open point 17.7).
- **LF3.** **The reserve.** The top *R* leaves of each `pq_funding_key`,
  indexes 2^*d* - *R* to 2^*d* - 1, are reserved for signatures that have no
  commitment number (an owner's ruling, 2026-12-11). There are two kinds: a
  closing signature, one leaf for each closing signature the node makes as
  closer or closee ([section 13](#13-cooperative-close)), and the node's
  signature on its own commitment when it broadcasts through `funding_hybrid`
  ([section 14](#14-force-close-and-fee-bumping)). *R* is 1,024, one bottom
  subtree of the SHRINCS node cache. Provisional.
- **LF4.** Commitment numbers stop at 2^*d* - *R*: leaf *n* signs commitment
  *n* only for *n* below 2^*d* - *R*. The depth MUST leave at least one such
  leaf, so with *R* = 1,024 the depth is at least 11 (arithmetic).
- **LF5.** A node MUST use each reserved leaf at most once, under the same
  rule as S2: it persists which reserved leaf signs which message before it
  releases the signature, and a second request for the same message returns
  the stored signature. Which unused reserved leaf a node takes is its own
  choice. This needs a persisted record of the reserve, which is the one
  counter this design keeps.
- **LF6.** A balanced tree of depth 20 has about a million leaves and a
  signature of about 855 bytes, and depth 16 has 65,536 leaves (design draft).
  BOLT 2's commitment numbers range to 2^48, which no tree covers.
- **LF7.** Past the last usable leaf, which is commitment number 2^*d* - *R* -
  1 for commitments and the last reserved leaf for the reserve, a channel may
  either splice to fresh funding keys or sign statelessly. Both are allowed
  (an owner's ruling, 2026-12-11). How the nodes agree on a splice, and how a
  peer learns that signatures will be stateless, is not specified (open point
  17.4). In the reference code the signer refuses past the last leaf of the
  whole tree, knows no reserve, and the channel stalls.
- **LF8.** A node that has lost its counter, or may have, MUST sign statelessly
  with its own keys, and bears the cost: the 5,777-byte signature is its own,
  and the peer's signatures stay stateful (an owner's ruling, 2026-12-11). A
  stateless signature under `pq_funding_key` is valid to a base-layer verifier
  at any commitment number. The reference state machine never asks for one.
- **LF9.** After a splice to fresh funding keys a new tree starts at leaf 0
  while commitment numbers continue, so the mapping needs an offset or another
  rule (open point 17.4).
- **LF10.** A channel announcement has no commitment number and no reserved
  leaf is assigned to it here (open point 17.12).

**Leaf reuse and the hybrid leaf.** This is reasoning in prose, not a proof.
In the earlier design a leaf that two SHRINCS signatures spent alone meant
that a reused SHRINCS leaf could, by itself, hand the peer a spend. With no
pure SHRINCS leaf, every leaf that holds a SHRINCS key also needs a P-521
signature, and for the funding output that is a MuSig2 signature the peer
cannot make alone. So a reused SHRINCS leaf does not by itself let the peer
spend. That holds only while P-521 is unbroken, which is the case the SHRINCS
signature exists not to depend on. The persist rules therefore stay as they
are, and rule LF2 is not relaxed.

## 13. Cooperative close

The base is PR 1330's use of `shutdown`, `closing_complete` and `closing_sig`,
the simplified close with RBF.

- **CL1.** While ECC leaves are enabled, a closing transaction spends the
  funding output through `funding_ecc` with one MuSig2 signature. The messages
  are PR 1330's with P-521 sizes: `shutdown` carries `shutdown_nonce`, 134
  bytes. `closing_complete` carries a `partial_signature_with_nonce`, 200
  bytes, in PR 1330's TLV types 5, 6 and 7. `closing_sig` carries a 66-byte
  partial signature in the same types and `next_closee_nonce`, 134 bytes, in
  type 22. The nonce rotation is PR 1330's. The lengths are arithmetic from
  the libp521 draft's sizes.
- **CL2.** While ECC leaves are enabled, the nodes also exchange the
  hybrid-leaf signatures for every closing transaction they sign (an owner's
  ruling, 2026-12-11: the signatures are exchanged on close as on an update,
  and kept off chain unless they are needed). Beside each ECC-leaf partial
  signature it sends, in `closing_complete` or `closing_sig`, a node sends a
  second MuSig2 partial signature made for the leaf `funding_hybrid`, with
  its own nonces, and a SHRINCS signature of its `pq_funding_key` over the
  same closing transaction. The second session needs a second nonce wherever
  CL1 carries one. The fields that carry the hybrid set have no type numbers
  yet. The nodes expect to publish the closing transaction through
  `funding_ecc`.
- **CL3.** When ECC leaves are disabled, a closing transaction spends the
  funding output through `funding_hybrid`. The nodes send the hybrid-leaf
  signatures of CL2 and no longer send the ECC-leaf ones.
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
  point 17.11).
- **CL6.** A node needs a cap on the closing signatures it makes in one close,
  so that a peer cannot spend its reserve with fee bumps (an owner's ruling,
  2026-12-11). The value of the cap, and what a node does when it is reached,
  is open (open point 17.11).
- **CL7.** The forms a closing output script may take are not specified.

## 14. Force close and fee bumping

- **FC1.** A node force closes by broadcasting its current commitment. While
  ECC leaves are enabled it spends the funding output through `funding_ecc`:
  it completes the MuSig2 signature of that leaf with its own partial
  signature and aggregates with `PartialSigAgg`. It then resolves outputs
  through the ECC leaves, as in PR 1330 (design draft, "Force close"). These
  are the signatures the nodes expect to publish.
- **FC2.** If it must, and always when ECC leaves are disabled, it spends the
  funding output through `funding_hybrid`. The witness needs the completed
  MuSig2 signature of the hybrid session, the peer's
  `pq_commitment_signature`, and the node's own SHRINCS signature over its own
  commitment. The node makes that last signature with a reserved leaf (rules
  LF3 and LF5), or statelessly under rule LF8. It then resolves outputs
  through the hybrid leaves.
- **FC3.** The commitment pays no fee. A child that spends the anchor pays it,
  and that child also spends an output of the node's own wallet.
- **FC4.** Version 3 rules limit the child to 1,000 virtual bytes (BIP 431, as
  the design draft recalls it, not re-read). A wallet input signed with a
  stateless SHRINCS signature is 5,777 witness bytes, about 1,444 virtual bytes
  on its own (design draft, arithmetic). So once ECC leaves are disabled, a
  node cannot bump its commitment with a statelessly signed input. A node
  SHOULD keep wallet outputs it can spend with stateful signatures for this
  purpose (open point 17.14).
- **FC5.** The size limit on the commitment itself needs recomputing for this
  channel type: the funding witness is larger and every output script is 34
  bytes (design draft). It has not been recomputed (open point 17.6).
- **FC6.** A node that finds a revoked commitment on chain spends each of its
  outputs through a revocation leaf, with the private key of
  `revocation_pubkey` in the ECC leaf, and with that key, the revealed
  per-commitment secret and a signature of its `pq_revocation_key` in the
  hybrid leaf.

By the tables of section 9.4, a funding spend through the hybrid leaf is 2,049
bytes of witness with stateful signatures, 6,973 with one node stateless and
11,897 with both (arithmetic).

## 15. ECC leaves enabled and disabled

With no pure SHRINCS leaf there are no signature modes to choose from. A
channel is in one of two states (owner's rulings, 2026-12-11, which replace
the three modes of the direction of 2026-12-07).

| State | Signatures exchanged on an update | Leaves a node expects to publish through |
|---|---|---|
| ECC leaves enabled | both sets: the ECC-leaf signatures and the hybrid-leaf signatures | the ECC leaves, and the hybrid leaves if it must |
| ECC leaves disabled | the hybrid-leaf signatures only | the hybrid leaves |

- **MD1.** While ECC leaves are enabled a receiver MUST require both sets
  (rule SG3). That is the protection against a peer that withholds the
  hybrid-leaf signatures.
- **MD2.** The state is not part of what a signature signs. The hybrid-leaf
  signatures are the same in both states, so leaf *n* of `pq_funding_key` signs
  the same message whether or not the ECC-leaf signatures travel with it, and
  the change of state never makes a leaf sign two messages.
- **MD3.** **When ECC leaves are disabled** by the base layer, a channel does
  not need to close. Both nodes stop sending the ECC-leaf fields: the
  `funding_ecc` partial signature and nonces, and the ECC-leaf HTLC
  signatures. They keep exchanging the hybrid-leaf signatures, so P-521 and
  MuSig2 stay for the life of the channel (an owner's ruling, 2026-12-11).
  Updates, force closes and cooperative closes go through hybrid leaves. This
  rests on assumption BL7. How the two nodes agree on the moment is not
  specified (open point 17.9).
- **MD4.** Until ECC leaves are disabled, anyone who can forge a P-521
  signature can spend the funding output through `funding_ecc`. The hybrid
  leaf does not prevent that. It is inherent in having an ECC leaf (design
  draft).

**The reference code has not followed.** The Go package `chansig` still has
three modes, named by one byte (1 ECC, 2 PQC, 3 Hybrid), from the earlier
three-leaf design, and it is not changed by this revision. Its PQC mode, a
SHRINCS signature alone, matches no leaf of this document. Its Hybrid mode
carries one P-521 stand-in signature and one SHRINCS signature, each standing
alone, where the ECC-enabled state here needs two MuSig2 partial signatures
and a SHRINCS signature. Its ECC half is a single-signer secp256k1 signature.
Its hybrid encoding is the code's own and is not the wire format of section
10.

## 16. Provisional choices

Each was made here because the design draft and the rulings are silent, or
give a form and call it provisional, and the text needs a value. None is a
ruling unless the row says so.

| No. | Choice | Nearest form | Where |
|---:|---|---|---|
| 1 | The output script, leaf hashing, branch hashing and proof are BIP 341's forms without an internal key | simple taproot channels BOLT, and the design draft's size assumptions | BL1 to BL3, BL8 |
| 2 | A hybrid leaf is a PQC leaf in which `OP_CHECKSIG` takes either kind of key, with separate checks | the forms given with the rulings | BL5, FO4 |
| 3 | P-521 keys are 66-byte x-only in scripts and 67-byte compressed on the wire | libp521 drafts | section 4.4 |
| 4 | The two `pq_funding_key`s are ordered as byte strings | BOLT 3's funding key order | FO2 |
| 5 | Every commitment tree is the branch of its ECC half and its hybrid half, with the HTLC revocation leaves at depth 2 | none | CT6, HT1 |
| 6 | `per_commitment_hash` travels where the per-commitment point travels (kept by the owner, 2026-12-11) | BOLT 2 | KY7 |
| 7 | The owner's `local_pq_htlc_key` is sent ahead as `next_pq_htlc_key` (kept by the owner, 2026-12-11), and is derived from a seed and the commitment number alone | BOLT 2's next per-commitment point | KY10 |
| 8 | All TLV type numbers, and the reuse of 2, 4, 6, 8 and 22 | simple taproot channels BOLT | section 10.1 |
| 9 | BOLT 2's secp256k1 fields are zero and ignored, and the P-521 and SHRINCS values travel in TLVs | the taproot BOLT's zeroed `signature` | section 10.1 |
| 10 | `num_htlcs` is 0 and HTLC signatures travel in three TLVs | none | MC1, MC5 |
| 11 | `pq_funding_depth` is sent in `pq_channel_keys` | `pqsig/README.md`, which calls the depth a channel parameter | MO2 |
| 12 | A retransmitted `commitment_signed` is the stored bytes, and the verification nonces for a height do not change | the chansig page's proposed flow | MC8, ME1, KY13 |
| 13 | The nonce lists keep PR 1330's list form | PR 1330 | MV2 |
| 14 | Rule S2 applies to the funding signatures | turn protocol | MF4 |
| 15 | The hybrid-leaf signatures for a closing transaction travel in the closing messages beside the ECC-leaf ones, in fields with no type numbers yet (that both sets are exchanged is the owner's ruling, not provisional) | the two sessions of `commitment_signed` | CL2 |
| 16 | The obscured commitment number uses the 67-byte `payment_basepoint`s | BOLT 3 | CT2 |
| 17 | `announce_channel` is allowed when pq-lightning-gossip is in use, and duplicate `pq_funding_key`s are refused | none | MO5, MO9 |
| 18 | The per-commitment point is the secret times the P-521 generator | BOLT 3 | KY2 |
| 19 | The hybrid leaf scripts, each key check followed by the matching SHRINCS key check (forms given with the rulings of 2026-12-11) | PR 1330's version 3 scripts | KY6, sections 7.1 to 7.5 |
| 20 | A second MuSig2 session for `funding_hybrid`, with its own nonces and TLV types 58 to 64 | types 2, 4, 22 and 54 | sections 4.5 and 10.1 |
| 21 | The reserve is 1,024 leaves, and a depth below 11 is refused (the value given with the ruling) | one bottom subtree of the SHRINCS node cache | LF3, LF4, MO10 |
| 22 | `pq_htlc_key` is derived from the seed, the commitment number and a hash of the commitment's contents other than the SHRINCS HTLC keys (the owner's direction to close the gap) | none | KY9 |
| 23 | The remote node's direct HTLC spends are signed by its fixed `pq_payment_key` (the owner's direction) | none | KY11, HT3 |
| 24 | Leaf *i* of each per-commitment HTLC key signs the *i*-th HTLC output's second-level transaction | BOLT 2's order of `htlc_signature` | KY8, KY10, MC5 |
| 25 | Once ECC leaves are disabled, the hybrid session of a close takes over PR 1330's closing nonce and signature fields, with one SHRINCS signature beside each partial signature | PR 1330 | CL3 |
| 26 | Which unused reserved leaf a node takes is its own choice | none | LF5 |
| 27 | The PTLC scripts, the PTLC-claim transaction and its output, and the claim leaf with the two keys in the other order | the HTLC leaves of sections 7.4 and 7.5 | PT7 to PT13 |
| 28 | The hybrid claim leaf holds no SHRINCS key of the owner | none | PT9 |
| 29 | A PTLC travels in `update_add_htlc` and `update_fulfill_htlc` with TLV types 66 and 68, and its claim pre-signatures in types 70 and 72 of `commitment_signed` | row 9 | PT15, PT18 |
| 30 | The pre-signature, adaptor point and adaptor secret encodings are those of the libp521 adaptor draft, which has no security proof | libp521 pull request 2 | PT6 |

## 17. Open points

Each entry names the issue that tracks it in
[open questions](../wiki/open-questions.md). An entry with no issue was found
while writing or revising this document and has not been filed.

1. **The base layer has no BIP text.** Every form in section 4, the opcodes,
   the sighash flags for SHRINCS signatures, whether the signature message
   commits to the leaf (rule BL6), whether a P-521 check in a PQC leaf
   survives the disabling of ECC leaves (rule BL7), the witness program size,
   the dust limit, and whether a signature can be checked against data on the
   stack, which would remove the per-HTLC signatures. Issue
   [#18](https://github.com/Roasbeef/pq-lightning-channels/issues/18).
2. **Whether a PQC leaf can check both kinds of key.** Every hybrid leaf
   assumes separate checks of a P-521 key and a SHRINCS key in one PQC leaf,
   or else the base layer's own hybrid key type. With a hybrid key type the
   funding leaf, which has one aggregate P-521 key and two SHRINCS keys, would
   need another form. Issue
   [#5](https://github.com/Roasbeef/pq-lightning-channels/issues/5), narrowed
   to this by the two-leaf ruling.
3. **MuSig2 and tweak derivation on P-521, the MuSig2 signatures of
   `commitment_signed`, and the message each signature signs.** The hash to a
   521-bit scalar, where the next nonces travel, how the nonce seed is
   derived, where the outgoing signature bytes are persisted, and `chansig`'s
   placeholder tag and deterministic nonce. The earlier question of which leaf
   one partial signature serves is answered: there is one for each leaf.
   Issues [#8](https://github.com/Roasbeef/pq-lightning-channels/issues/8) and
   [#16](https://github.com/Roasbeef/pq-lightning-channels/issues/16).
4. **Past the last usable leaf, and the leaf index after a splice.** Both a
   splice and stateless signing are allowed. The mechanism of each is open.
   Issues [#3](https://github.com/Roasbeef/pq-lightning-channels/issues/3) and
   [#2](https://github.com/Roasbeef/pq-lightning-channels/issues/2). Which
   depths a node must accept, and whether 1,024 is the right reserve, have no
   issue.
5. **The receiver-side leaf check** as a rule, how a stateless signature is
   tied to its height, and whether a receiver should refuse a commitment
   signature that names a reserved leaf. Issue
   [#11](https://github.com/Roasbeef/pq-lightning-channels/issues/11). The
   stateless path is unreachable in the reference code: issue
   [#24](https://github.com/Roasbeef/pq-lightning-channels/issues/24).
6. **`max_accepted_htlcs` against the message size**, or splitting
   `commitment_signed`. Issue
   [#20](https://github.com/Roasbeef/pq-lightning-channels/issues/20). The
   size limit of the commitment transaction itself (rule FC5) has no issue.
7. **A lost write before an unreceived `commitment_signed`**, and that nothing
   in production code enforces persist-before-sign. The reasoning at the end of
   section 12 bears on how much a reused leaf costs, and does not close either.
   Issues [#6](https://github.com/Roasbeef/pq-lightning-channels/issues/6) and
   [#26](https://github.com/Roasbeef/pq-lightning-channels/issues/26).
8. **Data loss recovery and forwarding.** Issue
   [#13](https://github.com/Roasbeef/pq-lightning-channels/issues/13).
9. **The feature bit, the migration of existing channels, and how the two
   nodes agree that ECC leaves are disabled.** Splicing is not specified here.
   Issues [#21](https://github.com/Roasbeef/pq-lightning-channels/issues/21)
   and [#15](https://github.com/Roasbeef/pq-lightning-channels/issues/15),
   whose question about modes is now this one about the two states and about
   the three modes `chansig` still has.
10. **Where the P-521 and SHRINCS keys travel**: TLVs beside zeroed BOLT 2
    fields, as here, or new messages. No issue.
11. **The cap on closing signatures in one close**, what a node does when it
    is reached, and who pays for a closee's stateless signature. No issue.
12. **How a stateful `pq_funding_key` signs a channel announcement.** The
    reserve is not assigned to it here. Issue
    [#1](https://github.com/Roasbeef/pq-lightning-channels/issues/1).
13. **pq-lightning-gossip's funding-key proof** is stated against three
    funding leaves and needs revising for two. It is another repository. No
    issue here.
14. **Fee bumping once ECC leaves are disabled.** Issue
    [#19](https://github.com/Roasbeef/pq-lightning-channels/issues/19).
15. **Whether a per-commitment HTLC key may reuse one stateless component**
    across commitments. Issue
    [#17](https://github.com/Roasbeef/pq-lightning-channels/issues/17).
16. **Watchtowers.** A tower needs a justice transaction signed in advance for
    each revoked state, so `pq_revocation_key` would sign once per update
    (design draft, "Watchtowers"). Not specified here. No issue.
17. **The latency of a turn with real signatures**, which now include two
    MuSig2 sessions and three signatures for each HTLC. Issues
    [#4](https://github.com/Roasbeef/pq-lightning-channels/issues/4) and
    [#12](https://github.com/Roasbeef/pq-lightning-channels/issues/12).
18. **PTLCs.** The adaptor signature on P-521 is a libp521 draft that is not
    merged and has no security proof. What a node does with a PTLC offered
    after it holds ECC leaves to be disabled, whether pending PTLCs must be
    resolved before that moment, how the point and the per-hop tweak travel
    in the onion, and whether one shared two-key leaf should replace the
    timeout and claim leaves of an offered PTLC. No issue.

## 18. Rule map

No rule of this document is implemented: the repository has no script,
transaction or message code. The map says where each group of rules comes from
and which turn-protocol rules and packages it touches. "Rulings" means the
owner's rulings of 2026-12-11.

| Rules | Design draft section, or rulings | Turn protocol | Code today |
|---|---|---|---|
| FB1, FB2 | "Moving existing channels", "Signature modes", rulings | none | `chansig.Mode` has three modes that no longer match |
| BL1 to BL8 | "What the base layer gives us", "Witness sizes for each spend" (the proof), rulings for BL5 to BL7 | none | none |
| KY1, KY2 | "Keys", P-521 column | none | none |
| KY3 to KY7 | "Keys", SHRINCS column and "The revocation hash", rulings | C4 for KY4 | `pqsig` for KY4 |
| KY8 to KY11 | "Keys", "The HTLC keys are fresh for each commitment", rulings | section 11 lists it as not specified | none |
| KY12, KY13 | "The update protocol" (nonces), variants section | C4, E3, E4 | `chansig/musig.go`, one session, not wired in |
| FO1 to FO6 | "The funding output", rulings | none | none; pq-lightning-gossip's `FundingRoot` is stated against the earlier three-leaf tree |
| CT1 to CT9 | "Starting point: PR 1330", "Commitment outputs", rulings | G3 for CT5 | none |
| HT1 to HT7 | "Commitment outputs", "What is signed on each update", rulings | none | none |
| MO1 to MO10, MR1, MR2 | "Keys", "Message size bounds the HTLC count" | G1 | none |
| MF1 to MF7 | "The funding output" | S2, and leaf 0 of section 2 | `chansig`, `pqsig` sign a digest |
| MC1 to MC10 | "What is signed on each update" | C1 to C8, S2, E3, E4 | `chansig`, `pqsig`, `chanfsm.Seal` |
| MV1 to MV4 | "Keys", "The revocation hash" | R1 to R3 | none |
| ME1 to ME3 | "The update protocol" | E2 to E8 | `ledger`, `chanfsm` for the counters and `turn_unfinished` |
| SG1 to SG4 | "What is signed on each update", rulings | C1, C2, C6, C7, C8, R1, R2, S2, E8, P3 | `chansig.Verifier`, `pqsig.Verify` |
| LF1 to LF10 | "The funding key's budget", rulings | section 2, C4, S2, E7, P4, P5 | `pqsig`, which has no reserve |
| CL1 to CL7 | "When ECC leaves are disabled", rulings | section 11 lists shutdown as not specified | none |
| FC1 to FC6 | "Force close", rulings | none | none |
| MD1 to MD4 | "Signature modes", "When ECC leaves are disabled", rulings | C7, P3 | `chansig`, three modes |
| PT1 to PT21 | "PTLCs", the rulings of 2026-12-12 | every rule that names an HTLC, C7, S2, E3, E4 | `ledger.LockKind` on each entry and in the digest, carried by `chanfsm.AddHTLC`; nothing else of section 19 |

## 19. Point time locked contracts

A PTLC is an HTLC whose lock is a point and not a hash. This section adds
PTLCs to the channel as an option beside HTLCs (an owner's ruling,
2026-12-12). Everything in it is provisional except the two rulings it cites.
Nothing in it has been built, and the adaptor signature it relies on is a
draft in libp521 that is not yet merged (open point 17.18).

### 19.1 What a PTLC is here, and what it is not

The lock is a P-521 point `T`, the payment point. The node that can claim
the PTLC knows, or learns from the next hop, the scalar `t` with `T = t*G`.
Claiming a PTLC publishes a signature from which the other node computes `t`.
No script holds `T` or `t`: the lock is carried by an **adaptor signature**,
a pre-signature that verifies against `T` and becomes an ordinary P-521
signature only when `t` is added to it.

- **PT1.** **A PTLC is not post-quantum, and no leaf makes it so.** A
  SHRINCS signature cannot be an adaptor signature, and anyone who can
  compute discrete logarithms on P-521 computes `t` from `T`. The hybrid
  leaves of a PTLC output therefore carry the same point lock as its ECC
  leaves, and that lock is exactly as strong as P-521 (an owner's ruling,
  2026-12-12). The SHRINCS keys in those leaves do one thing: they stop a
  third party that can forge P-521 signatures from spending the output. They
  do not stop the node on the claiming side from claiming without having
  paid for `t`.
- **PT2.** While ECC leaves are enabled this adds no assumption. Every output
  of the channel can already be spent through an ECC leaf by whoever can
  forge a P-521 signature (rule MD4).
- **PT3.** A node MUST NOT offer a PTLC once it holds ECC leaves to be
  disabled, and offers HTLCs instead (an owner's ruling, 2026-12-12). A PTLC
  that is pending at that moment keeps its output and is resolved through
  the hybrid leaves, with the security of rule PT1. What a node does with a
  PTLC it is offered after that moment, and how the nodes agree on the
  moment, is open (open points 17.9 and 17.18).

A variant that puts a hash beside the point in the hybrid leaves was
considered and not adopted. Each hop would get `H_i = SHA256(t_i)` beside
`T_i`. A forwarding node cannot check that the hash it is given matches the
point it is given without a zero-knowledge proof of that relation, so once
P-521 is broken a sender that built the hashes dishonestly, with the help of
a later hop, takes money from the hop between them. The variant is safe only
against an honest sender, which is not a lock.

### 19.2 Adaptor signatures

- **PT4.** An adaptor signature is a single-signer P521-Schnorr
  pre-signature under an adaptor point, as the libp521 adaptor signature
  draft defines it. A pre-signature is verified against the signer's key,
  the message and the adaptor point. Completed with the adaptor secret it is
  a 132-byte P521-Schnorr signature that the base layer's `OP_CHECKSIG`
  accepts unchanged. From a pre-signature and its completed signature anyone
  computes the adaptor secret.
- **PT5.** A PTLC uses no MuSig2. The two-key leaves below hold two keys and
  two signatures, one of which starts as a pre-signature, as the HTLC leaves
  hold two plain signatures (rule HT6).
- **PT6.** A pre-signature is 133 bytes on the wire: the 67-byte compressed
  nonce point and the 66-byte scalar. The adaptor point is 67 bytes
  compressed, and keeps its parity, and the adaptor secret is 66 bytes.
  These are the encodings of the libp521 adaptor draft, merged there as
  pull request 2 (merge commit `30167dc`). It is a draft specification
  with no security proof.

### 19.3 Offered PTLC outputs

An offered PTLC is one the commitment's owner offered. It differs from an
offered HTLC in its success path. The remote node cannot claim with a
preimage in its own transaction, since there is no preimage. It claims with
a transaction the owner signed in advance with a pre-signature under `T`,
the **PTLC-claim transaction** (section 19.5).

| Leaf | Kind | Script |
|---|---|---|
| `offered_ptlc_timeout_ecc` | ECC | `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` |
| `offered_ptlc_claim_ecc` | ECC | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <local_htlcpubkey> OP_CHECKSIG` |
| `htlc_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `offered_ptlc_timeout_hybrid` | hybrid | `<local_htlcpubkey> OP_CHECKSIGVERIFY <local_pq_htlc_key> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_htlc_key> OP_CHECKSIG` |
| `offered_ptlc_claim_hybrid` | hybrid | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_payment_key> OP_CHECKSIGVERIFY <local_htlcpubkey> OP_CHECKSIG` |
| `htlc_revoke_hybrid` | hybrid | `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **PT7.** The timeout leaves and the revocation leaves are those of an
  offered HTLC (section 7.4), and the root has the shape of rule HT1 with the
  claim leaves in place of the success leaves.
- **PT8.** The ECC claim leaf holds the same two keys as the ECC timeout
  leaf, in the other order, so that the two leaves differ. One shared
  two-key leaf would serve both transactions and save 32 bytes of proof. Two
  leaves are kept so that the tree has the shape of the HTLC tree.
- **PT9.** The hybrid claim leaf holds the remote node's fixed
  `pq_payment_key`, as its other direct spends do (rule KY11), and no
  SHRINCS key of the owner. A SHRINCS signature of the owner would bind
  nothing that rule PT1 does not already give up, and it would make the
  owner's per-commitment key sign a second transaction for the same output.

```mermaid
flowchart TD
    root["offered PTLC output: merkle_root"]
    e["ECC half"]
    p["hybrid half"]
    e2["branch"]
    p2["branch"]
    te["timeout, ECC<br/>local_htlcpubkey, remote_htlcpubkey<br/>spent by the PTLC-timeout transaction"]
    ce["claim, ECC<br/>remote_htlcpubkey, local_htlcpubkey<br/>spent by the PTLC-claim transaction<br/>owner's signature is a pre-signature under T"]
    re["revocation, ECC<br/>revocation_pubkey"]
    tp["timeout, hybrid<br/>both HTLC keys and both per-commitment pq_htlc_keys<br/>spent by the PTLC-timeout transaction"]
    cp["claim, hybrid<br/>remote_htlcpubkey, remote pq_payment_key, local_htlcpubkey<br/>spent by the PTLC-claim transaction<br/>owner's signature is a pre-signature under T"]
    rp["revocation, hybrid<br/>revocation_pubkey, per_commitment_hash, remote pq_revocation_key"]
    root --> e
    root --> p
    e --> e2
    e --> re
    e2 --> te
    e2 --> ce
    p --> p2
    p --> rp
    p2 --> tp
    p2 --> cp
```

### 19.4 Received PTLC outputs

A received PTLC is one the remote node offered. It is a received HTLC with
the hash check removed from the success leaves. The owner claims through the
PTLC-success transaction, on which the remote node's P-521 signature starts
as a pre-signature under `T`.

| Leaf | Kind | Script |
|---|---|---|
| `received_ptlc_timeout_ecc` | ECC | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <cltv_expiry> OP_CHECKLOCKTIMEVERIFY` |
| `received_ptlc_success_ecc` | ECC | `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` |
| `htlc_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `received_ptlc_timeout_hybrid` | hybrid | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_payment_key> OP_CHECKSIGVERIFY <cltv_expiry> OP_CHECKLOCKTIMEVERIFY` |
| `received_ptlc_success_hybrid` | hybrid | `<local_htlcpubkey> OP_CHECKSIGVERIFY <local_pq_htlc_key> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_htlc_key> OP_CHECKSIG` |
| `htlc_revoke_hybrid` | hybrid | `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **PT10.** The root has the shape of rule HT1 with these leaves.

```mermaid
flowchart TD
    root["received PTLC output: merkle_root"]
    e["ECC half"]
    p["hybrid half"]
    e2["branch"]
    p2["branch"]
    se["success, ECC<br/>local_htlcpubkey, remote_htlcpubkey<br/>spent by the PTLC-success transaction<br/>remote's signature is a pre-signature under T"]
    te["timeout, ECC<br/>remote_htlcpubkey, cltv_expiry<br/>spent by the remote node directly"]
    re["revocation, ECC<br/>revocation_pubkey"]
    sp["success, hybrid<br/>both HTLC keys and both per-commitment pq_htlc_keys<br/>spent by the PTLC-success transaction<br/>remote's P-521 signature is a pre-signature under T"]
    tp["timeout, hybrid<br/>remote_htlcpubkey, remote pq_payment_key, cltv_expiry<br/>spent by the remote node directly"]
    rp["revocation, hybrid<br/>revocation_pubkey, per_commitment_hash, remote pq_revocation_key"]
    root --> e
    root --> p
    e --> e2
    e --> re
    e2 --> te
    e2 --> se
    p --> p2
    p --> rp
    p2 --> tp
    p2 --> sp
```

### 19.5 PTLC transactions

- **PT11.** The PTLC-timeout and PTLC-success transactions are the
  HTLC-timeout and HTLC-success transactions of rule HT4, with the PTLC
  output as input, and their output is the second-level output of rule HT5.
- **PT12.** The **PTLC-claim transaction** spends an offered PTLC output for
  the remote node:

  | Field | PTLC-claim |
  |---|---|
  | version | 3 |
  | locktime | 0 |
  | input | the offered PTLC output |
  | input sequence | 0 |
  | output value | the PTLC amount |
  | output script | `<pq_version> <to_remote_root>`, the remote node's `to_remote` tree (section 7.2) |

  It pays zero fee and is broadcast with other inputs that pay its fee, as a
  second-level transaction is.
- **PT13.** The owner's signatures on the PTLC-claim transaction, and the
  remote node's P-521 signatures on the PTLC-success transaction, are
  pre-signatures under the PTLC's `T`, and use
  `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`. There is one for the ECC leaf and
  one for the hybrid leaf, since the signature message differs by leaf (rule
  BL6).
- **PT14.** The node that broadcasts a PTLC-claim or PTLC-success
  transaction completes the pre-signature with `t`. The other node computes
  `t` from the completed signature in the witness and the pre-signature it
  made. It MUST keep each pre-signature it made, or the means to make it
  again, until the PTLC is resolved on every commitment that can still
  confirm.

### 19.6 Witnesses and sizes

| Spend | Leaf | Witness items before the script |
|---|---|---|
| Offered, timeout, by PTLC-timeout, ECC | `offered_ptlc_timeout_ecc` | `<remote_htlcsig> <local_htlcsig>` |
| Offered, timeout, by PTLC-timeout, hybrid | `offered_ptlc_timeout_hybrid` | `<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig> <local_htlcsig>` |
| Offered, claim, by PTLC-claim, ECC | `offered_ptlc_claim_ecc` | `<local_htlcsig> <remote_htlcsig>` |
| Offered, claim, by PTLC-claim, hybrid | `offered_ptlc_claim_hybrid` | `<local_htlcsig> <remote_pq_payment_sig> <remote_htlcsig>` |
| Received, success, by PTLC-success, ECC | `received_ptlc_success_ecc` | `<remote_htlcsig> <local_htlcsig>` |
| Received, success, by PTLC-success, hybrid | `received_ptlc_success_hybrid` | `<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig> <local_htlcsig>` |
| Received, timeout, by the remote node | as section 9.3 | as section 9.3 |
| PTLC output revoked | as section 9.3 | as section 9.3 |

In the claim rows `local_htlcsig` is the owner's completed pre-signature,
and in the success rows `remote_htlcsig` is the remote node's. The stack
orders were derived by hand and have not been run.

Sizes, by the method and assumptions of section 9.4. They are arithmetic,
computed on 2026-12-12 by a script that is not in the repository, which
reproduces the 502, 1,818 and 574 of section 9.4 for the matching HTLC rows.
A completed pre-signature is a 132-byte signature. No witness carries a
preimage.

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| Offered, timeout through the PTLC-timeout transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Offered, timeout through the PTLC-timeout transaction, hybrid | 1,474 | 236 | 97 | 1,818 | 455 |
| Offered, claim through the PTLC-claim transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Offered, claim through the PTLC-claim transaction, hybrid | 812 | 186 | 97 | 1,103 | 276 |
| Offered, claim, hybrid, remote node stateless | 6,041 | 186 | 97 | 6,332 | 1,583 |
| Received, success through the PTLC-success transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Received, success through the PTLC-success transaction, hybrid | 1,474 | 236 | 97 | 1,818 | 455 |
| Received, timeout by the remote, ECC | 132 | 73 | 97 | 306 | 77 |
| Received, timeout by the remote, hybrid | 680 | 123 | 97 | 907 | 227 |

Against the HTLC rows of section 9.4: the remote node's claim of an offered
PTLC costs more than its success spend of an offered HTLC (502 against 373
through the ECC leaf, 1,103 against 974 through the hybrid leaf), because it
carries a second signature in place of a preimage. The owner's success spend
of a received PTLC costs less (502 against 574, and 1,818 against 1,892),
because the script has no hash check and the witness no preimage.

### 19.7 Messages

Every field and type number here is a placeholder.

| Type | Name | Data | Appears in |
|---:|---|---|---|
| 66 | `payment_point` | `point521`, 67 bytes | `update_add_htlc` |
| 68 | `payment_scalar` | `66*byte` | `update_fulfill_htlc` |
| 70 | `p521_ptlc_claim_signatures` | `num*133*byte` pre-signatures, for the ECC claim leaves | `commitment_signed` |
| 72 | `hybrid_p521_ptlc_claim_signatures` | `num*133*byte` pre-signatures, for the hybrid claim leaves | `commitment_signed` |

- **PT15.** A PTLC is offered with `update_add_htlc` carrying
  `payment_point`, with BOLT 2's `payment_hash` set to zero bytes and
  ignored. It is fulfilled with `update_fulfill_htlc` carrying
  `payment_scalar`, with `payment_preimage` set to zero bytes and ignored.
  The receiver of a fulfill MUST check that `payment_scalar` times the
  generator is the PTLC's `payment_point`, and MUST fail the channel if it is
  not. `update_fail_htlc` and `update_fail_malformed_htlc` are unchanged.
  Whether a PTLC should have its own messages is open point 17.10.
- **PT16.** In the turn protocol a PTLC is an HTLC. Every rule that names an
  HTLC applies to a PTLC unchanged: when it may be added and removed, when it
  is irrevocably committed, how ids are allocated, and what is replayed after
  a reconnection. The kind of lock of each entry is part of the commitment
  (an owner's ruling, 2026-12-12). The Go ledger records it as
  `ledger.LockKind`, `HashLock` or `PointLock`, and writes it into the
  digest a commitment signature signs. The TLA+, P and Lean models record
  it too. None of them checks a fulfill against the kind.
- **PT17.** In `commitment_signed`, the lists of rule MC5 have one entry for
  each untrimmed HTLC or PTLC output of the receiver's commitment, in output
  order. For a received PTLC, the entries of `p521_htlc_signatures` and
  `hybrid_p521_htlc_signatures` are 133-byte pre-signatures under that PTLC's
  `T` over its PTLC-success transaction, where every other entry is 132
  bytes, and the entry of `pq_htlc_signatures` is a
  plain SHRINCS signature. For an offered PTLC all three are plain signatures
  over its PTLC-timeout transaction.
- **PT18.** **Signatures over the sender's own commitment.**
  `commitment_signed` also carries, for each untrimmed PTLC that the sender
  offered and that is an output of the sender's own commitment at the same
  height, in that commitment's output order, two pre-signatures by the
  sender's `htlcpubkey` under that PTLC's `T` over its PTLC-claim
  transaction: one for the ECC claim leaf in `p521_ptlc_claim_signatures`
  and one for the hybrid claim leaf in `hybrid_p521_ptlc_claim_signatures`.
  When ECC leaves are disabled the first list is absent.
- **PT19.** The receiver of `commitment_signed` MUST compute the sender's
  commitment at that height as well as its own, MUST verify each
  pre-signature of rules PT17 and PT18 against the sender's `htlcpubkey`,
  the transaction and the PTLC's `T`, and MUST complete these checks with
  those of rule SG3, before the write of rule S2 and before it sends
  `revoke_and_ack`. If a check fails, or a list does not have one entry for
  each PTLC it should cover, it MUST fail the channel and MUST NOT revoke.
- **PT20.** A retransmitted `commitment_signed` is the stored bytes (rule
  MC8), so its pre-signatures are the ones sent before.
- **PT21.** The hash of rule KY9, from which the signer derives a
  commitment's `pq_htlc_key`, covers the payment point of a PTLC where it
  covers the payment hash of an HTLC.

A PTLC that the receiver of the message
offered adds 911 bytes to a `commitment_signed`, as an HTLC does. A PTLC the
sender offered adds 913, since its two P-521 entries are pre-signatures, and
266 more for its two claim pre-signatures, 1,179 in all. The two claim
fields add 8 bytes of type and length when they are present, so a message
with *b* PTLCs the sender offered is 1,431 + 1,179*b* bytes for *b* from 2 to
101: 54 take 65,097 bytes and 55 take 66,276. A 65,535-byte message holds 70
PTLCs that the receiver offered, or 54 that the sender offered. These are
computed by the [Lean package on btclean](../formal/chain/README.md), where the count
of 54 is the theorem `sender_ptlc_capacity`.

### 19.8 Why the turn protocol makes this simple

This is an argument in prose and has not been checked against the earlier
PTLC proposals for BOLT 2, which are recalled and were not re-read.

A PTLC needs one signature that an HTLC does not: the owner's pre-signature
on the PTLC-claim transaction, which spends the owner's own commitment. An
HTLC needs no such thing, since the remote node claims an offered HTLC with
the preimage and its own signature. So with PTLCs a node must send
signatures about its own next commitment, and its peer must hold them before
it relies on the PTLC.

In BOLT 2's update protocol a node does not know its own next commitment
when it sends `commitment_signed`. Which of its updates that commitment
holds is decided by its peer's next `commitment_signed`, and updates cross
in flight. The claim pre-signatures therefore have to travel later, in
`revoke_and_ack` or in a new message, and the protocol gains a step in which
a commitment is signed but its claim pre-signatures are not yet held.

In the turn protocol only the holder proposes updates, so when the holder
sends `commitment_signed` both commitments at the next height are fixed:
each is the current commitment with the turn's updates. The holder can sign
for its own commitment in the same message (rule PT18), the peer does the
same in its answer, and each node checks everything before it revokes (rule
PT19). No message and no state is added to the turn. A reconnection replays
the stored message (rule PT20), so a pre-signature is never made twice for
one transaction with different nonces.

The same property is what lets the commitment number be the leaf index (rule
KY4), and what lets MuSig2 nonces for second-level transactions be exchanged
in step (design draft, variants section).

### 19.9 A forwarded PTLC, step by step

This section is an illustration and adds no rule. The layout of the
transactions is derived here and was not checked against the earlier PTLC
proposals for BOLT 2.

Take one PTLC that A offers B. It is an output of both commitments, and each
has a claim path and a timeout path:

| Commitment on chain | Spend | Who is paid | Transaction | Delay and revocation leaves on its output |
|---|---|---|---|---|
| A's, where the PTLC is offered | timeout | A, the broadcaster | PTLC-timeout | yes |
| A's, where the PTLC is offered | claim with `t` | B | PTLC-claim | no, B did not broadcast |
| B's, where the PTLC is received | claim with `t` | B, the broadcaster | PTLC-success | yes |
| B's, where the PTLC is received | timeout | A | A's direct spend | no, A did not broadcast |

The delay and revocation leaves punish the node that broadcast a revoked
commitment, so only an output that pays the broadcaster needs them. The
PTLC-claim transaction pays the other node, as the remote node's preimage
spend of an offered HTLC does, and so its output is the remote node's plain
`to_remote` tree (rule PT12). If A's commitment is revoked, B does not use
the PTLC-claim transaction. It takes the PTLC output through the revocation
leaf.

The only path that differs from an HTLC's is the second row. B claims an
offered HTLC with the preimage and its own signature, in a transaction it
builds itself. A PTLC has no preimage, so the lock is A's pre-signature, and
a pre-signature needs a fixed transaction to sign.

**Forwarding.** A pays C through B. How the tweak travels is not specified
(section 19.10), and this is the usual construction: B gets a scalar `y` in
its onion payload, receives the point `T1` from A, and offers C the point
`T2 = T1 + y*G`. C knows `t2`. Once B learns `t2` it computes
`t1 = t2 - y`.

```mermaid
sequenceDiagram
    participant A
    participant B
    participant C

    Note over A,B: A holds the turn in channel A-B
    A->>B: update_add_htlc (payment_point T1)
    A->>B: commitment_signed<br/>for B's commitment: pre-signatures under T1 on B's PTLC-success transaction<br/>for A's own commitment: pre-signatures under T1 on the PTLC-claim transaction
    Note right of B: verify all of it, persist
    B->>A: revoke_and_ack
    B->>A: commitment_signed<br/>for A's commitment: plain signatures on A's PTLC-timeout transaction
    A->>B: revoke_and_ack
    Note over A,B: The PTLC is irrevocably committed. B holds what it needs to claim on either commitment.

    Note over B,C: B holds the turn in channel B-C
    B->>C: update_add_htlc (payment_point T2 = T1 + y*G)
    B->>C: commitment_signed (the same shape, under T2)
    C->>B: revoke_and_ack
    C->>B: commitment_signed
    B->>C: revoke_and_ack

    Note over B,C: C's turn
    C->>B: update_fulfill_htlc (payment_scalar t2)
    Note right of B: check t2*G = T2, compute t1 = t2 - y

    Note over A,B: B's turn
    B->>A: update_fulfill_htlc (payment_scalar t1)
    Note left of A: check t1*G = T1
```

That is the path when both channels stay off chain, and no PTLC transaction
is used. The PTLC-claim transaction matters when channel A-B goes on chain
with the PTLC pending and A's commitment is the one that confirms:

1. B takes the PTLC-claim transaction and A's pre-signature on it, which B
   has held since A's `commitment_signed` (rules PT18 and PT19).
2. B adds `t1` to the pre-signature, which makes it A's signature, adds its
   own signature, attaches an input that pays the fee, and broadcasts.
3. The transaction pays B's `to_remote` tree.
4. A reads its own completed signature from the witness, subtracts the
   pre-signature it made, and has `t1` (rule PT14). A claims from the node
   before it with `t1`, or if A is the sender it holds its proof of payment.

If B's commitment is the one that confirms, B completes A's pre-signature on
the PTLC-success transaction in the same way. That transaction pays the
second-level output, with its delay and revocation leaves, because B is the
broadcaster. If B never learns `t1`, A takes the funds back after
`cltv_expiry`, through the PTLC-timeout transaction on its own commitment or
by a direct spend on B's.

B must hold A's pre-signatures on the PTLC-claim transaction before the PTLC
is irrevocably committed. Without them B could not claim on A's commitment
even with `t1`, and A would take the funds back at the timeout. That is what
rule PT19 enforces, and why the pre-signatures travel in A's
`commitment_signed`.

### 19.10 What is not specified

How the payment point and the per-hop tweak travel in the onion, how an
invoice names a point, and how a route mixes PTLC and HTLC hops are outside
this document. A point lock on P-521 needs every hop of a route to use
P-521 points.
