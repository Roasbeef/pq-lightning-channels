# The channel: keys, outputs, transactions and messages

Status: draft, 2026-12-11. This is the normative description of the channel
type itself: its keys, its funding output, its commitment and HTLC
transactions, the witnesses that spend them, and the fields the channel
messages carry. It is a transcription of [docs/design.md](../design.md) into
BOLT form, laid out like the simple taproot channels extension BOLT. Where the
design draft decides, this text states the decision as a requirement. Where the
design draft is silent and a concrete value is needed, this text picks the form
nearest to BOLTs pull request 1330 or the simple taproot channels BOLT and
marks it **provisional**; [section 16](#16-provisional-choices) lists every such
choice. Where a question is not settled, [section 17](#17-open-points) lists it.

How the two nodes take turns, what they persist and how they reconnect is the
subject of [the turn protocol](turn-protocol.md). This document does not
restate those rules. It cites them by identifier (C1, C7, S2 and so on).

No code in this repository builds a transaction, a script or a tree, so nothing
here has been built, run or tested. The packages `pqsig` and `chansig` sign and
verify a 32-byte digest and nothing more. Nothing here is a security proof, and
nothing about this channel type's security is proven. The base layer this
channel type needs is a proposal with no BIP text, so every script, leaf
version, hash and witness in this document is an assumption about that
proposal.

The key words MUST, MUST NOT, SHOULD, SHOULD NOT and MAY are to be read as in
RFC 2119.

## 1. Sources

| Source | What was read, and when |
|---|---|
| [docs/design.md](../design.md) | In full, 2026-12-11. The source of every decision transcribed here. |
| [The turn protocol](turn-protocol.md) | In full, 2026-12-11. |
| [Open questions](../wiki/open-questions.md), the concept pages, the [chansig page](../wiki/implementation/chansig.md), [`pqsig/README.md`](../../pqsig/README.md), [`chansig/README.md`](../../chansig/README.md) | The open questions, funding tree, signature modes, commitment number, reconnection and chansig pages in full. The two READMEs for their encodings, sizes and the MuSig2 section, not their test lists. 2026-12-11. |
| [BOLTs PR 1330](https://github.com/lightning/bolts/pull/1330), zero-fee taproot channels on version 3 transactions | The saved diff of `bolt-simple-taproot.md`, lines 1 to 1696 of 2464, read 2026-12-11: everything up to the JSON test vectors. The test vectors were not read. The diff holds the whole extension BOLT with the version 3 forms added, and it is the base that this document changes. |
| [BOLTs PR 995](https://github.com/lightning/bolts/pull/995), simple taproot channels, merged | Fetched with `gh pr diff 995` on 2026-12-11 (head `c25dc05`). Its heading list was read, and its added lines were compared with PR 1330's diff using `diff`: the two differ where PR 1330 adds the version 3 forms, their feature bits and a test vector file, and in one reworded sentence. Its text was otherwise read through PR 1330's diff. |
| libp521 drafts, `docs/wiki/specs/schnorr.md` and `musig2.md` | At commit `7dc20ce`, 2026-12-11: the abstracts, the algorithm names, the key and size statements. Not the algorithms or the Lean text. Both drafts call themselves experimental and unreviewed. |
| BIP 431, BOLTs PR 1228, BOLT 2, BOLT 3, BIP 341 | Not read for this document. Statements about them are taken from the design draft, which itself recalls BIP 431 without re-reading it, or from PR 1330's text. |

BOLT text is CC-BY 4.0. Script fragments that come from PR 1330 are attributed
to it where they appear.

Sizes are copied from the design draft, the READMEs or the libp521 drafts.
Where this document computes a size, it says the figure is arithmetic.

## 2. Design overview

The channel is PR 1330's channel moved onto an output type that commits to a
Merkle root of scripts and has no key path (design draft, "Design in one
paragraph").

Every output of the channel, except the anchor, is a script tree with two
halves. The ECC half is PR 1330's scripts with P-521 keys. The PQC half mirrors
it with SHRINCS keys. Since there is no key path, everything PR 1330 puts in an
internal key or spends by key path becomes a leaf: the MuSig2 funding key, the
revocation key of `to_local` and of the HTLC outputs, and the `to_remote` key.

The funding output has three leaves: a MuSig2 key over P-521, a SHRINCS
two-of-two, and a leaf that needs both. On every update each node sends the
signatures for both halves, so that at every moment each node holds a complete
exit that uses hash-based signatures only.

SHRINCS keys cannot be tweaked, so the PQC half differs from the ECC half in
three ways. Revocation is by hash: the PQC revocation leaf checks the
per-commitment secret against its SHA-256 and a signature of a fixed key. The
HTLC key is fresh for each commitment and travels in `commitment_signed`. The
other PQC keys are fixed for the life of the funding output.

Commitment and HTLC transactions are version 3 and pay no fee. One
pay-to-anchor output carries the fee by a child transaction. There is no
`update_fee` (turn protocol, rule G3). Updates take turns, and the commitment
number is the leaf index of the stateful SHRINCS funding key (turn protocol,
rule C4).

```mermaid
flowchart LR
    F["Funding output<br/>3 leaves"]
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
depends on bits 82 and 83 of PR 1330, is for the BOLT issue (open point 17.12).

| Bits | Name | Description | Context | Dependencies |
|---|---|---|---|---|
| TBD | `option_pq_channels` (placeholder name) | Node supports the channel type of this document | IN | `option_channel_type`, `option_simple_close`, and the turn protocol of [turn-protocol.md](turn-protocol.md) (the dependencies other than the turn protocol are those PR 1330 gives its own bit, provisional here) |

- **FB1.** A channel of this type MUST be opened with explicit channel type
  negotiation, as PR 1330 requires of its type.
- **FB2.** The channel type names the channel's signature mode: ECC, PQC or
  hybrid ([section 15](#15-signature-modes)). How the mode is encoded in
  `channel_type`, and whether it may change during the channel's life, is not
  specified (open point 17.11).

Throughout this document the channel type is assumed negotiated, and unless a
sentence says otherwise the mode is hybrid.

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
  byte, values not assigned.
- **BL3.** In a leaf of either version, script evaluation is BIP 342's, with
  the opcodes used below: `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`,
  `OP_CHECKSEQUENCEVERIFY`, `OP_CHECKLOCKTIMEVERIFY`, `OP_SHA256`, `OP_SIZE`,
  `OP_EQUAL` and `OP_EQUALVERIFY`.
- **BL4.** In an ECC leaf, `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` check a P-521
  Schnorr signature against a P-521 key.
- **BL5.** In a PQC leaf, they check a SHRINCS signature against a 48-byte
  SHRINCS key, stateful or stateless: a verifier accepts either (design draft).
  The combined funding leaf further assumes that in a PQC leaf the same opcodes
  check a P-521 signature when the key is a P-521 key. The proposal describes a
  hybrid as a kind of signature in a PQC leaf, not as separate checks, so this
  assumption is the weakest in the document (open point 17.2).
- **BL6.** A signature signs the base layer's signature hash of the spending
  transaction for the input and the leaf being spent, and a signature made for
  one leaf is not valid in another, as in BIP 342. The sighash flags of PR 1330
  are assumed to exist for both leaf versions. The design draft lists the
  sighash flags for SHRINCS signatures as unknown.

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

- **BL7.** The witness of a spend is the items the leaf script consumes, then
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
Provisional: the base-layer proposal has not fixed an encoding, and the design
draft's size tables assume a 67-byte key in scripts.

**MuSig2 over P-521.** The libp521 draft gives a 67-byte individual public key,
a 66-byte aggregate x-only key, a 134-byte public nonce pair, a 66-byte partial
signature and a 132-byte final signature that verifies as an ordinary P-521
Schnorr signature. Its algorithms carry BIP 327's names: `KeySort`, `KeyAgg`,
`NonceGen`, `NonceAgg`, `Sign`, `PartialSigVerify` and `PartialSigAgg`. The
draft omits key tweaks, which this channel type does not need, since the
aggregate key sits in a leaf and is not tweaked. The draft is experimental and
unreviewed, and makes no claim that the BIP 327 security argument carries over.
This channel type depends on that work (open point 17.3).

A partial signature with its signing nonce is the type
`partial_signature_with_nonce`: the 66-byte partial signature, then the
134-byte public nonce, 200 bytes (arithmetic from the draft's sizes; the design
draft says "about 200").

**Tweak derivation.** The per-commitment keys of the ECC half are derived as in
BOLT 3, on P-521. The derivations need a hash to a 521-bit scalar, which no
document specifies (open point 17.3). A derived key enters a script as its
66-byte x coordinate.

### 4.5 Nonces

The terms are the simple taproot channels BOLT's. A node's *verification
nonce* for its own commitment *k* is sent ahead of time, and the peer uses it
to sign commitment *k*. A node's *signing nonce* is made when it signs the
peer's commitment and travels with the partial signature. A node completes its
own commitment's signature, with the secret half of its verification nonce,
only to broadcast.

Under the turn protocol one commitment is in flight at a time, so one
verification nonce each way per turn is enough (design draft, "The update
protocol").

## 5. Keys

Each node has two sets of channel keys (design draft, "Keys").

| Purpose | ECC half (P-521) | PQC half (SHRINCS) |
|---|---|---|
| Funding | `funding_pubkey`, in the MuSig2 key | `pq_funding_key`, fixed until the next splice |
| Revocation | `revocation_basepoint`, tweaked per commitment | `pq_revocation_key`, fixed. Revocation is by hash |
| Delayed payment | `delayed_payment_basepoint`, tweaked | `pq_delayed_key`, fixed |
| HTLC | `htlc_basepoint`, tweaked | `pq_htlc_key`, fresh for each commitment |
| Payment (`to_remote`) | `payment_basepoint`, static | `pq_payment_key`, fixed |

### 5.1 The ECC half

- **KY1.** The ECC keys are PR 1330's key set on P-521. For a commitment with
  per-commitment point `per_commitment_point`, the keys `local_delayedpubkey`,
  `local_htlcpubkey`, `remote_htlcpubkey` and `revocation_pubkey` are derived
  as BOLT 3 derives them, with the hash to a scalar of section 4.4.
  `remotepubkey` is the remote node's `payment_basepoint`, untweaked.
- **KY2.** The per-commitment secret and its shachain are BOLT 3's, unchanged.
  The per-commitment point is the secret, read as a scalar, times the P-521
  generator. How a 32-byte secret becomes a P-521 scalar is part of the
  unspecified derivation (open point 17.3). Provisional.

### 5.2 The PQC half

- **KY3.** `pq_funding_key`, `pq_revocation_key`, `pq_delayed_key` and
  `pq_payment_key` are sent once, when the channel opens, and MUST NOT change
  while the funding output is unspent.
- **KY4.** `pq_funding_key` is a stateful SHRINCS key. Leaf *n* signs the
  peer's commitment number *n* and nothing else ([section
  12](#12-the-commitment-number-as-the-leaf-index)).
- **KY5.** `pq_delayed_key`, `pq_payment_key` and `pq_revocation_key` sign only
  when a commitment is on chain. A node SHOULD sign with them statefully, and
  MUST sign statelessly if it may have lost the state of the key.
- **KY6.** **Revocation is by hash.** For each commitment the owner has a
  `per_commitment_hash`:

  ```text
  per_commitment_hash = SHA256(per_commitment_secret)
  ```

  The PQC revocation leaf of every output of that commitment is

  ```text
  OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY
  <remote_pq_revocation_key> OP_CHECKSIG
  ```

  where `remote_pq_revocation_key` is the fixed `pq_revocation_key` of the node
  that does not own the commitment. Only that node can use the leaf, because
  its signature is required, and only after the owner has revealed the secret
  in `revoke_and_ack`.
- **KY7.** The signer of a commitment needs the owner's `per_commitment_hash`
  before it signs, as it needs the per-commitment point. The design draft does
  not say how it gets there. Provisional: it travels where BOLT 2 sends the
  per-commitment point, in the TLV `per_commitment_hash` ([section
  10](#10-messages)).
- **KY8.** **The HTLC key is fresh for each commitment.** The node that signs a
  commitment generates a new stateful SHRINCS key for it, `pq_htlc_key`, with a
  tree just large enough for the HTLCs in that commitment, and sends the public
  key in `commitment_signed`. Each leaf signs at most one message. In the
  commitment's scripts this key is `remote_pq_htlc_key`.
- **KY9.** The signer MUST derive that key so that a retransmission of the
  commitment produces the same key and the same signatures, and so that a
  different commitment at the same number cannot reuse a leaf. The design draft
  derives it from a channel seed, the commitment number and a hash of the
  transactions it signs. Those transactions spend outputs whose scripts contain
  the key, so the hash cannot be over the transaction ids. What exactly is
  hashed is not specified (open point 17.5). The derivation is local and the
  peer cannot check it.
- **KY10.** The owner of a commitment also has an HTLC key in its scripts,
  `local_pq_htlc_key`, with which it signs its own second-level transactions
  when it broadcasts. The design draft says the PQC HTLC leaves use
  `pq_htlc_key` for both parties and does not say what the owner's key is or
  how the signer learns it. Provisional: the owner sends the key for its next
  commitment ahead of time, as `next_pq_htlc_key`, in the messages that carry
  the next `per_commitment_hash`. The owner chooses the size of its tree.

### 5.3 Nonces

- **KY11.** A node MUST NOT use a MuSig2 secret nonce for two different
  signing sessions. A node that owns commitment *k* MUST complete at most one
  partial signature for *k*.
- **KY12.** A node SHOULD derive its verification nonce for commitment *k*
  deterministically from a secret and *k*, as the simple taproot channels BOLT
  recommends with its counter-based scheme, so that it stores no secret nonce
  and so that it sends the same nonce for *k* after a reconnection (rule MC8).
  A signing nonce MUST NOT be derived that way, since its partial signature
  depends on the peer's nonce (design draft, variants section, which states
  the argument for second-level nonces).

## 6. The funding output

The funding tree has exactly three leaves (design draft, "The funding output",
an owner's ruling).

```mermaid
flowchart TD
    root["Funding output: merkle_root"]
    ecc["funding_ecc, ECC leaf<br/>P_agg OP_CHECKSIG"]
    n1["branch"]
    pqc["funding_pqc, PQC leaf<br/>pq_funding_1 OP_CHECKSIGVERIFY<br/>pq_funding_2 OP_CHECKSIG"]
    both["funding_combined, PQC leaf<br/>P_agg OP_CHECKSIGVERIFY<br/>pq_funding_1 OP_CHECKSIGVERIFY<br/>pq_funding_2 OP_CHECKSIG"]
    root --> ecc
    root --> n1
    n1 --> pqc
    n1 --> both
```

- **FO1.** `P_agg` is the 66-byte aggregate key
  `KeyAgg(KeySort(funding_pubkey_a, funding_pubkey_b))` of the two nodes'
  P-521 `funding_pubkey`s, untweaked.
- **FO2.** `pq_funding_1` and `pq_funding_2` are the two nodes'
  `pq_funding_key`s, ordered as byte strings, lesser first. Provisional: the
  design draft names them A and B without saying which is which, and BOLT 3
  orders the two funding keys of its script the same way.
- **FO3.** The three leaf scripts are:

  ```text
  funding_ecc:
      <P_agg> OP_CHECKSIG

  funding_pqc:
      <pq_funding_1> OP_CHECKSIGVERIFY
      <pq_funding_2> OP_CHECKSIG

  funding_combined:
      <P_agg> OP_CHECKSIGVERIFY
      <pq_funding_1> OP_CHECKSIGVERIFY
      <pq_funding_2> OP_CHECKSIG
  ```

- **FO4.** `funding_ecc` is an ECC leaf. `funding_pqc` is a PQC leaf.
  `funding_combined` is a PQC leaf, under assumption BL5. Provisional: the
  design draft does not name the combined leaf's version.
- **FO5.** The root is

  ```text
  funding_root = branch(ecc(funding_ecc),
                        branch(pqc(funding_pqc), pqc(funding_combined)))
  ```

  The ECC leaf sits one level above the other two, so the path used most has
  the shortest proof. The tree has no other leaf, so the root follows from the
  four funding keys alone. pq-lightning-gossip's funding-key proof recomputes
  it from those keys (its `docs/spec/pq-gossip.md`, "The funding-key proof").
- **FO6.** The funding output script is `<pq_version> <funding_root>`.

The ECC half of a commitment signature spends `funding_ecc` and the PQC half
spends `funding_pqc` (design draft, "Signature modes"). No signature this
document exchanges spends `funding_combined`, and when a channel uses that leaf
is not decided (open point 17.2).

## 7. Commitment transaction

In this section and the next two, *local* is the node that owns the commitment
and may broadcast it, and *remote* is the node that signs it, as in BOLT 3.

- **CT1.** The commitment transaction is version 3 and pays zero fee (design
  draft, from PR 1330).
- **CT2.** It has one input, the funding output. Its locktime and the input's
  sequence encode the obscured commitment number as in BOLT 3. Provisional: the
  obscuring factor is BOLT 3's hash over the two `payment_basepoint`s, taken
  over their 67-byte encodings. What a channel with no ECC keys uses is not
  specified (open point 17.11).
- **CT3.** Its outputs are `to_local`, `to_remote`, one output for each
  untrimmed HTLC, and the anchor, each present under BOLT 3's and PR 1330's
  conditions and ordered as BOLT 3 orders them.
- **CT4.** An HTLC is trimmed when its amount is below the owner's
  `dust_limit_satoshis`. HTLC transactions pay no fee, so the fee rate plays no
  part (PR 1330's text on trimming). The dust limit of the new output type is
  not known (open point 17.1).
- **CT5.** There is no `update_fee`, and `feerate_per_kw` is 0 (turn protocol,
  rule G3, and PR 1330).

Every tree below, other than the funding tree, has the same shape. The ECC
leaves form one subtree, the PQC leaves form another, and the root is the
branch of the two:

```text
root = branch(ecc_half, pqc_half)
```

The design draft takes four-leaf trees at depth 2 and says the shape of the
six-leaf HTLC tree is not fixed. The grouping by half is provisional.

### 7.1 `to_local`

| Leaf | Version | Script |
|---|---|---|
| `to_local_delay_ecc` | ECC | `<local_delayedpubkey> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| `to_local_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `to_local_delay_pqc` | PQC | `<local_pq_delayed_key> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| `to_local_revoke_pqc` | PQC | `OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **CT6.** The root is

  ```text
  to_local_root = branch(
      branch(ecc(to_local_delay_ecc), ecc(to_local_revoke_ecc)),
      branch(pqc(to_local_delay_pqc), pqc(to_local_revoke_pqc)))
  ```

  All four leaves are at depth 2.

```mermaid
flowchart TD
    root["to_local: merkle_root"]
    e["ECC half"]
    p["PQC half"]
    de["delay, ECC<br/>local_delayedpubkey, to_self_delay"]
    re["revocation, ECC<br/>revocation_pubkey"]
    dp["delay, PQC<br/>local pq_delayed_key, to_self_delay"]
    rp["revocation, PQC<br/>per_commitment_hash, remote pq_revocation_key"]
    root --> e
    root --> p
    e --> de
    e --> re
    p --> dp
    p --> rp
```

The delay scripts are PR 1330's `to_delay_script`. PR 1330 spends the
revocation by key path with the revocation key as the internal key. Here it is
a leaf.

### 7.2 `to_remote`

| Leaf | Version | Script |
|---|---|---|
| `to_remote_ecc` | ECC | `<remotepubkey> OP_CHECKSIG` |
| `to_remote_pqc` | PQC | `<remote_pq_payment_key> OP_CHECKSIG` |

- **CT7.** The root is `branch(ecc(to_remote_ecc), pqc(to_remote_pqc))`.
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
1330's version 3 forms, with one change that applies to both versions: the
scripts check `OP_SHA256 <payment_hash>` in full where PR 1330 checks
`OP_HASH160 <RIPEMD160(payment_hash)>`. A 160-bit hash leaves about 80 bits
against a quantum preimage search (design draft).

| Leaf | Version | Script |
|---|---|---|
| `offered_timeout_ecc` | ECC | `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` |
| `offered_success_ecc` | ECC | `<remote_htlcpubkey> OP_CHECKSIGVERIFY OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUAL` |
| `htlc_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `offered_timeout_pqc` | PQC | `<local_pq_htlc_key> OP_CHECKSIGVERIFY <remote_pq_htlc_key> OP_CHECKSIG` |
| `offered_success_pqc` | PQC | `<remote_pq_htlc_key> OP_CHECKSIGVERIFY OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUAL` |
| `htlc_revoke_pqc` | PQC | `OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **HT1.** The root is

  ```text
  offered_htlc_root = branch(
      branch(branch(ecc(offered_timeout_ecc), ecc(offered_success_ecc)),
             ecc(htlc_revoke_ecc)),
      branch(branch(pqc(offered_timeout_pqc), pqc(offered_success_pqc)),
             pqc(htlc_revoke_pqc)))
  ```

  The timeout and success leaves are at depth 3 and the revocation leaves at
  depth 2. Provisional.

```mermaid
flowchart TD
    root["HTLC output: merkle_root"]
    e["ECC half"]
    p["PQC half"]
    e2["branch"]
    p2["branch"]
    te["timeout, ECC"]
    se["success, ECC"]
    re["revocation, ECC"]
    tp["timeout, PQC"]
    sp["success, PQC"]
    rp["revocation, PQC"]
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

| Leaf | Version | Script |
|---|---|---|
| `received_timeout_ecc` | ECC | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <cltv_expiry> OP_CHECKLOCKTIMEVERIFY` |
| `received_success_ecc` | ECC | `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUALVERIFY <local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` |
| `htlc_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `received_timeout_pqc` | PQC | `<remote_pq_htlc_key> OP_CHECKSIGVERIFY <cltv_expiry> OP_CHECKLOCKTIMEVERIFY` |
| `received_success_pqc` | PQC | `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUALVERIFY <local_pq_htlc_key> OP_CHECKSIGVERIFY <remote_pq_htlc_key> OP_CHECKSIG` |
| `htlc_revoke_pqc` | PQC | `OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **HT2.** The root has the shape of HT1, with the received leaves in place of
  the offered ones.
- **HT3.** The remote node spends `offered_success_pqc` and
  `received_timeout_pqc` directly, with a signature of `remote_pq_htlc_key`,
  the key whose leaves also sign the owner's second-level transactions. A leaf
  of that key MUST NOT sign two different messages. The design draft does not
  say which leaf signs a direct spend, or whether the tree holds leaves for it
  (open point 17.5).

## 8. Second-level HTLC transactions

The second level is kept in both halves. Without it the HTLC timeout and the
revocation delay cannot be separated (design draft, variants section).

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
  the same shape (rule CT6): the two delay leaves with `local_delayedpubkey`
  and `local_pq_delayed_key`, and the two revocation leaves.
- **HT6.** A second-level transaction is spent with two plain signatures in
  each half: the remote node's and the owner's. The remote node's signature
  uses `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` (design draft, from PR 1330). In
  the ECC half the keys are `remote_htlcpubkey` and `local_htlcpubkey`. In the
  PQC half they are `remote_pq_htlc_key` and `local_pq_htlc_key`.
- **HT7.** The ECC and PQC signatures are over the same transactions. A
  witness is not part of a transaction id, so a second-level transaction signed
  for a commitment is valid whichever leaf spent the funding output (design
  draft).

The design draft sketches a variant that replaces the two ECC signatures with
one MuSig2 signature. It is a sketch and is not adopted.

## 9. Witnesses

Each witness is the stack of rule BL7. `<proof>` is the proof of the leaf
named. Where a script has `OP_CHECKSEQUENCEVERIFY`, the input's sequence MUST
be `to_self_delay`. The remote node's direct timeout spend sets the
transaction's locktime to at least `cltv_expiry`.

### 9.1 Funding output

| Spend | Leaf | Witness items before the script |
|---|---|---|
| ECC | `funding_ecc` | `<musig2_sig>` |
| PQC | `funding_pqc` | `<pq_sig_2> <pq_sig_1>` |
| Combined | `funding_combined` | `<pq_sig_2> <pq_sig_1> <musig2_sig>` |

`musig2_sig` is the 132-byte aggregate of the two partial signatures, and
`pq_sig_1` and `pq_sig_2` are the SHRINCS signatures of `pq_funding_1` and
`pq_funding_2`.

### 9.2 Commitment outputs

| Spend | Leaf | Witness items before the script |
|---|---|---|
| `to_local` after the delay, ECC | `to_local_delay_ecc` | `<local_delayedsig>` |
| `to_local` after the delay, PQC | `to_local_delay_pqc` | `<local_pq_delayed_sig>` |
| `to_local` revoked, ECC | `to_local_revoke_ecc` | `<revocation_sig>` |
| `to_local` revoked, PQC | `to_local_revoke_pqc` | `<remote_pq_revocation_sig> <per_commitment_secret>` |
| `to_remote`, ECC | `to_remote_ecc` | `<remote_sig>` |
| `to_remote`, PQC | `to_remote_pqc` | `<remote_pq_payment_sig>` |
| Anchor | none | empty |

### 9.3 HTLC outputs

| Spend | Leaf | Witness items before the script |
|---|---|---|
| Offered, timeout, by HTLC-timeout, ECC | `offered_timeout_ecc` | `<remote_htlcsig> <local_htlcsig>` |
| Offered, timeout, by HTLC-timeout, PQC | `offered_timeout_pqc` | `<remote_pq_htlcsig> <local_pq_htlcsig>` |
| Offered, success, by the remote node, ECC | `offered_success_ecc` | `<payment_preimage> <remote_htlcsig>` |
| Offered, success, by the remote node, PQC | `offered_success_pqc` | `<payment_preimage> <remote_pq_htlcsig>` |
| Received, success, by HTLC-success, ECC | `received_success_ecc` | `<remote_htlcsig> <local_htlcsig> <payment_preimage>` |
| Received, success, by HTLC-success, PQC | `received_success_pqc` | `<remote_pq_htlcsig> <local_pq_htlcsig> <payment_preimage>` |
| Received, timeout, by the remote node, ECC | `received_timeout_ecc` | `<remote_htlcsig>` |
| Received, timeout, by the remote node, PQC | `received_timeout_pqc` | `<remote_pq_htlcsig>` |
| HTLC output revoked, ECC | `htlc_revoke_ecc` | `<revocation_sig>` |
| HTLC output revoked, PQC | `htlc_revoke_pqc` | `<remote_pq_revocation_sig> <per_commitment_secret>` |

The two-signature witnesses are PR 1330's
`<remotehtlcsig> <localhtlcsig>` order. The second-level output is spent with
the `to_local` witnesses of section 9.2.

### 9.4 Sizes

The design draft's section "Witness sizes for each spend" computes the witness
of every spend above. Its figures are arithmetic on assumed scripts and
encodings, and no transaction has been built. The table copies a subset. The
design draft has every row.

| Spend | Witness bytes | vB |
|---|---:|---:|
| Funding, ECC leaf | 238 | 60 |
| Funding, PQC leaf, stateful | 1,880 | 470 |
| Funding, combined leaf, stateful | 2,082 | 521 |
| Funding, PQC leaf, stateless | 11,728 | 2,932 |
| Offered HTLC by HTLC-timeout, ECC | 504 | 126 |
| Offered HTLC by HTLC-timeout, PQC | 1,416 | 354 |
| Received HTLC by HTLC-success, ECC | 576 | 144 |
| Received HTLC by HTLC-success, PQC | 1,488 | 372 |
| `to_local` revoked, ECC | 270 | 68 |
| `to_local` revoked, PQC | 737 | 185 |

Those figures differ from this document's forms in two ways, both by
arithmetic and neither recomputed in a table. They assume a 67-byte P-521 key,
and this document uses a 66-byte key, so each P-521 key in a script is one byte
smaller. They take all six HTLC leaves at depth 3, and under rule HT1 the two
revocation leaves are at depth 2, so an HTLC revocation proof is 32 bytes
shorter than the design draft's rows for it. A fixed key that has lost its
state signs statelessly, and its 548 bytes become 5,777 (design draft).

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
| 2 | `partial_signature_with_nonce` | `66*byte` partial signature, `134*byte` public nonce | `funding_created`, `funding_signed`, `commitment_signed` |
| 4 | `next_local_nonce` | `134*byte` public nonce | `open_channel`, `accept_channel`, `channel_ready` |
| 6 | `partial_signature` | `66*byte` partial signature | `closing_sig` (inside its own TLVs) |
| 8 | `shutdown_nonce` | `134*byte` public nonce | `shutdown` |
| 22 | `next_local_nonces` | a list of entries, each `32*byte` `funding_txid` and `134*byte` public nonce | `revoke_and_ack`, `channel_reestablish` |
| 40 | `p521_channel_keys` | six `point521`, 67 bytes each: `funding_pubkey`, `revocation_basepoint`, `payment_basepoint`, `delayed_payment_basepoint`, `htlc_basepoint`, `first_per_commitment_point` | `open_channel`, `accept_channel` |
| 42 | `pq_channel_keys` | four `48*byte` keys: `pq_funding_key`, `pq_revocation_key`, `pq_delayed_key`, `pq_payment_key`, then `byte` `pq_funding_depth` | `open_channel`, `accept_channel` |
| 44 | `per_commitment_hash` | `32*byte` | `open_channel`, `accept_channel` (first), `channel_ready`, `revoke_and_ack` (next) |
| 46 | `next_pq_htlc_key` | `48*byte` | `channel_ready`, `revoke_and_ack` |
| 48 | `next_per_commitment_point521` | `point521` | `channel_ready`, `revoke_and_ack` |
| 50 | `pq_commitment_signature` | a SHRINCS signature, variable length | `funding_created`, `funding_signed`, `commitment_signed` |
| 52 | `pq_htlc_key` | `48*byte` | `commitment_signed` |
| 54 | `p521_htlc_signatures` | `num*132*byte` | `commitment_signed` |
| 56 | `pq_htlc_signatures` | a list of entries, each `u16` length and a SHRINCS signature | `commitment_signed` |

BOLT 2's fixed fields that hold a secp256k1 point or signature have no meaning
in this channel type. Provisional: a sender sets each such field to zero bytes
and a receiver ignores it, as the simple taproot channels BOLT does with the
`signature` field. The fields are the six points of `open_channel` and
`accept_channel`, `second_per_commitment_point` of `channel_ready`,
`next_per_commitment_point` of `revoke_and_ack`, `signature` of
`funding_created`, `funding_signed` and `commitment_signed`, and
`my_current_per_commitment_point` of `channel_reestablish`. Whether the channel
type should define new messages instead is open (open point 17.13).

In the requirements below, "the ECC fields" are types 2, 4, 22, 40, 48 and 54,
and "the PQC fields" are types 42, 44, 46, 50, 52 and 56. In ECC mode the PQC
fields are absent, and in PQC mode the ECC fields are absent ([section
15](#15-signature-modes)). The requirements are written for hybrid mode.

### 10.2 The funding flow

```mermaid
sequenceDiagram
    participant O as Opener
    participant A as Accepter
    O->>A: open_channel (p521_channel_keys, pq_channel_keys, per_commitment_hash, next_local_nonce)
    A->>O: accept_channel (the same four fields)
    Note over O: build the funding output and A's commitment 0
    O->>A: funding_created (partial_signature_with_nonce, pq_commitment_signature by leaf 0)
    Note over A: verify both halves, build O's commitment 0
    A->>O: funding_signed (partial_signature_with_nonce, pq_commitment_signature by leaf 0)
    Note over O: verify both halves, broadcast the funding transaction
    O->>A: channel_ready (next point, hash, key and nonce for commitment 1)
    A->>O: channel_ready (next point, hash, key and nonce for commitment 1)
    Note over O,A: the node with the lesser node id holds the first turn (G1)
```

### 10.3 `open_channel` and `accept_channel`

Each carries `p521_channel_keys`, `pq_channel_keys`, `per_commitment_hash` and
`next_local_nonce`.

The sender:

- **MO1.** MUST set `p521_channel_keys` to its six P-521 points and
  `pq_channel_keys` to its four fixed SHRINCS keys.
- **MO2.** MUST set `pq_funding_depth` to the depth of its `pq_funding_key`
  tree ([section 12](#12-the-commitment-number-as-the-leaf-index)).
- **MO3.** MUST set `per_commitment_hash` to the SHA-256 of the per-commitment
  secret of its commitment 0.
- **MO4.** MUST set `next_local_nonce` to its verification nonce for its
  commitment 0, made with `NonceGen`.
- **MO5.** MUST set `feerate_per_kw` to 0 and MUST NOT set the
  `announce_channel` bit unless the gossip of pq-lightning-gossip is in use
  (PR 1330 forbids the bit outright for its type. Provisional).
- **MO6.** MUST NOT set `max_accepted_htlcs` above 114, PR 1330's limit for
  version 3 transactions. A lower limit of about 80 follows from the message
  size if `commitment_signed` is not split (design draft, arithmetic), and the
  final value is not decided (open point 17.8).

The receiver MUST fail the channel if:

- **MO7.** any of the four fields is absent, a `point521` is not a valid P-521
  point, the two nonce points of `next_local_nonce` are not valid points, or a
  field has the wrong length.
- **MO8.** `feerate_per_kw` is not 0, or `max_accepted_htlcs` is greater than
  114.
- **MO9.** the two `funding_pubkey`s are equal, or the two `pq_funding_key`s
  are equal. (The libp521 draft's `KeyAgg` rejects duplicate keys. The second
  half is provisional, so that rule FO2's order is defined.)

A receiver MAY refuse a `pq_funding_depth` it considers too small or too large.
What depths a node must accept is not specified (open point 17.6).

### 10.4 `funding_created` and `funding_signed`

Each carries `partial_signature_with_nonce` and `pq_commitment_signature`, for
the receiver's commitment 0.

The sender:

- **MF1.** MUST compute `P_agg` (rule FO1), the funding root (rule FO5) and
  the receiver's commitment 0.
- **MF2.** MUST make a signing nonce, aggregate it with the receiver's
  `next_local_nonce` using `NonceAgg`, and sign the receiver's commitment 0
  with `Sign`, for a spend of the leaf `funding_ecc`. It MUST send the partial
  signature and its signing nonce in `partial_signature_with_nonce`.
- **MF3.** MUST sign the receiver's commitment 0 with leaf 0 of its
  `pq_funding_key`, for a spend of the leaf `funding_pqc`, and send the
  signature in `pq_commitment_signature`.
- **MF4.** MUST persist what it signed before it sends the message, as rule S2
  of the turn protocol requires of every commitment signature. (The turn
  protocol's rules begin at height 0 after funding. Applying S2 to funding is
  provisional.)

The receiver:

- **MF5.** MUST fail the channel if either field is absent.
- **MF6.** MUST verify the partial signature with `PartialSigVerify`, against
  the aggregate of its own verification nonce and the sender's signing nonce,
  and MUST verify `pq_commitment_signature` under the sender's
  `pq_funding_key`, over its own commitment 0. If either fails it MUST fail the
  channel.
- **MF7.** The opener MUST NOT broadcast the funding transaction before MF6
  succeeds for `funding_signed`.

### 10.5 `channel_ready`

It carries `next_per_commitment_point521`, `per_commitment_hash`,
`next_pq_htlc_key` and `next_local_nonce`, all for the sender's commitment 1.

- **MR1.** The sender MUST set the four fields for its commitment 1:
  the per-commitment point, the SHA-256 of the per-commitment secret, its own
  HTLC key (rule KY10) and its verification nonce.
- **MR2.** The receiver MUST fail the channel if a field is absent or
  malformed.

### 10.6 `commitment_signed`

It carries `partial_signature_with_nonce`, `p521_htlc_signatures`,
`pq_commitment_signature`, `pq_htlc_key` and `pq_htlc_signatures`, for the
receiver's commitment at its current height plus one. When a node may send it
is the turn protocol's rules C1 to C3.

The sender:

- **MC1.** MUST set the fixed `signature` field to zero bytes and `num_htlcs`
  to 0. The HTLC signatures do not fit BOLT 2's 64-byte `htlc_signature`.
  Provisional.
- **MC2.** MUST sign the receiver's commitment with a MuSig2 partial
  signature as in MF2, using the receiver's verification nonce for that height
  and a fresh signing nonce.
- **MC3.** MUST sign the receiver's commitment number *n* with leaf *n* of its
  `pq_funding_key` (turn protocol, rule C4), for a spend of `funding_pqc`.
- **MC4.** MUST generate the `pq_htlc_key` for this commitment (rules KY8 and
  KY9) and send its public key.
- **MC5.** MUST send, for each untrimmed HTLC of the receiver's commitment, in
  the order of the commitment's HTLC outputs, one P-521 signature by its
  `htlcpubkey` in `p521_htlc_signatures` and one SHRINCS signature by this
  commitment's `pq_htlc_key` in `pq_htlc_signatures`. Each signs the HTLC's
  second-level transaction with `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`. Each
  SHRINCS signature MUST use a different leaf.
- **MC6.** MUST persist per rule S2 before it sends the message (turn
  protocol, rule C5).
- **MC7.** MUST keep the message within 65,535 bytes. One message holds
  roughly 80 HTLCs with stateful HTLC signatures (design draft, arithmetic).
  Whether the limit on HTLCs is lowered or the message is split is not decided
  (open point 17.8).
- **MC8.** When it retransmits a `commitment_signed`, MUST send the bytes it
  sent before (turn protocol, rules C4, E3 and E4). It MUST NOT sign again
  with a new signing nonce. This departs from the simple taproot channels
  BOLT, which signs again after a reconnection. For it to work the receiver's
  verification nonce for that height must not change across the reconnection
  (rule KY12). Provisional: this is the flow proposed on the
  [chansig page](../wiki/implementation/chansig.md) and not yet ruled on (open
  point 17.3).

The receiver:

- **MC9.** MUST fail the channel if a field is absent, if the two signature
  lists do not each have one entry for each untrimmed HTLC of the commitment it
  computes, or if `pq_htlc_key` is not 48 bytes.
- **MC10.** MUST verify as [section 11](#11-what-is-signed-on-each-update)
  says, which is rule C7 of the turn protocol stated over these fields. If any
  check fails it MUST fail the channel and MUST NOT revoke.

### 10.7 `revoke_and_ack`

It carries BOLT 2's `per_commitment_secret` for the commitment it revokes, and
`next_per_commitment_point521`, `per_commitment_hash`, `next_pq_htlc_key` and
`next_local_nonces` for the sender's next commitment that the peer has no
values for: when it revokes commitment *k*, the values are for commitment
*k* + 2, as BOLT 2 does with `next_per_commitment_point`. When a node sends it
is the turn protocol's rules R1 to R3.

The sender:

- **MV1.** MUST set `per_commitment_secret` as in BOLT 2.
- **MV2.** MUST set the four next-commitment fields. `next_local_nonces` has
  one entry for each active funding transaction, which without splicing is one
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
E2), and `next_local_nonces`.

- **ME1.** The sender MUST set `next_local_nonces` to its verification nonce
  for the commitment numbered `next_commitment_number`, and it MUST be the
  nonce it sent for that commitment before (rules KY12 and MC8). Provisional.
- **ME2.** The receiver MUST fail the channel if `next_local_nonces` is absent
  or malformed.
- **ME3.** What is retransmitted, and by whom, is the turn protocol's table of
  rules E3 to E7. A retransmitted `revoke_and_ack` or `commitment_signed` is
  the original message.

Data loss recovery, BOLT 2's `your_last_per_commitment_secret` and
`my_current_per_commitment_point`, is not specified (turn protocol, section
11, and open point 17.10).

### 10.9 `shutdown`, `closing_complete` and `closing_sig`

See [section 13](#13-cooperative-close).

## 11. What is signed on each update

`commitment_signed` carries, for the receiver's new commitment (design draft,
"What is signed on each update"):

| Signature | Key | Count | Size each | Field |
|---|---|---:|---:|---|
| MuSig2 partial signature and nonce | P-521 funding key | 1 | 200 | `partial_signature_with_nonce` |
| HTLC signatures, ECC leaves | P-521 HTLC key | N | 132 | `p521_htlc_signatures` |
| Commitment signature, PQC leaf | `pq_funding_key`, leaf *n* | 1 | about 855 stateful, 5,777 stateless | `pq_commitment_signature` |
| `pq_htlc_key` for this commitment | | 1 | 48 | `pq_htlc_key` |
| HTLC signatures, PQC leaves | this commitment's `pq_htlc_key` | N | about 645 | `pq_htlc_signatures` |

N is the number of untrimmed HTLCs. The sizes are the design draft's
arithmetic, except the 200, which is the sum of the libp521 draft's 66 and
134. The stateful sizes assume a balanced tree, depth 20 for the funding key
and depth 7 for an HTLC key.

- **SG1.** The ECC and PQC signatures are over the same transactions: one
  commitment transaction, and one second-level transaction for each untrimmed
  HTLC.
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
     `pq_htlc_key` in the PQC HTLC leaves, and computes the second-level
     transactions.
  3. The partial signature verifies over the commitment, for the leaf
     `funding_ecc`, under the nonces of rule MF6.
  4. Each signature in `p521_htlc_signatures` verifies over its second-level
     transaction under the sender's `htlcpubkey`.
  5. `pq_commitment_signature` verifies over the commitment, for the leaf
     `funding_pqc`, under the sender's `pq_funding_key`.
  6. Each signature in `pq_htlc_signatures` verifies over its second-level
     transaction under the sender's `pq_htlc_key`.

  The order of checks 3 to 6 does not change the outcome. A state for which
  the PQC half is missing or invalid is not a state (design draft, and
  property P3 of the turn protocol).
- **SG4.** The receiver computes the commitment itself, so a signature over a
  different update set fails checks 3 and 5. This is how rule E8 of the turn
  protocol is enforced.

The reference code checks one more thing in check 5: `pqsig.Verify` requires
that a stateful signature name the tree depth the channel fixed and the leaf
whose index is the commitment number. Whether that is a rule of this spec is
open, as is how a stateless signature, which names no leaf, is tied to its
height (turn protocol, section 11, and open point 17.7).

The digest the ledger and `chansig` sign is a stand-in for the transactions of
rule SG1. `chansig` signs a tagged hash of a half number, the height and a
32-byte digest, with a placeholder tag. On chain each signature must be over
the base layer's signature hash (rule BL6). How the two are reconciled is open
(open point 17.4).

## 12. The commitment number as the leaf index

- **LF1.** Leaf *n* of a node's `pq_funding_key` signs the peer's commitment
  number *n*, starting with commitment 0 during funding. There is no separate
  counter (turn protocol, section 2 and rule C4, an owner's ruling).
- **LF2.** A leaf MUST NOT sign two different messages. The turn protocol
  gives this from rule S2 (persist before the signature is released), from
  exact replay (rules E3, E4 and E8) and from rule E7. It assumes a completed
  write is never lost (open point 17.9).
- **LF3.** The tree's depth is fixed when the key is made and is the
  `pq_funding_depth` of rule MO2. A balanced tree of depth *d* covers
  commitment numbers 0 to 2^*d* - 1. Depth 20 has about a million leaves and a
  signature of about 855 bytes, and depth 16 has 65,536 leaves (design draft).
  BOLT 2's commitment numbers range to 2^48, which no tree covers.
- **LF4.** Once the commitment number passes the last leaf, the channel
  splices to fresh funding keys or signs statelessly (design draft). Which
  happens, who decides, and how the peer learns of it is not specified, and
  this document adds no rule (open point 17.6). In the reference code the
  signer refuses and the channel stalls.
- **LF5.** A stateless signature under `pq_funding_key` is valid to a base-layer
  verifier at any commitment number. The design draft recommends stateful
  signing by default, and stateless signing after the last leaf and after any
  restore from a backup. The reference state machine never asks for a stateless
  signature.
- **LF6.** After a splice to fresh funding keys a new tree starts at leaf 0
  while commitment numbers continue, so the mapping needs an offset or another
  rule (open point 17.6).
- **LF7.** Nothing other than a commitment has a leaf. A channel announcement
  and a closing transaction have no commitment number (open points 17.14 and
  17.15).

## 13. Cooperative close

The base is PR 1330's use of `shutdown`, `closing_complete` and `closing_sig`.

- **CL1.** While ECC leaves are enabled, a closing transaction spends the
  funding output through `funding_ecc` with one MuSig2 signature. The messages
  are PR 1330's with P-521 sizes: `shutdown` carries `shutdown_nonce`, 134
  bytes. `closing_complete` carries a `partial_signature_with_nonce`, 200
  bytes, in PR 1330's TLV types 5, 6 and 7. `closing_sig` carries a 66-byte
  partial signature in the same types and `next_closee_nonce`, 134 bytes, in
  type 22. The nonce rotation is PR 1330's. The lengths are arithmetic from
  the libp521 draft's sizes.
- **CL2.** In hybrid mode a closing transaction carries the ECC signature
  only. Provisional: the design draft requires both halves on every state
  update and does not say whether a closing transaction, which is not a state
  update, needs a PQC half.
- **CL3.** When ECC leaves are disabled, or in PQC mode, a closing transaction
  spends the funding output through `funding_pqc` with two fresh SHRINCS
  signatures, one from each `pq_funding_key` (design draft, "When ECC leaves
  are disabled"). No nonces are sent. The fields that carry the two signatures
  have no type numbers yet.
- **CL4.** The design draft says those two signatures can be stateful and
  small. It does not say which leaf signs, and a closing transaction has no
  commitment number. Until that is settled, the only signature this document
  can require is a stateless one, 5,777 bytes each (open point 17.15).
- **CL5.** The forms a closing output script may take are not specified.

## 14. Force close and fee bumping

- **FC1.** A node force closes by broadcasting its current commitment. While
  ECC leaves are enabled it spends the funding output through `funding_ecc`:
  it completes the MuSig2 signature with its own partial signature and
  aggregates with `PartialSigAgg`. It then resolves outputs through the ECC
  leaves, as in PR 1330 (design draft, "Force close").
- **FC2.** When ECC leaves are disabled it spends the funding output through
  `funding_pqc`, with the peer's `pq_commitment_signature` and its own
  signature. Its own signature is by a leaf of its own `pq_funding_key`, and
  its leaf *n* has already signed the peer's commitment *n*. The design draft
  does not say which leaf signs the node's own commitment at broadcast. A
  stateless signature needs no leaf (open point 17.15).
- **FC3.** The commitment pays no fee. A child that spends the anchor pays it,
  and that child also spends an output of the node's own wallet.
- **FC4.** Version 3 rules limit the child to 1,000 virtual bytes (BIP 431, as
  the design draft recalls it, not re-read). A wallet input signed with a
  stateless SHRINCS signature is 5,777 witness bytes, about 1,444 virtual bytes
  on its own (design draft, arithmetic). So where only PQC leaves work, a node
  cannot bump its commitment with a statelessly signed input. A node SHOULD
  keep wallet outputs it can spend with stateful signatures for this purpose
  (open point 17.16).
- **FC5.** The size limit on the commitment itself needs recomputing for this
  channel type: the funding witness is larger and every output script is 34
  bytes (design draft). It has not been recomputed (open point 17.8).
- **FC6.** A node that finds a revoked commitment on chain spends each of its
  outputs through a revocation leaf: with `revocation_pubkey`'s private key in
  the ECC half, or with the revealed per-commitment secret and a signature of
  its `pq_revocation_key` in the PQC half.

Through the PQC leaves with stateful signatures, a funding spend is about 1.9
KB of witness, and about 11.7 KB with stateless signatures (design draft,
arithmetic).

## 15. Signature modes

A channel can rely on the ECC signature at every level and also carry SHRINCS
signatures, so that it can fall back to them. That is hybrid mode. ECC-only and
PQC-only are the other two (design draft, "Signature modes", the owner's
direction of 2026-12-07).

| Mode | Halves exchanged | Funding leaf a commitment signature spends |
|---|---|---|
| ECC | the ECC fields only | `funding_ecc` |
| PQC | the PQC fields only | `funding_pqc` |
| Hybrid | both | `funding_ecc` and `funding_pqc`, one signature each |

- **MD1.** A verifier requires the halves of its configured mode. A hybrid
  verifier MUST require both halves, and that is the protection against a
  downgrade.
- **MD2.** The mode is not part of what a half signs. Each half stands alone
  and can spend its own leaf, and leaf *n* of `pq_funding_key` signs the same
  message in PQC and in hybrid mode, so a change of mode never makes a leaf
  sign two messages.
- **MD3.** The trees of sections 6 to 8 are stated once and do not depend on
  the mode. Whether an ECC-mode or PQC-mode channel may omit the other half's
  leaves is not decided. The design draft's PQC-only channel type, with no ECC
  leaves anywhere, is a variant and is not adopted.
- **MD4.** **When ECC leaves are disabled** by the base layer, a channel does
  not need to close. Both nodes stop sending ECC signatures and nonces, and
  updates, force closes and cooperative closes go through PQC leaves (design
  draft). In the terms of this document the channel then runs as PQC mode: the
  ECC fields are absent, and checks 3 and 4 of rule SG3 are not made. How the
  two nodes agree on the moment is not specified (open point 17.11).
- **MD5.** Until ECC leaves are disabled, anyone who can forge a P-521
  signature can spend the funding output through `funding_ecc`. The PQC half
  does not prevent that. It is inherent in having an ECC leaf (design draft).

In the reference code, `chansig` names the mode with one byte (1 ECC, 2 PQC,
3 hybrid) and encodes a hybrid signature as two length-prefixed halves. That
encoding is the code's own and is not the wire format of section 10. Its ECC
half is a single-signer secp256k1 signature standing in for the P-521 MuSig2
partial signature.

## 16. Provisional choices

Each was made here because the design draft is silent and the text needs a
value. None is a ruling.

| No. | Choice | Nearest form | Where |
|---:|---|---|---|
| 1 | The output script, leaf hashing, branch hashing and proof are BIP 341's forms without an internal key | simple taproot channels BOLT, and the design draft's size assumptions | BL1 to BL7 |
| 2 | The combined funding leaf is a PQC leaf in which `OP_CHECKSIG` takes either kind of key | the design draft's combined script | BL5, FO4 |
| 3 | P-521 keys are 66-byte x-only in scripts and 67-byte compressed on the wire | libp521 drafts | section 4.4 |
| 4 | The two `pq_funding_key`s are ordered as byte strings | BOLT 3's funding key order | FO2 |
| 5 | Every commitment tree is the branch of its ECC half and its PQC half, with the HTLC revocation leaves at depth 2 | none, the design draft says the HTLC shape is not fixed | CT6, HT1 |
| 6 | `per_commitment_hash` travels where the per-commitment point travels | BOLT 2 | KY7 |
| 7 | The owner's `local_pq_htlc_key` is sent ahead as `next_pq_htlc_key` | BOLT 2's next per-commitment point | KY10 |
| 8 | All TLV type numbers, and the reuse of 2, 4, 6, 8 and 22 | simple taproot channels BOLT | section 10.1 |
| 9 | BOLT 2's secp256k1 fields are zero and ignored, and the P-521 and SHRINCS values travel in TLVs | the taproot BOLT's zeroed `signature` | section 10.1 |
| 10 | `num_htlcs` is 0 and HTLC signatures travel in two TLVs | none | MC1 |
| 11 | `pq_funding_depth` is sent in `pq_channel_keys` | `pqsig/README.md`, which calls the depth a channel parameter | MO2 |
| 12 | A retransmitted `commitment_signed` is the stored bytes, and the verification nonce for a height does not change | the chansig page's proposed flow | MC8, ME1, KY12 |
| 13 | `next_local_nonces` keeps PR 1330's list form | PR 1330 | MV2 |
| 14 | Rule S2 applies to the funding signatures | turn protocol | MF4 |
| 15 | A hybrid channel's closing transaction carries the ECC signature only | PR 1330 | CL2 |
| 16 | The obscured commitment number uses the 67-byte `payment_basepoint`s | BOLT 3 | CT2 |
| 17 | `announce_channel` is allowed when pq-lightning-gossip is in use, and duplicate `pq_funding_key`s are refused | none | MO5, MO9 |
| 18 | The per-commitment point is the secret times the P-521 generator | BOLT 3 | KY2 |

## 17. Open points

Each entry names the issue that tracks it in
[open questions](../wiki/open-questions.md). An entry with no issue was found
while writing this document and has not been filed.

1. **The base layer has no BIP text.** Every form in section 4, the opcodes,
   the sighash flags for SHRINCS signatures, the witness program size, the
   dust limit, and whether a signature can be checked against data on the
   stack, which would remove the per-HTLC signatures. Issue
   [#18](https://github.com/Roasbeef/pq-lightning-channels/issues/18).
2. **When a channel spends through the combined funding leaf**, and whether
   one leaf can check both kinds of signature. No message carries a signature
   for it. Issue
   [#5](https://github.com/Roasbeef/pq-lightning-channels/issues/5).
3. **MuSig2 and tweak derivation on P-521, and the MuSig2 half of
   `commitment_signed`.** The hash to a 521-bit scalar, which leaf a partial
   signature serves, where the next nonce travels, how the nonce seed is
   derived, and where the outgoing signature bytes are persisted. Issue
   [#8](https://github.com/Roasbeef/pq-lightning-channels/issues/8).
4. **The message each half signs.** `chansig`'s tag is a placeholder, and its
   deterministic ECC nonce is a choice to confirm. Issue
   [#16](https://github.com/Roasbeef/pq-lightning-channels/issues/16).
5. **The per-commitment HTLC key.** Whether it may reuse one stateless
   component across commitments is issue
   [#17](https://github.com/Roasbeef/pq-lightning-channels/issues/17). Three
   further points have no issue: what the derivation hashes, given that the
   transactions it signs depend on the key (rule KY9), which leaf signs the
   remote node's direct spend of an HTLC output (rule HT3), and what the
   owner's own HTLC key is (rule KY10).
6. **The end of a funding key's tree, and the leaf index after a splice.**
   Issues [#3](https://github.com/Roasbeef/pq-lightning-channels/issues/3) and
   [#2](https://github.com/Roasbeef/pq-lightning-channels/issues/2). Which
   depths a node must accept has no issue.
7. **The receiver-side leaf check** as a rule, and how a stateless signature
   is tied to its height. Issue
   [#11](https://github.com/Roasbeef/pq-lightning-channels/issues/11). The
   stateless path is unreachable in the reference code: issue
   [#24](https://github.com/Roasbeef/pq-lightning-channels/issues/24).
8. **`max_accepted_htlcs` against the message size**, or splitting
   `commitment_signed`. Issue
   [#20](https://github.com/Roasbeef/pq-lightning-channels/issues/20). The
   size limit of the commitment transaction itself (rule FC5) has no issue.
9. **A lost write before an unreceived `commitment_signed`**, and that nothing
   in production code enforces persist-before-sign. Issues
   [#6](https://github.com/Roasbeef/pq-lightning-channels/issues/6) and
   [#26](https://github.com/Roasbeef/pq-lightning-channels/issues/26).
10. **Data loss recovery and forwarding.** Issue
    [#13](https://github.com/Roasbeef/pq-lightning-channels/issues/13).
11. **How a channel names, negotiates and changes its signature mode**,
    including the switch when ECC leaves are disabled. Issue
    [#15](https://github.com/Roasbeef/pq-lightning-channels/issues/15). What a
    channel with no ECC keys uses for the obscured commitment number (rule
    CT2) has no issue.
12. **The feature bit, and the migration of existing channels** by a splice
    that changes the channel type. Splicing is not specified here. Issue
    [#21](https://github.com/Roasbeef/pq-lightning-channels/issues/21).
13. **Where the P-521 and SHRINCS keys travel**: TLVs beside zeroed BOLT 2
    fields, as here, or new messages. No issue.
14. **How a stateful `pq_funding_key` signs a channel announcement.** Issue
    [#1](https://github.com/Roasbeef/pq-lightning-channels/issues/1).
15. **Which leaf of `pq_funding_key` signs a closing transaction, and which
    signs a node's own commitment at broadcast.** The same question as issue
    #1 for two more messages that have no commitment number. No issue of their
    own.
16. **Fee bumping when only PQC leaves work.** Issue
    [#19](https://github.com/Roasbeef/pq-lightning-channels/issues/19).
17. **Watchtowers.** A tower needs a justice transaction signed in advance for
    each revoked state, so `pq_revocation_key` would sign once per update
    (design draft, "Watchtowers"). Not specified here. No issue.
18. **The latency of a turn with real signatures.** Issues
    [#4](https://github.com/Roasbeef/pq-lightning-channels/issues/4) and
    [#12](https://github.com/Roasbeef/pq-lightning-channels/issues/12).

## 18. Rule map

No rule of this document is implemented: the repository has no script,
transaction or message code. The map says where each group of rules comes from
and which turn-protocol rules and packages it touches.

| Rules | Design draft section | Turn protocol | Code today |
|---|---|---|---|
| FB1, FB2 | "Moving existing channels", "Signature modes" | none | `chansig.Mode` names the mode, not on the wire |
| BL1 to BL7 | "What the base layer gives us", "Witness sizes for each spend" (the proof) | none | none |
| KY1, KY2 | "Keys", ECC column | none | none |
| KY3 to KY7 | "Keys", PQC column and "Revocation is by hash" | C4 for KY4 | `pqsig` for KY4 |
| KY8 to KY10 | "Keys", "The HTLC key is fresh for each commitment" | section 11 lists it as not specified | none |
| KY11, KY12 | "The update protocol" (nonces), variants section | C4, E3, E4 | `chansig/musig.go`, not wired in |
| FO1 to FO6 | "The funding output" | none | none; pq-lightning-gossip's `FundingRoot` is stated against it |
| CT1 to CT9 | "Starting point: PR 1330", "Commitment outputs" | G3 for CT5 | none |
| HT1 to HT7 | "Commitment outputs", "What is signed on each update" | none | none |
| MO1 to MO9, MR1, MR2 | "Keys", "Message size bounds the HTLC count" | G1 | none |
| MF1 to MF7 | "The funding output" | S2, and leaf 0 of section 2 | `chansig`, `pqsig` sign a digest |
| MC1 to MC10 | "What is signed on each update" | C1 to C8, S2, E3, E4 | `chansig`, `pqsig`, `chanfsm.Seal` |
| MV1 to MV4 | "Keys", "Revocation is by hash" | R1 to R3 | none |
| ME1 to ME3 | "The update protocol" | E2 to E8 | `ledger`, `chanfsm` for the counters and `turn_unfinished` |
| SG1 to SG4 | "What is signed on each update" | C1, C2, C6, C7, C8, R1, R2, S2, E8, P3 | `chansig.Verifier`, `pqsig.Verify` |
| LF1 to LF7 | "The funding key's budget" | section 2, C4, S2, E7, P4, P5 | `pqsig` |
| CL1 to CL5 | "When ECC leaves are disabled" | section 11 lists shutdown as not specified | none |
| FC1 to FC6 | "Force close" | none | none |
| MD1 to MD5 | "Signature modes", "When ECC leaves are disabled" | C7, P3 | `chansig` |
