---
title: "Spec 3: transactions and scripts"
type: spec
updated: 2026-12-21
sources: [docs/spec/channel.md, docs/design.md, docs/raw/2026-12-11-owner-rulings.md]
---

# 3. Transactions and scripts

Status: draft, 2026-12-11. The base-layer forms the channel assumes, every
output tree and transaction, the witnesses, what each signature on an update
covers, and how a node closes on chain. The keys are in
[document 2](02-funding-and-messages.md#2-keys), and PTLC outputs in
[document 4](04-ptlcs.md).

**Formal coverage.** The [Lean package on btclean](../formal/chain/README.md) states
every output tree of this document as a term (`PqChain/Script/Trees.lean`)
and every transaction as a function (`PqChain/Tx/Channel.lean`), against a
model of the base layer whose assumptions are listed in btclean's
`BtcLean/Script/Pq/README.md`. For each tree a theorem says exactly which
spends the model's rule accepts (for example
`CommitKeys.offeredHtlc_spend_iff`), under the hypothesis that the tree's
hashes bind its leaves, and a second theorem says which remain with ECC
leaves disabled. The script and proof lengths of this document are theorems
there, with no difference. Theorems of the form `*_accepted` say that a
witness the builders return passes the rule. Nothing there is a statement
about security: unforgeability appears nowhere, an adaptor signature is an
ordinary P-521 signature to the rule, and the trees take the MuSig2 key and
the derived keys as given (`PqChain.Ecc` builds them). The Go packages `pqscript` and `pqtx` build the same trees and
transactions and are tested against vectors the Lean package computes
(`testdata/vectors`).

## 1. Overview

The channel is PR 1330's channel moved onto an output type that commits to a
Merkle root of scripts and has no key path, so everything PR 1330 spends by
key path becomes a leaf. Every output except the anchor has two kinds of leaf:
an **ECC leaf** is PR 1330's script with P-521 keys, and a **hybrid leaf** is
the same condition with each key check followed by a SHRINCS key check. No
leaf is spent by a SHRINCS signature alone (an owner's ruling, 2026-12-11; the
reason is in the [design draft](../design.md#design-in-one-paragraph)).
Commitment and HTLC transactions are version 3 and pay no fee; an anchor
carries the fee by a child transaction.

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

## 2. The base layer

The base layer is the proposal of Delving topic 3338: a new output type that
commits to the root of a Merkle tree of scripts, with no key path, whose leaves
come in two versions. In an ECC leaf a signature is a P-521 signature. In a PQC
leaf a signature is SHRINCS, or a hybrid of SHRINCS and P-521. There is no
secp256k1 in the new output type. ECC leaves may be disabled by a later soft
fork. (All from the design draft, "What the base layer gives us".)

The proposal has no BIP text. The rules of this section are the forms this
specification assumes so that the scripts and witnesses are concrete. Every
one is provisional, and all of them change when the base layer is specified
(open point 1). This applies to every script, hash and witness in the
specification.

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
  `OP_CHECKSEQUENCEVERIFY`, `OP_CHECKLOCKTIMEVERIFY`, `OP_DUP`, `OP_SHA256`,
  `OP_SIZE`, `OP_EQUAL` and `OP_EQUALVERIFY`.
- **BL4.** In an ECC leaf, `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` check a P-521
  Schnorr signature against a P-521 key.
- **BL5.** In a PQC leaf, the same opcodes check a SHRINCS signature when the
  key is a 48-byte SHRINCS key, stateful or stateless (a verifier accepts
  either, design draft), and check a P-521 Schnorr signature when the key is a
  P-521 key. Every hybrid leaf in this document depends on this: it assumes a
  PQC leaf can check a P-521 key and a SHRINCS key with separate checks. The
  proposal describes a hybrid as a kind of signature in a PQC leaf, not as
  separate checks. If the base layer instead gives its own hybrid key type,
  each pair of checks below becomes one check of that key (open point 2).
- **BL6.** A signature signs the base layer's signature hash of the spending
  transaction for the input and the leaf being spent. The base layer is assumed
  to extend the signature message with the leaf hash for a script spend, as BIP
  342 does to BIP 341's message (recalled, not re-read). So a signature made
  for one leaf is not valid in another, and the P-521 signature in an ECC leaf
  and the one in a hybrid leaf are over different messages, even for the same
  key and the same transaction. The sighash flags of PR 1330 are assumed to
  exist for both leaf versions and for both kinds of signature: a SHRINCS
  signature is assumed to take a sighash flag as a P-521 signature does, with
  the same meaning. Provisional. The base-layer proposal does not say which
  flags a SHRINCS signature has (the design draft lists them as unknown), and
  the channel needs `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` on the SHRINCS
  signature that the remote node makes on a second-level transaction (rules
  HT6 and MC5): that transaction pays no fee, so its broadcaster adds an
  input, which a signature over the whole transaction would forbid. If the
  base layer gives SHRINCS signatures no such flag, a second-level
  transaction spent through a hybrid leaf needs another way to pay its fee,
  and none is specified (open point 1).
- **BL7.** Only the ECC leaf version is expected to be disabled. A P-521
  signature checked inside a PQC leaf is assumed to stay valid after that (an
  owner's ruling, 2026-12-11, stated as an assumption about the base layer).

### 2.1 Leaf and branch hashing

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

### 2.2 Spending an output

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

## 3. The funding output

The funding tree has exactly two leaves, both at depth 1 (an owner's ruling,
2026-12-11, which replaces the three-leaf tree of the ruling of 2026-12-07).

```mermaid
flowchart TD
    root["Funding output: merkle_root"]
    ecc["funding_ecc, ECC leaf<br/>P_agg OP_CHECKSIG"]
    hyb["funding_hybrid, hybrid leaf<br/>OP_DUP OP_SHA256 SHA256(P_agg)<br/>OP_EQUALVERIFY OP_CHECKSIGVERIFY<br/>pq_funding_1 OP_CHECKSIGVERIFY<br/>pq_funding_2 OP_CHECKSIG"]
    root --> ecc
    root --> hyb
```

- **FO1.** `P_agg` is the 66-byte aggregate key
  `KeyAgg(KeySort(funding_pubkey_a, funding_pubkey_b))` of the two nodes'
  P-521 `funding_pubkey`s, untweaked. Both leaves check a signature under the
  same `P_agg`: `funding_ecc` holds the key, and `funding_hybrid` holds only
  its SHA-256, over the 66 bytes.
- **FO2.** `pq_funding_1` and `pq_funding_2` are the two nodes'
  `pq_funding_key`s, ordered as byte strings, lesser first. Provisional: BOLT 3
  orders the two funding keys of its script the same way.
- **FO3.** The two leaf scripts are:

  ```text
  funding_ecc:
      <P_agg> OP_CHECKSIG

  funding_hybrid:
      OP_DUP OP_SHA256 <SHA256(P_agg)> OP_EQUALVERIFY OP_CHECKSIGVERIFY
      <pq_funding_1> OP_CHECKSIGVERIFY
      <pq_funding_2> OP_CHECKSIG
  ```

  `funding_hybrid` takes `P_agg` from the witness and compares its hash before
  it checks the signature (an owner's ruling, 2026-12-21, issue
  [#83](https://github.com/Roasbeef/pq-lightning-channels/issues/83)). The
  two SHRINCS keys stay in the clear.

- **FO4.** `funding_ecc` is an ECC leaf. `funding_hybrid` is a PQC leaf, under
  assumption BL5.
- **FO5.** The root is

  ```text
  funding_root = branch(ecc(funding_ecc), pqc(funding_hybrid))
  ```

  The tree has no other leaf, so the root follows from the four funding keys
  alone.
- **FO6.** The funding output script is `<pq_version> <funding_root>`.

**What this gives gossip.** A channel announcement must show that its keys are
those of the funding output, and `P_agg` must not be published while the
channel is open: a published P-521 key is what an attacker with a quantum
computer needs, and `funding_ecc` is spent with that key alone. A verifier can
rebuild the root without the key. It builds the script of `funding_hybrid`
from `SHA256(P_agg)`, 32 bytes, and the two `pq_funding_key`s, ordered as in
FO2, takes its PQC leaf hash, and combines that with the 32-byte leaf hash of
`funding_ecc`:

```text
funding_root = branch(funding_ecc_leaf_hash, pqc(funding_hybrid))
```

So an announcement needs the two SHRINCS keys and two hashes, and no P-521
funding key. That the hash hides the key is an assumption about SHA-256. In
Lean, `FundingKeys.root_of_hash` states that the root is a function of the four
values. The verifier learns that `funding_hybrid` is a leaf of the output. It
cannot check that the other hash is an ECC leaf, or that `P_agg` is the
aggregate of the two nodes' keys. Any spend of the funding
output publishes `P_agg`: through `funding_ecc` in the script, and through
`funding_hybrid` in the witness, from when it is broadcast, even if it never
confirms. A splice is such a spend, so a new funding
output that keeps the same `funding_pubkey`s hides a key that is already on
chain. And the hiding is best effort: both nodes know `P_agg`, and either can
publish it. It keeps the key from an attacker who has only gossip and the
chain, and only disabling ECC leaves removes the risk of a known `P_agg`.
pq-lightning-gossip's own specification of the proof is being moved to this
tree (open point 13).

## 4. The commitment transaction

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
  not known (open point 1).
- **CT5.** There is no `update_fee`, and `feerate_per_kw` is 0 (turn protocol,
  rule G3, and PR 1330).

Every tree below has the same shape. The ECC leaves form one subtree, the
hybrid leaves form another, and the root is the branch of the two:

```text
root = branch(ecc_half, hybrid_half)
```

The grouping is provisional. Every tree with a revocation leaf differs from one
commitment to the next, through `per_commitment_hash` and the tweaked P-521
keys. `to_remote` is the same in every commitment, on purpose, so that a node
that lost its state can find its output.

### 4.1 `to_local`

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
revocation by key path with the revocation key as the internal key; here it is
a leaf. The hybrid scripts are an owner's ruling of 2026-12-11 in the forms
given with it, provisional under assumption BL5.

### 4.2 `to_remote`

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

### 4.3 The anchor

- **CT9.** The anchor is PR 1330's, unchanged: the pay-to-anchor script
  `OP_1 <0x4e73>`, spendable by anyone with an empty witness. Its amount is the
  trimmed and rounded value, capped at 240 satoshis (design draft, from the
  summary of PR 1330 and PR 1228; the rule itself is in BOLT 3 and was not read
  here). It has no key, so it does not change for this channel type.

### 4.4 Offered HTLC outputs

An offered HTLC is one the commitment's owner offered. The ECC scripts are PR
1330's version 3 forms, with one change that applies to every HTLC leaf: the
scripts check `OP_SHA256 <payment_hash>` in full where PR 1330 checks
`OP_HASH160 <RIPEMD160(payment_hash)>`, since a 160-bit hash leaves about 80
bits against a quantum preimage search (design draft). A hybrid script is the
ECC script with each key check followed by the matching SHRINCS key check (an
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

### 4.5 Received HTLC outputs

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

## 5. Second-level HTLC transactions

The second level is kept for both kinds of leaf: without it the HTLC timeout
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
  node's signatures use `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`: the P-521 ones
  as in PR 1330 (design draft), and the SHRINCS one under the assumption of
  rule BL6.
- **HT7.** All of those signatures are over the same transaction. A witness is
  not part of a transaction id, so a second-level transaction signed for a
  commitment is valid whichever leaf spent the funding output (design draft).
  By rule BL6 the signature message still differs by leaf, so the remote node
  signs each second-level transaction twice with its P-521 key, once for each
  leaf.

The design draft sketches a variant that replaces the two P-521 signatures of
the ECC leaf with one MuSig2 signature. It is not adopted.

## 6. Witnesses

Each witness is the stack of rule BL8, and `<proof>` is the proof of the leaf
named. Where a script has `OP_CHECKSEQUENCEVERIFY`, the input's sequence MUST
be `to_self_delay`. The remote node's direct timeout spend sets the
transaction's locktime to at least `cltv_expiry`. In a hybrid witness the
SHRINCS signature of a key comes before the P-521 signature of the key it
follows in the script, since the script checks the P-521 key first. The stack
orders were derived by hand from the scripts and have not been run. Their
sizes are in [appendix A](appendix-sizes.md#2-witness-sizes).

### 6.1 Funding output

| Spend | Leaf | Witness items before the script |
|---|---|---|
| ECC | `funding_ecc` | `<musig2_sig>` |
| Hybrid | `funding_hybrid` | `<pq_sig_2> <pq_sig_1> <musig2_hybrid_sig> <P_agg>` |

`musig2_sig` and `musig2_hybrid_sig` are the 132-byte aggregates of the two
partial signatures of the two sessions described in the
[README](README.md#nonces). `pq_sig_1` and `pq_sig_2` are the SHRINCS
signatures of `pq_funding_1` and `pq_funding_2`. `P_agg` is the 66-byte key of
FO1. It is last before the script, so it is on top of the stack when
`funding_hybrid` hashes it, and the script fails when its SHA-256 is not the
one the leaf holds.

### 6.2 Commitment outputs

| Spend | Leaf | Witness items before the script |
|---|---|---|
| `to_local` after the delay, ECC | `to_local_delay_ecc` | `<local_delayedsig>` |
| `to_local` after the delay, hybrid | `to_local_delay_hybrid` | `<local_pq_delayed_sig> <local_delayedsig>` |
| `to_local` revoked, ECC | `to_local_revoke_ecc` | `<revocation_sig>` |
| `to_local` revoked, hybrid | `to_local_revoke_hybrid` | `<remote_pq_revocation_sig> <per_commitment_secret> <revocation_sig>` |
| `to_remote`, ECC | `to_remote_ecc` | `<remote_sig>` |
| `to_remote`, hybrid | `to_remote_hybrid` | `<remote_pq_payment_sig> <remote_sig>` |
| Anchor | none | empty |

### 6.3 HTLC outputs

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

The two-signature ECC witnesses are PR 1330's `<remotehtlcsig> <localhtlcsig>`
order. The second-level output is spent with the `to_local` witnesses of
section 6.2.

## 7. What is signed on each update

Both sets of signatures are exchanged on every update (an owner's ruling,
2026-12-11). `commitment_signed` ([document
2](02-funding-and-messages.md#6-commitment_signed)) carries, for the
receiver's new commitment:

| Signature | Key | For leaf | Count | Size each | Field |
|---|---|---|---:|---:|---|
| MuSig2 partial signature and nonce | P-521 funding key | `funding_ecc` | 1 | 200 | `partial_signature_with_nonce` |
| MuSig2 partial signature and nonce | P-521 funding key | `funding_hybrid` | 1 | 200 | `hybrid_partial_signature_with_nonce` |
| SHRINCS commitment signature | `pq_funding_key`, leaf *n* when stateful | `funding_hybrid` | 1 | 854 stateful at depth 20, 5,777 stateless | `pq_commitment_signature` |
| `pq_htlc_key` for this commitment | | | 1 | 48 | `pq_htlc_key` |
| P-521 HTLC signatures | P-521 HTLC key | ECC two-key leaf | N | 132 | `p521_htlc_signatures` |
| P-521 HTLC signatures | P-521 HTLC key | hybrid two-key leaf | N | 132 | `hybrid_p521_htlc_signatures` |
| SHRINCS HTLC signatures | this commitment's `pq_htlc_key` | hybrid two-key leaf | N | 644 at depth 7 | `pq_htlc_signatures` |

N is the number of untrimmed HTLCs. The 200 is the sum of the libp521 draft's
66 and 134, the 132 is that draft's signature size, and the SHRINCS sizes are
those of a balanced tree by the formula of the [README](README.md#encodings),
depth 20 for the funding key and depth 7 for an HTLC key. A funding key of
another depth, or a commitment with more than 128 HTLC outputs, gives other
sizes. The size of the whole message, and the Lean
theorems that compute it, are in [appendix
A](appendix-sizes.md#4-the-size-of-commitment_signed).

- **SG1.** All of the signatures are over the same transactions: one
  commitment transaction, and one second-level transaction for each untrimmed
  HTLC. The signature message differs by leaf (rule BL6).
- **SG2.** The order within one turn is the turn protocol's (rules C1, C2, R1
  and R2, and its figure 1). The holder signs the peer's commitment *h* + 1
  with leaf *h* + 1, or statelessly in the cases of rule C4. The peer
  verifies, persists, revokes its commitment *h*, and signs the holder's
  commitment *h* + 1 with its own leaf *h* + 1, or statelessly in the same
  cases. The holder verifies, persists and revokes.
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

SG2 and the ordering in SG3 are the turn protocol's rules, checked by its
models as P3 (`BothHalves`), where checks 3 to 8 are one boolean.

The reference code checks one more thing in check 6: `pqsig.Verify` requires
that a stateful signature name the tree depth the channel fixed and the leaf
whose index is the commitment number. Whether that is a rule of this
specification is open, as is how a stateless signature, which names no leaf,
is tied to its height (turn protocol, section 11, and open point 5).

`chansig` makes the signatures of this section: a MuSig2 partial signature
with its nonce for each funding leaf, and a SHRINCS signature over the
`funding_hybrid` message. It signs the two messages its caller passes and
assumes they are the leaves' signature hashes (rule BL6). The state machine
does not pass those: `chanfsm.DigestMessages` derives one tagged hash per leaf
from the ledger's digest, a stand-in for the transactions of rule SG1. How the
two are reconciled is open (open point 3).

## 8. Force close and fee bumping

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
  purpose (open point 14).
- **FC5.** The size limit on the commitment itself needs recomputing for this
  channel type: the funding witness is larger and every output script is 34
  bytes (design draft). It has not been recomputed (open point 6).
- **FC6.** A node that finds a revoked commitment on chain spends each of its
  outputs through a revocation leaf, with the private key of
  `revocation_pubkey` in the ECC leaf, and with that key, the revealed
  per-commitment secret and a signature of its `pq_revocation_key` in the
  hybrid leaf.

What each of these spends costs is in [appendix A](appendix-sizes.md): a
funding spend through the hybrid leaf, for example, is 2,087 bytes of witness
with stateful signatures, 7,010 with one node stateless and 11,933 with both
(arithmetic).

## 9. ECC leaves enabled and disabled

With no pure SHRINCS leaf there are no signature modes to choose from. A
channel is in one of two states (owner's rulings, 2026-12-11, which replace the
three modes of the direction of 2026-12-07).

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
  specified (open point 9).
- **MD4.** Until ECC leaves are disabled, anyone who can forge a P-521
  signature can spend the funding output through `funding_ecc`. The hybrid
  leaf does not prevent that. It is inherent in having an ECC leaf (design
  draft).

The Go package `chansig` signs both leaves on every update and has no way yet
to leave out the `funding_ecc` signature, so it implements the enabled state
only. The design draft, ["Signature
modes"](../design.md#signature-modes), describes the three modes of the
earlier design.

## 10. Rule map

The Go packages `pqscript` (trees and scripts) and `pqtx` (transactions,
signature hash and witnesses) implement the rules the map names, tested
against vectors from the Lean package, which states the
trees and transactions (see the top of this document). The map
says where each group of rules comes from. "Rulings" means the owner's rulings
of 2026-12-11.

| Rules | Design draft section, or rulings | Turn protocol | Code today |
|---|---|---|---|
| BL1 to BL8 | "What the base layer gives us", "Witness sizes for each spend" (the proof), rulings for BL5 to BL7 | none | `pqscript` for the leaf scripts and proofs, `pqtx` for the signature hash and witnesses |
| FO1 to FO6 | "The funding output", rulings, and the ruling of 2026-12-21 on FO3 | none | `pqscript.FundingKeys.Tree`, `pqtx.FundingTx`; pq-lightning-gossip's `FundingRoot` is stated against the earlier three-leaf tree. FO1 and FO2 are built in Lean by `PqChain.Ecc.fundingKeys` |
| CT1 to CT9 | "Starting point: PR 1330", "Commitment outputs", rulings | G3 for CT5 | `pqscript` for the output trees, `pqtx.Commitment` for the transaction |
| HT1 to HT7 | "Commitment outputs", "What is signed on each update", rulings | none | `pqscript` for the HTLC trees, `pqtx.SecondLevelTx` |
| SG1 to SG4 | "What is signed on each update", rulings | C1, C2, C6, C7, C8, R1, R2, S2, E8, P3 | `chansig.Node.Verify`, `pqsig.Verify` |
| FC1 to FC6 | "Force close", rulings | none | `pqtx.AnchorPlan`, `pqtx.FeeChild` and the sweeps |
| MD1 to MD4 | "Signature modes", "When ECC leaves are disabled", rulings | C7, P3 | `chansig`, ECC leaves enabled only |
