---
title: "Spec 4: PTLCs, as changes to specs 1 to 3"
type: spec
updated: 2026-12-12
sources: [docs/spec/channel.md, docs/design.md, docs/formal/chain/README.md, tla/README.md, pmodel/README.md]
---

# 4. PTLCs: changes to documents 1 to 3

Status: draft, 2026-12-12. A PTLC is an HTLC whose lock is a P-521 point and
not a hash, an option beside HTLCs (an owner's ruling, 2026-12-12). Sections 3
to 5 say what this adds to or replaces in documents 1 to 3, by section and
rule; sections 6 to 9 hold what only PTLCs have. Everything here is
provisional except the two rulings it cites, nothing is built, and the adaptor
signature is a libp521 draft with no security proof (open point 18).

Formal coverage:

| What | Artifact | Standing |
|---|---|---|
| A PTLC is an entry of the commitment with its own lock kind (PT16) | TLA+ (`LockKinds` in every configuration but `Safety.cfg`), P model, Lean ledger model | model checked to the bounds of [`tla/README.md`](../../tla/README.md), random schedules, and theorems about one node's model; no rule reads the lock kind |
| The encodings of PT6 and the TLVs 66 to 72 | [`Prim.lean`](../formal/chain/PqChain/Wire/Prim.lean) (`PreSig`, `PreSig.encode_length`), [`Fields.lean`](../formal/chain/PqChain/Wire/Fields.lean) | codecs with round-trip and canonical-decoding theorems |
| The size of `commitment_signed` with PTLCs | [`Sizes.lean`](../formal/chain/PqChain/Wire/Sizes.lean): `sender_ptlc_step`, `claim_step`, `csLen_sender_ptlcs`, `sender_ptlc_capacity` | theorems about encodings |
| The PTLC trees and the PTLC-timeout, PTLC-success and PTLC-claim transactions (PT7, PT10 to PT12) | [Lean package on btclean](../formal/chain/README.md#the-output-trees-and-the-transactions): `offeredPtlc` and `receivedPtlc` in `Trees.lean`, `offeredPtlc_spend_iff`, `receivedPtlc_spend_iff`, `ptlcClaimTx_accepted` | theorems about which witnesses a model of the base layer accepts; the point lock is not modelled, since a completed adaptor signature is an ordinary P-521 signature to the rule |
| Adaptor signatures | [`Adaptor.lean`](../formal/chain/PqChain/Props/Adaptor.lean): an interface whose laws are hypotheses; [`PqChain.Ecc.adaptor`](../formal/chain/README.md#adaptor-signatures), libp521's scheme as an instance, and `PqChain.Ecc.Ptlc` | theorems: the instance's three laws are proved, so the PTLC theorems hold for libp521's scheme. The libp521 draft has no security proof |
| The forwarding flow | none | no formal model yet |

## 1. What a PTLC is, and what it is not

The lock is a P-521 point `T`, the payment point. The node that can claim the
PTLC knows, or learns from the next hop, the scalar `t` with `T = t*G`.
Claiming a PTLC publishes a signature from which the other node computes `t`.
No script holds `T` or `t`: the lock is carried by an **adaptor signature**, a
pre-signature that verifies against `T` and becomes an ordinary P-521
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
  moment, is open (open points 9 and 18).

A variant that puts a hash beside the point in the hybrid leaves was considered
and not adopted; the design draft gives the reason, under ["Variants the owner
may want"](../design.md#variants-the-owner-may-want).

## 2. Adaptor signatures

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

These extend the encodings of the [README](README.md#encodings).

## 3. Changes to document 1, the turn protocol

| Section of [document 1](01-turn-protocol.md) | Change | Rule |
|---|---|---|
| 2, the term "HTLC" | Already covers a PTLC: an entry with a point lock. | PT16 |
| 5, every rule that names an HTLC | Applies to a PTLC unchanged. | PT16 |

- **PT16.** In the turn protocol a PTLC is an HTLC. Every rule that names an
  HTLC applies to a PTLC unchanged: when it may be added and removed, when it
  is irrevocably committed, how ids are allocated, and what is replayed after
  a reconnection. The kind of lock of each entry is part of the commitment
  (an owner's ruling, 2026-12-12). The Go ledger records it as
  `ledger.LockKind`, `HashLock` or `PointLock`, and writes it into the
  digest a commitment signature signs. The TLA+, P and Lean models record
  it too. None of them checks a fulfill against the kind.

## 4. Changes to document 2, funding and messages

| Section of [document 2](02-funding-and-messages.md) | Change | Rule |
|---|---|---|
| 2.2, rule KY9 | The hash covers the payment point of a PTLC. | PT21 |
| 4, TLV types | Adds types 66 to 72. | PT15, PT18 |
| BOLT 2's `update_add_htlc` and `update_fulfill_htlc` | Carry the point and the scalar. | PT15 |
| 6, rule MC5 | A received PTLC's P-521 entries are pre-signatures. | PT17 |
| 6, the sender | Adds the claim pre-signatures over the sender's own commitment. | PT18 |
| 6, rule MC10, and [document 3](03-transactions-and-scripts.md#7-what-is-signed-on-each-update) rule SG3 | Adds the checks of the pre-signatures. | PT19 |
| 6, rule MC8 | A retransmission carries the same pre-signatures. | PT20 |

Every field and type number here is a placeholder. The last column names the
field's codec in [`Fields.lean`](../formal/chain/PqChain/Wire/Fields.lean).

| Type | Name | Data | Appears in | Lean |
|---:|---|---|---|---|
| 66 | `payment_point` | `point521`, 67 bytes | `update_add_htlc` | `PaymentPoint` |
| 68 | `payment_scalar` | `66*byte` | `update_fulfill_htlc` | `PaymentScalar` |
| 70 | `p521_ptlc_claim_signatures` | `num*133*byte` pre-signatures, for the ECC claim leaves | `commitment_signed` | `P521PtlcClaimSignatures` |
| 72 | `hybrid_p521_ptlc_claim_signatures` | `num*133*byte` pre-signatures, for the hybrid claim leaves | `commitment_signed` | `HybridP521PtlcClaimSignatures` |

- **PT15.** A PTLC is offered with `update_add_htlc` carrying
  `payment_point`, with BOLT 2's `payment_hash` set to zero bytes and
  ignored. It is fulfilled with `update_fulfill_htlc` carrying
  `payment_scalar`, with `payment_preimage` set to zero bytes and ignored.
  The receiver of a fulfill MUST check that `payment_scalar` times the
  generator is the PTLC's `payment_point`, and MUST fail the channel if it is
  not. `update_fail_htlc` and `update_fail_malformed_htlc` are unchanged.
  Whether a PTLC should have its own messages is open point 10.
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

The bytes of a list that mixes 132-byte signatures and 133-byte pre-signatures
(PT17) do not say which entry is which; the Lean codec parses the list against
the receiver's computed commitment, as its
[README](../formal/chain/README.md#choices-where-the-spec-is-silent-or-ambiguous)
records. The Lean codec of `update_add_htlc` and `update_fulfill_htlc` models
only the two fields, not the messages' TLV sets.

## 5. Changes to document 3, transactions and scripts

| Section of [document 3](03-transactions-and-scripts.md) | Change | Rules |
|---|---|---|
| 4, rule CT3 | An untrimmed PTLC is an output like an HTLC, with the trees below. | PT7, PT10 |
| 4.4, offered HTLC outputs | Beside it: the offered PTLC output, whose success leaves are replaced by claim leaves. | PT7 to PT9 |
| 4.5, received HTLC outputs | Beside it: the received PTLC output, with no hash check in the success leaves. | PT10 |
| 5, second-level transactions | The PTLC-timeout and PTLC-success transactions are the HTLC ones. | PT11 |
| 6.3, HTLC witnesses | Adds the PTLC rows of section 5.4 below. | |
| none | Adds the PTLC-claim transaction (section 6). | PT12 to PT14 |

The trees and transactions of this section are stated in the Lean package on
btclean with ordinary signatures in place of adaptor signatures; the table at
the top of this document says what that covers. No formal model yet of the
point lock.

### 5.1 Offered PTLC outputs

An offered PTLC is one the commitment's owner offered. It differs from an
offered HTLC in its success path. The remote node cannot claim with a preimage
in its own transaction, since there is no preimage. It claims with a
transaction the owner signed in advance with a pre-signature under `T`, the
**PTLC-claim transaction** (section 6).

| Leaf | Kind | Script |
|---|---|---|
| `offered_ptlc_timeout_ecc` | ECC | `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` |
| `offered_ptlc_claim_ecc` | ECC | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <local_htlcpubkey> OP_CHECKSIG` |
| `htlc_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `offered_ptlc_timeout_hybrid` | hybrid | `<local_htlcpubkey> OP_CHECKSIGVERIFY <local_pq_htlc_key> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_htlc_key> OP_CHECKSIG` |
| `offered_ptlc_claim_hybrid` | hybrid | `<remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_payment_key> OP_CHECKSIGVERIFY <local_htlcpubkey> OP_CHECKSIG` |
| `htlc_revoke_hybrid` | hybrid | `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

- **PT7.** The timeout leaves and the revocation leaves are those of an
  offered HTLC (document 3, section 4.4), and the root has the shape of rule
  HT1 with the claim leaves in place of the success leaves.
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

### 5.2 Received PTLC outputs

A received PTLC is one the remote node offered. It is a received HTLC with the
hash check removed from the success leaves. The owner claims through the
PTLC-success transaction, on which the remote node's P-521 signature starts as
a pre-signature under `T`.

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

### 5.3 Second-level transactions

- **PT11.** The PTLC-timeout and PTLC-success transactions are the
  HTLC-timeout and HTLC-success transactions of rule HT4, with the PTLC
  output as input, and their output is the second-level output of rule HT5.

### 5.4 Witnesses

| Spend | Leaf | Witness items before the script |
|---|---|---|
| Offered, timeout, by PTLC-timeout, ECC | `offered_ptlc_timeout_ecc` | `<remote_htlcsig> <local_htlcsig>` |
| Offered, timeout, by PTLC-timeout, hybrid | `offered_ptlc_timeout_hybrid` | `<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig> <local_htlcsig>` |
| Offered, claim, by PTLC-claim, ECC | `offered_ptlc_claim_ecc` | `<local_htlcsig> <remote_htlcsig>` |
| Offered, claim, by PTLC-claim, hybrid | `offered_ptlc_claim_hybrid` | `<local_htlcsig> <remote_pq_payment_sig> <remote_htlcsig>` |
| Received, success, by PTLC-success, ECC | `received_ptlc_success_ecc` | `<remote_htlcsig> <local_htlcsig>` |
| Received, success, by PTLC-success, hybrid | `received_ptlc_success_hybrid` | `<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig> <local_htlcsig>` |
| Received, timeout, by the remote node | as document 3, section 6.3 | as document 3, section 6.3 |
| PTLC output revoked | as document 3, section 6.3 | as document 3, section 6.3 |

In the claim rows `local_htlcsig` is the owner's completed pre-signature, and
in the success rows `remote_htlcsig` is the remote node's. The stack orders
were derived by hand and have not been run.

## 6. The PTLC-claim transaction and the pre-signatures

- **PT12.** The **PTLC-claim transaction** spends an offered PTLC output for
  the remote node:

  | Field | PTLC-claim |
  |---|---|
  | version | 3 |
  | locktime | 0 |
  | input | the offered PTLC output |
  | input sequence | 0 |
  | output value | the PTLC amount |
  | output script | `<pq_version> <to_remote_root>`, the remote node's `to_remote` tree (document 3, section 4.2) |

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

The PTLC-claim transaction pays the other node, as the remote node's preimage
spend of an offered HTLC does, so its output is the remote node's plain
`to_remote` tree and needs no delay or revocation leaf: those punish the node
that broadcast a revoked commitment, and only an output that pays the
broadcaster needs them. If the owner's commitment is revoked, the remote node
takes the PTLC output through the revocation leaf instead.

The pre-signatures over the owner's own commitment (PT18) can travel in the
same `commitment_signed` as the signatures over the receiver's because only
the holder proposes updates: when it signs, both commitments at the next
height are fixed. The argument, in prose and not checked against the earlier
PTLC proposals for BOLT 2, is in the design draft under
["PTLCs"](../design.md#ptlcs).

## 7. A forwarded PTLC, step by step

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

Only the second row differs from an HTLC's paths. B claims an offered HTLC with
the preimage and its own signature, in a transaction it builds itself. A PTLC
has no preimage, so the lock is A's pre-signature, and a pre-signature needs a
fixed transaction to sign.

**Forwarding.** A pays C through B. How the tweak travels is not specified
(section 9), and this is the usual construction: B gets a scalar `y` in its
onion payload, receives the point `T1` from A, and offers C the point
`T2 = T1 + y*G`. C knows `t2`. Once B learns `t2` it computes `t1 = t2 - y`.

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

That is the path when both channels stay off chain, and no PTLC transaction is
used. The PTLC-claim transaction matters when channel A-B goes on chain with
the PTLC pending and A's commitment is the one that confirms:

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

## 8. Sizes

The witness sizes of every PTLC spend, and the size of a `commitment_signed`
that carries PTLCs, are in [appendix A, section
5](appendix-sizes.md#5-ptlcs). In short: the remote node's claim of an offered
PTLC is 502 witness bytes through the ECC leaf and 1,103 through the hybrid
leaf, and a 65,535-byte `commitment_signed` holds 70 PTLCs that the receiver
offered or 54 that the sender offered, the second a Lean theorem
(`sender_ptlc_capacity`).

## 9. What is not specified

How the payment point and the per-hop tweak travel in the onion, how an
invoice names a point, and how a route mixes PTLC and HTLC hops are outside
this specification. A point lock on P-521 needs every hop of a route to use
P-521 points.

## 10. Rule map

| Rules | Design draft section, or rulings | Turn protocol | Code today | Formal |
|---|---|---|---|---|
| PT1 to PT21 | "PTLCs", the rulings of 2026-12-12 | every rule that names an HTLC, C7, S2, E3, E4 | `ledger.LockKind` on each entry and in the digest, carried by `chanfsm.AddHTLC`; `pqscript` and `pqtx` for the PTLC trees and the claim transaction, without the point lock | PT16: the lock kind in TLA+, P and the Lean ledger model; PT6, PT15, PT18: codecs and sizes in the Lean package on btclean; PT7, PT10 to PT12: trees and transactions there, without the point lock; the rest: none |
