---
title: PTLCs
type: concept
updated: 2026-12-14
sources: [docs/formal/chain/README.md, docs/spec/04-ptlcs.md, docs/spec/appendix-sizes.md, docs/design.md, docs/spec/01-turn-protocol.md]
---

# PTLCs

A PTLC is an HTLC whose lock is a point and not a hash. The channel may carry
them beside HTLCs, by the owner's rulings of 2026-12-12 recorded on the
[owner's direction](../sources/owner-direction.md) page. The
[PTLC document of the spec](../../spec/04-ptlcs.md) is the normative text, and
the [design draft](../../design.md) has the reasoning. The trees and
transactions are stated in the Lean package, and the Go packages `pqscript`
and `pqtx` build them against vectors the Lean package computes. The adaptor signature on P-521 is in libp521 (its pull request 2,
merged) as a draft with no security proof. The Lean package uses libp521's
construction and proves the laws the PTLC theorems need of it ([P-521 in the
Lean package](../implementation/p521-lean.md)).

## The lock

The payment point is a P-521 point T. The claiming node knows, or learns from
the next hop, the scalar t with T = t*G. No script holds T or t. The lock is
an adaptor signature: a pre-signature that verifies against T and becomes an
ordinary P-521 signature when t is added to it, so that whoever sees the
pre-signature and the finished signature computes t.

## It is not post-quantum

A SHRINCS signature cannot be an adaptor signature, and whoever can compute
discrete logarithms on P-521 computes t from T. So a PTLC output's hybrid
leaves carry the same point lock as its ECC leaves, and the lock is as strong
as P-521 and no stronger. The SHRINCS keys in those leaves keep a third party
out. While ECC leaves are enabled this adds no assumption, since every output
can already be spent by whoever forges a P-521 signature. Once ECC leaves are
disabled a node stops offering PTLCs and offers HTLCs. This is why the
[signature modes](signature-modes.md) page's two states matter for PTLCs.

A variant with a hash beside the point in the hybrid leaves was considered
and not adopted. A forwarding node cannot check that a hash matches a point
without a zero-knowledge proof, so the variant is safe only against an
honest sender.

## The outputs

```mermaid
flowchart TD
    O["Offered PTLC output"]
    R["Received PTLC output"]
    OT["timeout leaves<br/>PTLC-timeout transaction<br/>as for an HTLC"]
    OC["claim leaves<br/>PTLC-claim transaction<br/>owner pre-signs under T, remote completes with t"]
    OR["revocation leaves<br/>as for an HTLC"]
    RS["success leaves<br/>PTLC-success transaction<br/>remote pre-signs under T, owner completes with t"]
    RT["timeout leaves<br/>remote spends directly<br/>as for an HTLC"]
    RR["revocation leaves<br/>as for an HTLC"]
    O --> OT
    O --> OC
    O --> OR
    R --> RS
    R --> RT
    R --> RR
```

Each kind of leaf exists in an ECC form and a hybrid form, as on the
[funding tree and output trees](funding-tree.md) page. A received PTLC is a
received HTLC without the hash check. An offered PTLC replaces the remote
node's preimage spend with the PTLC-claim transaction, which the owner signs
in advance with a pre-signature and which pays the remote node's `to_remote`
tree.

## One PTLC, end to end

Take one PTLC that A offers B. It is an output of both commitments:

| Commitment on chain | Spend | Who is paid | Transaction | Delay and revocation leaves on its output |
|---|---|---|---|---|
| A's, where the PTLC is offered | timeout | A, the broadcaster | PTLC-timeout | yes |
| A's, where the PTLC is offered | claim with `t` | B | PTLC-claim | no, B did not broadcast |
| B's, where the PTLC is received | claim with `t` | B, the broadcaster | PTLC-success | yes |
| B's, where the PTLC is received | timeout | A | A's direct spend | no, A did not broadcast |

The delay and revocation leaves punish the node that broadcast a revoked
commitment, so only an output that pays the broadcaster needs them. That is
why the PTLC-claim transaction pays the remote node's plain `to_remote`
tree. Only the second row differs from an HTLC, where B claims with the
preimage in a transaction it builds itself.

A pays C through B. B gets a scalar y in its onion payload, receives T1 from
A, and offers C the point T2 = T1 + y*G. How the tweak travels is not
specified, and this is the usual construction.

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

No PTLC transaction is used on that path. If channel A-B goes on chain with
the PTLC pending and A's commitment confirms, B completes A's pre-signature
on the PTLC-claim transaction with t1, adds its own signature and a fee
input, and broadcasts. A reads its completed signature from the witness,
subtracts the pre-signature it made, and has t1. If B's commitment confirms,
B does the same with the PTLC-success transaction, which pays the
second-level output. If B never learns t1, A takes the funds back after the
expiry. Section 7 of the [PTLC document](../../spec/04-ptlcs.md#7-a-forwarded-ptlc-step-by-step) has the steps.

## Why turn taking helps

The owner's pre-signature on the PTLC-claim transaction is a signature about
the owner's own commitment, which an HTLC never needs. With
[turn taking](turn-taking.md) both commitments at the next height are fixed
when the holder signs, so each `commitment_signed` carries the sender's claim
pre-signatures for its own commitment beside the signatures for the
receiver's, and each node checks all of it before it revokes. BOLT 2's
update protocol would need a later message for them. That comparison is
argued in the design draft's [PTLC section](../../design.md#ptlcs) and was not checked against the earlier
PTLC proposals.

## Sizes

All arithmetic from the spec's [appendix A](../../spec/appendix-sizes.md#5-ptlcs), section 5.

| Spend | ECC leaf | Hybrid leaf | The HTLC spend it replaces |
|---|---:|---:|---|
| Offered, claim by the remote | 502 | 1,103 | 373 and 974 |
| Received, success by the owner | 502 | 1,896 | 574 and 1,970 |

A PTLC adds 910 bytes to `commitment_signed`, as an HTLC does, and one the
sender offered adds 268 more, since a pre-signature is 133 bytes. One
message holds 54 to 70 PTLCs.

## In the code and the models

By the owner's ruling the [ledger](../implementation/ledger.md) records the
kind of lock of each entry, `HashLock` or `PointLock`, and writes it into
the digest a commitment signature signs, so two commitments that differ only
in a lock kind are different commitments. The TLA+, P and Lean models record
it too. No rule of the turn protocol depends on it, and nothing else about a
PTLC is in the code.

## Open

The adaptor signature has no security proof. What happens to a PTLC offered
or pending when ECC leaves are disabled, and how the point and the per-hop
tweak travel in the onion, are not specified. They are listed on the
[open questions](../open-questions.md) page.
