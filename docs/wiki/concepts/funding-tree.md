---
title: The funding tree and the output trees
type: concept
updated: 2026-12-21
sources: [docs/formal/chain/README.md, docs/design.md, docs/spec/03-transactions-and-scripts.md, docs/raw/2026-12-11-owner-rulings.md, docs/stack-handoff.md]
---

# The funding tree and the output trees

The base layer ([Delving 3338](../sources/delving-3338.md)) has no key path,
so every output of the channel is a script tree. By the owner's rulings of
2026-12-11 ([source](../sources/owner-direction.md)) a tree has two kinds of
leaf and no other: ECC leaves, and hybrid leaves in which each signer gives a
P-521 signature and a SHRINCS signature. No leaf is spent by SHRINCS
signatures alone. The funding tree has exactly two leaves, both at depth 1,
and no identity leaf:

| Leaf | Spent with |
|---|---|
| `funding_ecc` | one P-521 Schnorr signature, a MuSig2 of both funding keys |
| `funding_hybrid` | the same key, whose SHA-256 the leaf holds, a MuSig2 signature under it, and one SHRINCS signature from each node |

This replaces the tree of the ruling of 2026-12-07, which had a third leaf
that two SHRINCS signatures spent alone. The reason given with the new
ruling, as an argument and not a proof: a hybrid leaf is secure if either
scheme is, so a pure SHRINCS leaf beside it only lowers the bar, and a hybrid
leaf beside a pure SHRINCS leaf is never the rational spend.

```mermaid
flowchart TD
    FO["Funding output<br/>commits to the Merkle root, no key path"]
    ROOT["Merkle root"]
    ECC["funding_ecc, ECC leaf<br/>one P-521 Schnorr signature<br/>MuSig2 of both funding keys"]
    HYB["funding_hybrid, hybrid leaf<br/>the MuSig2 signature and<br/>one SHRINCS signature from each node"]

    FO --> ROOT
    ROOT --> ECC
    ROOT --> HYB

    ECC -.- M1(["published while ECC leaves are enabled"])
    HYB -.- M2(["published if the nodes must, and always once ECC leaves are disabled"])
```

A signature is assumed to commit to its leaf, so the MuSig2 signature for
`funding_ecc` and the one for `funding_hybrid` are separate, each with its own
nonces.

Since the owner's ruling of 2026-12-21 (issue 83) `funding_hybrid` holds
`SHA256(P_agg)` and not `P_agg`, which the witness supplies above the MuSig2
signature. A channel announcement reveals this leaf, and `P_agg` must not be
published while the channel is open. A verifier rebuilds the leaf from the hash
and both `pq_funding_key`s, and the root from that leaf and the hash of
`funding_ecc`. The script is 137 bytes, was 168, and a spend through the leaf
costs 36 more bytes of witness. The proof itself is specified in
pq-lightning-gossip, where it is still stated against the earlier tree. Every script here is an assumption about a proposal with no BIP text,
and every hybrid leaf additionally assumes that one PQC leaf can check a P-521
key and a SHRINCS key with separate checks.

The commitment outputs (`to_local`, `to_remote`, the HTLC outputs and the
second-level outputs) follow the same pattern: ECC leaves, and hybrid leaves
in which each key check is followed by the matching SHRINCS key check. The
hybrid revocation leaf also checks the per-commitment secret against its hash,
because SHRINCS keys cannot be derived by tweak. The
[spec, document 3](../../spec/03-transactions-and-scripts.md) lists each leaf, script, tree shape and
witness, and the design draft has the size of each spend. On each update the
receiver verifies both sets of signatures before it revokes its previous
commitment, so a state whose hybrid-leaf signatures are missing or invalid is
not a state (rule C7 and property P3). The nodes expect to publish only the
ECC-leaf signatures. When ECC leaves are disabled, the channel stops
exchanging them and carries on with the hybrid ones, so P-521 and MuSig2 stay
for the life of the channel ([the two states](signature-modes.md)).

In the Lean package the aggregate key is libp521's MuSig2 key aggregation of
the two funding keys, and a funding spend is checked with a signature two
MuSig2 sessions make ([P-521 in the Lean
package](../implementation/p521-lean.md)).

Open: whether a PQC leaf can check both kinds of key, MuSig2 on P-521, and the
fee-bumping limit once ECC leaves are disabled. See
[open questions](../open-questions.md).
