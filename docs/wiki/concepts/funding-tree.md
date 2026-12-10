---
title: The funding tree and the output trees
type: concept
updated: 2026-12-10
sources: [docs/design.md, docs/stack-handoff.md]
---

# The funding tree and the output trees

The base layer ([Delving 3338](../sources/delving-3338.md)) has no key path,
so every output of the channel is a script tree with an ECC half and a PQC
half, as the design draft sets out. The funding tree has exactly three
leaves, by the owner's ruling and with no identity leaf:

| Leaf | Spent with |
|---|---|
| ECC | one P-521 Schnorr signature, a MuSig2 of both funding keys |
| PQC | a SHRINCS two-of-two, one signature from each node |
| Combined | the MuSig2 signature and both SHRINCS signatures |

The diagram shows the tree. The dotted links name the signature mode each
leaf matches.

```mermaid
flowchart TD
    FO["Funding output<br/>commits to the Merkle root, no key path"]
    ROOT["Merkle root"]
    BR["Branch"]
    ECC["ECC leaf<br/>one P-521 Schnorr signature<br/>MuSig2 of both funding keys"]
    PQC["PQC leaf<br/>SHRINCS two-of-two<br/>one signature from each node"]
    COMB["Combined leaf<br/>the MuSig2 signature and<br/>both SHRINCS signatures"]

    FO --> ROOT
    ROOT --> ECC
    ROOT --> BR
    BR --> PQC
    BR --> COMB

    ECC -.- M1(["ECC mode"])
    PQC -.- M2(["PQC mode"])
    COMB -.- M3(["hybrid mode"])
```

The ECC leaf sits one level above the other two so the common spend has the
shortest proof. The funding keys sign the channel announcement over the
revealed leaves, as BOLTs pull request 1371 does with `merkle_root_hash`; the
proof is specified in pq-lightning-gossip. The three leaves match the three
[signature modes](signature-modes.md). Every script here is an assumption about
a proposal with no BIP text, and the combined leaf additionally assumes that
one leaf can check a P-521 signature and SHRINCS signatures together.

The commitment outputs (`to_local`, `to_remote`, the HTLC outputs and the
second-level transactions) follow the same pattern, with revocation by hash in
the PQC leaves because SHRINCS keys cannot be derived by tweak. The design
draft's tables list each leaf. On each update the receiver verifies every
signature in both halves before it revokes its previous commitment, so a state
whose PQC half is missing or invalid is not a state (rule C7 and property P3).
When ECC leaves are disabled, the channel stops exchanging ECC signatures and
carries on.

Open: when a channel spends through the combined leaf, MuSig2 on P-521, and
the fee-bumping limit of PQC-only spends. See [open questions](../open-questions.md).
