---
title: "Source: the base-layer proposal on Delving Bitcoin"
type: source
updated: 2026-12-11
sources: [docs/raw/2026-12-07-delving-3338-base-layer.md, docs/design.md]
---

# Source: the base-layer proposal on Delving Bitcoin

Topic 3338 proposes a new output type that commits to the root of a Merkle
tree of scripts, with no key path. Leaves come in two versions: PQC leaves,
whose signature is SHRINCS or a hybrid of SHRINCS and P-521, and ECC leaves,
whose signature is P-521. There is no secp256k1 in the new output type. ECC
leaves may be disabled by a later soft fork, and the thread confirms the
intended shape of a tree: zero or more ECC leaves and at least one PQC leaf.

This is the reason every output in the design is a tree with ECC leaves and
hybrid leaves, the hybrid ones being PQC leaves that check a P-521 key and a
SHRINCS key. It has no BIP text, so every script, leaf version and leaf hash in
the repository is an assumption (stated in [design.md](../../design.md) and
repeated in [open questions](../open-questions.md)). Its own gap, a MuSig2 for
P-521, is one this design depends on and does not attempt. See the
[raw record](../../raw/2026-12-07-delving-3338-base-layer.md) for what was read.
