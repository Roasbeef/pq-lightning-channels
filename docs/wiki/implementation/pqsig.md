---
title: The pqsig package
type: implementation
updated: 2026-12-14
sources: [pqsig/README.md, pqsig/pqsig.go, pqsig/closing.go, docs/formal/lean/README.md, docs/formal/chain/README.md, go.mod]
---

# The pqsig package

`pqsig` is the SHRINCS half of `commitment_signed`: signatures over a 32-byte
digest where leaf *n* of a node's `pq_funding_key` signs commitment number *n*
and there is no separate counter ([why](../concepts/commitment-number-is-leaf.md)).
It is built on the implementation in btcd pull request 2707
([source](../sources/btcd-pr-2707.md)).

`Verify` reads the height byte and the leaf index spelled out in a stateful
signature and requires depth and index to equal the expected depth and the
commitment's height before the library checks the signature. That is the
receiver-side leaf check that section 11 of the [turn protocol](../../spec/01-turn-protocol.md#11-not-specified-here) had left open, in the form
the encoding allows. The verifier supplies the tree depth, since the public key
does not carry it. The package refuses to sign past the last leaf and makes the
stateless path an explicit call, so what to do at the end of a tree is the
caller's choice. Signing draws no randomness, so a retransmission re-signs to the
same bytes. The `Signer` holds no state: the leaf index is the `height` argument, and nothing in the package reads the disk, so that the in-flight commitment is persisted before a signature is released is a duty of the driver, not something this code enforces. The Lean models of that rule are described in the [Lean README](../../../docs/formal/lean/README.md), and whether the signer should take proof of persistence is open ([open questions](../open-questions.md), issue 26). The Lean package on btclean states this package's closing-leaf checks and its signature sizes as theorems over btclean's transcription of the library's signer, and reproduces keys and signatures this package and the library make ([SHRINCS in the chain README](../../../docs/formal/chain/README.md#shrincs)). Since 2026-12-14 it also models a funding-key signer whose counter is the ledger model's height and proves that it uses no leaf for two commitment messages in any reachable state (`funding_no_leaf_reuse`); that signer is a model beside the ledger model, and this package's `Signer` still holds no state.

Every key is generated with the SHRINCS node cache, which keeps the top of the
tree and the 1,024-leaf bottom subtree holding the leaf in use, so a signature
reads its authentication path from memory; the first signature in each new bottom
subtree rebuilds that subtree. `MaxDepth` is 30, the deepest tree the cache
holds. Before the cache a stateful signature recomputed the whole tree, and cost
grew about fourfold per two levels; the measurements before and after, and the
depth-20 figures, are on the
[cost of signing page](../concepts/cost-of-signing.md). The package README is
[here](../../../pqsig/README.md).

The package also has a second layout, not used by the rest of the code: a key
with a few closing leaves on a short chain under the root, so that a closing
signature is smaller than a commitment signature. It is a proposal the spec
has not adopted, described on the
[closing leaves page](../concepts/closing-leaves.md).
