---
title: The pqscript package
type: implementation
updated: 2026-12-21
sources: [docs/formal/chain/README.md, docs/formal/chain/PqGoose/Script/Builders.lean, docs/formal/chain/PqGoose/Script/TreeRep.lean, pqscript/doc.go, pqscript/script.go, pqscript/tree.go, pqscript/trees.go, pqscript/vectors_test.go, docs/formal/chain/PqChain/Script/Trees.lean, testdata/vectors/script.json]
---

# The pqscript package

`pqscript` builds the channel's output trees: each leaf's script, its
`TapLeaf` hash and control proof, the tree's Merkle root and the output
script `<version> <root>` (rules BL1 and BL8 of
[document 3](../../spec/03-transactions-and-scripts.md)). The trees are those
of `PqChain/Script/Trees.lean`: funding, `to_local` and the second-level
output, `to_remote`, and the offered and received HTLC and PTLC outputs,
each with its ECC half and its hybrid half and its leaves in the same
order.

A leaf is a list of requirements in script order: a signature under a key,
a signature under a key the script holds only the SHA-256 of (`funding_hybrid`'s
`P_agg`, since 2026-12-21),
a hash lock with or without the size check, or a relative or absolute lock,
which is always last. The script is assembled from them as btclean's words
are, and the satisfier of [package pqtx](pqtx.md) reads the same list. The
base-layer rule (its witness version and the two leaf versions) is a value
the caller passes, so nothing in the package fixes the proposal's
versions. A key's scheme is its length: 66 bytes for P-521 and 48 for
SHRINCS. Nothing checks that a key is a point on the curve, which Lean does
not check either.

`TestScriptVectors` rebuilds every tree for 13 sets of keys, the toy
channel's and twelve drawn from a seed under two rules, and compares 117
trees and 494 leaves with Lean: each script, leaf hash and proof, and each
root and output script. The lock values cover each push form of a script
number, from `OP_0` to the largest value below 2^31. See
[the chain vectors page](chain-vectors.md).

`make goose` proves Go triples about the package's hashes and trees:
`taggedHash`, `TapBranchHash` and `TapLeafHash` return btclean's hashes;
`Leaf.Script` returns `leafScript`, a token list written for the proof;
`Tree.LeafHash` returns the TapLeaf hash of a leaf's version and that
script; `Tree.Root` of a tree of at least one leaf returns the root of
btclean's balanced tree over the leaf hashes; and `Tree.Proof` returns
btclean's Merkle proof, the leaf version then the path. The proofs take as
a named hypothesis that `sha256.Sum256` computes btclean's SHA-256.
Since 2026-12-15 `leafScript` of each of the 18 leaf shapes the builders
make is proved equal to the script of the matching `LeanScript.Pq.Leaf` of
`PqChain.Script`, and every builder of `trees.go` is proved: `Tree` of the
funding and payment keys, `ToLocal`, `SecondLevel` and the four HTLC and
PTLC builders return a `Tree` that is the PqChain output (`TreeRep`),
leaf for leaf in PqChain's order, given that the Go keys, payment hash and
expiry hold PqChain's, and for the funding keys the same hypothesis on
`sha256.Sum256`; `ToRemote` returns PqChain's payment keys, and the
two revocation helpers return its revocation leaves. Through
`TreeRep`, `Tree.Root` and `Tree.ScriptPubKey` of such a tree return
PqChain's root and output script. `Tree.Proof` is not restated through
`TreeRep`, so the vectors remain the tie from Go's proofs to PqChain's. `Tree.Root` of a tree with no leaves recurses
without end; no caller builds one
([The Go code](../../formal/chain/README.md#the-go-code)).
