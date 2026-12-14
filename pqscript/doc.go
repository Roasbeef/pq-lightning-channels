// Package pqscript builds the channel's output trees: the leaf scripts of
// every output of docs/spec/03-transactions-and-scripts.md and
// docs/spec/04-ptlcs.md, their TapLeaf hashes, the Merkle root of each tree,
// each leaf's proof and the output script.
//
// The base layer is a proposal with no BIP text, so every form here is an
// assumption about it, the one the Lean model in btclean makes (rules BL1 to
// BL8 of document 3): an output script is `<version> <32-byte root>`, a leaf
// is a leaf version and a script, leaf and branch hashes are BIP 341's, and a
// proof is the leaf version followed by the sibling hashes. The leaf versions
// and the witness version are not fixed by the proposal, so they are the
// parameters of a Rule.
//
// The package transcribes PqChain.Script.Trees, where each tree is a
// merkleroot block: one line per leaf, with the leaf's kind and its
// requirements in script order. Each tree constructor here lists the same
// leaves, in the same order, with the same requirements, and a leaf's script
// is assembled from its requirements as LeanScript assembles it. A Lean
// executable writes the vectors in testdata/vectors/script.json, and the
// tests here reproduce every script, leaf hash, root, proof and output script
// byte for byte.
//
// The boundary exists so that the scripts are written once, as data, and
// the transaction package reads a leaf's requirements to build its witness
// rather than knowing each script by heart.
//
// The code is plain functions over byte slices and fixed arrays, with no
// reflection and no goroutines.
package pqscript
