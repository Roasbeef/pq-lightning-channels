package pqscript

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
)

// This file holds the base layer's parameters, the TapLeaf and TapBranch
// hashes, and a tree's root, proofs and output script, as btclean's
// BtcLean.Script.Pq and LeanScript.Pq.Output define them.

// Rule holds the parameters of the base layer that the proposal does not
// fix: the witness version of the output script (2 to 16) and the leaf
// version of each kind (rules BL1 and BL2). They are the witness and leaf
// version fields of btclean's Rule. Rule has no field for btclean's
// eccDisabled, so code given a Rule cannot tell that it disables ECC leaves.
type Rule struct {
	// WitnessVersion is the output script's witness version.
	WitnessVersion uint8

	// ECCLeafVersion is the leaf version of an ECC leaf.
	ECCLeafVersion uint8

	// PQCLeafVersion is the leaf version of a PQC leaf.
	PQCLeafVersion uint8
}

// LeafVersion returns the leaf version of a kind.
func (r Rule) LeafVersion(k LeafKind) uint8 {
	if k == KindECC {
		return r.ECCLeafVersion
	}

	return r.PQCLeafVersion
}

// taggedHash is BIP 340's tagged hash: SHA-256(SHA-256(tag) || SHA-256(tag)
// || msg). It hashes one concatenation with sha256.Sum256 rather than
// streaming through sha256.New, so that its translation into Lean names no
// hash.Hash interface, which the Goose snapshot cannot resolve.
func taggedHash(tag string, msg []byte) [32]byte {
	t := sha256.Sum256([]byte(tag))
	buf := make([]byte, 0, 64+len(msg))
	buf = append(buf, t[:]...)
	buf = append(buf, t[:]...)
	buf = append(buf, msg...)

	return sha256.Sum256(buf)
}

// appendCompactSize appends Bitcoin's CompactSize encoding of n.
func appendCompactSize(b []byte, n uint64) []byte {
	switch {
	case n < 0xfd:
		return append(b, byte(n))

	case n <= 0xffff:
		b = append(b, 0xfd)
		return binary.LittleEndian.AppendUint16(b, uint16(n))

	case n <= 0xffffffff:
		b = append(b, 0xfe)
		return binary.LittleEndian.AppendUint32(b, uint32(n))

	default:
		b = append(b, 0xff)
		return binary.LittleEndian.AppendUint64(b, n)
	}
}

// TapLeafHash is BIP 341's leaf hash: the tagged hash "TapLeaf" of the leaf
// version, the script's CompactSize length and the script.
func TapLeafHash(version uint8, script []byte) [32]byte {
	msg := make([]byte, 0, 1+9+len(script))
	msg = append(msg, version)
	msg = appendCompactSize(msg, uint64(len(script)))
	msg = append(msg, script...)

	return taggedHash("TapLeaf", msg)
}

// TapBranchHash is BIP 341's branch hash: the tagged hash "TapBranch" of the
// two children, the lesser first. It builds the message by appending rather
// than by copying into halves of an array, so that its Goose proof works on
// whole slices.
func TapBranchHash(a, b [32]byte) [32]byte {
	if bytes.Compare(a[:], b[:]) > 0 {
		a, b = b, a
	}
	msg := make([]byte, 0, 64)
	msg = append(msg, a[:]...)
	msg = append(msg, b[:]...)

	return taggedHash("TapBranch", msg)
}

// Tree is an output's tree: its leaves in the order of their Lean block. A
// block puts its leaves in a balanced tree in that order: a range of leaves
// splits into a left half of half of them, rounded down, and a right half of
// the rest. So two leaves are one branch, four are two pairs, and six are two
// halves of three, each `branch(first, branch(second, third))`.
type Tree struct {
	// Leaves are the tree's leaves, left to right.
	Leaves []Leaf
}

// LeafHash returns the TapLeaf hash of leaf i under the rule's leaf version
// for its kind.
func (t Tree) LeafHash(r Rule, i int) [32]byte {
	l := t.Leaves[i]

	return TapLeafHash(r.LeafVersion(l.Kind), l.Script())
}

// subtree returns the root of leaves lo to hi-1, and appends to path the
// sibling hashes from leaf target up to that root when target is in range.
func (t Tree) subtree(r Rule, lo, hi, target int,
	path [][32]byte) ([32]byte, [][32]byte) {

	if hi-lo == 1 {
		return t.LeafHash(r, lo), path
	}

	mid := lo + (hi-lo)/2
	left, lpath := t.subtree(r, lo, mid, target, nil)
	right, rpath := t.subtree(r, mid, hi, target, nil)
	switch {
	case target >= lo && target < mid:
		path = append(path, lpath...)
		path = append(path, right)

	case target >= mid && target < hi:
		path = append(path, rpath...)
		path = append(path, left)
	}

	return TapBranchHash(left, right), path
}

// Root returns the tree's Merkle root: the 32-byte witness program.
func (t Tree) Root(r Rule) [32]byte {
	root, _ := t.subtree(r, 0, len(t.Leaves), -1, nil)

	return root
}

// Proof returns the proof of leaf i: its leaf version, then the sibling
// hashes from the leaf up to the root (rule BL8).
func (t Tree) Proof(r Rule, i int) []byte {
	_, path := t.subtree(r, 0, len(t.Leaves), i, nil)

	b := make([]byte, 0, 1+32*len(path))
	b = append(b, r.LeafVersion(t.Leaves[i].Kind))
	for _, h := range path {
		b = append(b, h[:]...)
	}

	return b
}

// ScriptPubKey returns the output script `<version> <root>`: the witness
// version's opcode, OP_1 to OP_16, and a push of the 32-byte root (rule BL1).
func (t Tree) ScriptPubKey(r Rule) []byte {
	root := t.Root(r)

	b := make([]byte, 0, 34)
	b = append(b, op1-1+r.WitnessVersion)

	return appendPush(b, root[:])
}
