package pqsig

import (
	"errors"
	"fmt"

	"github.com/btcsuite/btcd/shrincs"
)

// A stateful SHRINCS signature costs 16 bytes for each level between its
// leaf and the root. In a balanced tree every leaf is at the bottom, so a
// closing signature is as large as a commitment signature. A cooperative
// close through the hybrid funding leaf puts two of them on chain, and a
// channel closes once, so those are the signatures worth making small.
//
// A key with closing leaves is laid out as
//
//	             root
//	           /      \
//	  commitment     closing
//	  leaves, a      leaves, an
//	  balanced       unbalanced
//	  tree           chain
//
// The commitment leaves sit one level deeper than they would in a balanced
// tree alone, which costs 16 bytes on each commitment signature. The closing
// leaves hang off a left-leaning chain under the root's right child: the
// first is two levels below the root, and each later one is a level deeper,
// so the first attempt at a close has the smallest signature and each
// replacement by fee adds 16 bytes.
//
// The verifier of the base layer does not see the layout: it checks one
// leaf, its position and its authentication path. The layout is an agreement
// between the two nodes of a channel, which is why VerifyWithClosing and
// VerifyClosing take it as arguments. Each checks a signature against the
// layout it is given: a verifier told the wrong layout for a key can accept
// a leaf of one kind as the other, once the key has as many closing leaves
// as its depth. This is a proposal that the spec has
// not adopted (issue 37): rule LF3 still takes the closing leaves from the
// top of a balanced tree.

// MaxClosingLeaves is the most closing leaves a key may have. It is the
// longest chain whose leaves the library can address below a right turn. A
// chain is not worth making that long: from its twentieth leaf on, a closing
// signature is no smaller than a commitment signature of the same key at
// depth 20.
const MaxClosingLeaves = 64

var (
	// ErrBadClosing is returned for a number of closing leaves outside 1
	// to MaxClosingLeaves.
	ErrBadClosing = errors.New("pqsig: closing leaves must be in " +
		"1..MaxClosingLeaves")

	// ErrNoClosingLeaf is returned for a closing leaf the key does not
	// have.
	ErrNoClosingLeaf = errors.New("pqsig: no such closing leaf")
)

// closingTree returns the layout of a key whose commitment leaves are a
// balanced tree of the given depth and which has the given number of closing
// leaves.
func closingTree(depth, closing uint8) (shrincs.Tree, error) {
	if depth < 1 || depth > MaxDepth {
		return shrincs.Tree{}, ErrBadDepth
	}
	if closing < 1 || closing > MaxClosingLeaves {
		return shrincs.Tree{}, ErrBadClosing
	}

	// Both bounds above are inside the library's, so neither call can
	// fail. An unbalanced chain of depth c has c+1 leaves.
	commitments, err := shrincs.Balanced(depth)
	if err != nil {
		return shrincs.Tree{}, fmt.Errorf("pqsig: balanced tree: %w", err)
	}
	tree, err := shrincs.Join(commitments, shrincs.Unbalanced(closing-1))
	if err != nil {
		return shrincs.Tree{}, fmt.Errorf("pqsig: join: %w", err)
	}

	return tree, nil
}

// closingLeaf returns closing leaf i of the layout, whose state counters
// follow those of the 2**depth commitment leaves.
func closingLeaf(tree shrincs.Tree, depth, closing, i uint8) (shrincs.Leaf,
	error) {

	if i >= closing {
		return shrincs.Leaf{}, ErrNoClosingLeaf
	}

	leaf, ok := tree.Leaf(1<<depth + uint64(i))
	if !ok {
		return shrincs.Leaf{}, ErrNoClosingLeaf
	}

	return leaf, nil
}

// GenerateKeyWithClosing derives a key as GenerateKey does, with the given
// number of closing leaves beside its 2**depth commitment leaves. Leaf n of
// the commitment leaves still signs commitment number n, through Sign.
func GenerateKeyWithClosing(seed []byte, depth, closing uint8) (*Signer,
	error) {

	tree, err := closingTree(depth, closing)
	if err != nil {
		return nil, err
	}

	return generate(seed, tree, depth, closing)
}

// ClosingLeaves returns the number of closing leaves the key has, which is
// zero for a key from GenerateKey.
func (s *Signer) ClosingLeaves() uint8 {
	return s.closing
}

// SignClosing returns the stateful signature of closing leaf i over digest.
// It fails with ErrNoClosingLeaf if the key has no such leaf.
//
// A closing leaf is a one-time key like any other: the caller must ensure
// that leaf i is never used for two different digests, by recording which
// leaf signs which closing transaction before the signature is released.
func (s *Signer) SignClosing(i uint8, digest [32]byte) ([]byte, error) {
	if i >= s.closing {
		return nil, ErrNoClosingLeaf
	}

	sig, err := s.sk.Sign(
		digest[:], []byte(Context),
		shrincs.WithStateCounter(1<<s.depth+uint64(i)),
	)
	if err != nil {
		return nil, fmt.Errorf("pqsig: sign closing: %w", err)
	}

	return sig, nil
}

// verifyAt checks sig over digest under pub as a stateful signature by the
// given leaf, or as a stateless signature when that is allowed.
func verifyAt(pub [PublicKeySize]byte, leaf shrincs.Leaf, digest [32]byte,
	sig []byte, allowStateless bool) error {

	// A 48-byte array always parses; any 48 bytes are a well-formed key.
	pk, _ := shrincs.ParsePublicKey(pub[:])

	if IsStateless(sig) {
		if !allowStateless {
			return ErrStatelessNotAllowed
		}

		return verifyLib(pk, digest, sig)
	}

	if err := checkLeaf(leaf.Depth(), leaf.Index(), sig); err != nil {
		return err
	}

	return verifyLib(pk, digest, sig)
}

// VerifyWithClosing is Verify for a key generated by GenerateKeyWithClosing:
// it checks sig as the signature of commitment number height, by the leaf
// that the layout with the given depth and number of closing leaves gives
// that height. A signature by a closing leaf, or by a leaf of a key without
// closing leaves, fails with ErrWrongLeaf.
func VerifyWithClosing(pub [PublicKeySize]byte, depth, closing uint8,
	height uint64, digest [32]byte, sig []byte, allowStateless bool) error {

	tree, err := closingTree(depth, closing)
	if err != nil {
		return err
	}

	// The commitment leaves are the first 2**depth counters. A height
	// past them has no commitment leaf, and must not be read as a
	// closing leaf, so no stateful signature verifies for it. A
	// stateless signature names no leaf, and verifyAt ignores the leaf
	// for one.
	if height > maxHeight(depth) && !IsStateless(sig) {
		return ErrWrongLeaf
	}
	leaf, _ := tree.Leaf(height)

	return verifyAt(pub, leaf, digest, sig, allowStateless)
}

// VerifyClosing checks sig as the signature of closing leaf i over digest
// under pub, for a key with the given depth and number of closing leaves. A
// signature by any other leaf fails with ErrWrongLeaf.
func VerifyClosing(pub [PublicKeySize]byte, depth, closing, i uint8,
	digest [32]byte, sig []byte, allowStateless bool) error {

	tree, err := closingTree(depth, closing)
	if err != nil {
		return err
	}
	leaf, err := closingLeaf(tree, depth, closing, i)
	if err != nil {
		return err
	}

	return verifyAt(pub, leaf, digest, sig, allowStateless)
}

// CommitmentSignatureSize returns the size in bytes of a stateful commitment
// signature under a key with the given depth and closing leaves.
func CommitmentSignatureSize(depth, closing uint8) (int, error) {
	tree, err := closingTree(depth, closing)
	if err != nil {
		return 0, err
	}
	leaf, _ := tree.Leaf(0)

	return leaf.SignatureSize(), nil
}

// ClosingSignatureSize returns the size in bytes of a stateful signature by
// closing leaf i of a key with the given depth and closing leaves.
func ClosingSignatureSize(depth, closing, i uint8) (int, error) {
	tree, err := closingTree(depth, closing)
	if err != nil {
		return 0, err
	}
	leaf, err := closingLeaf(tree, depth, closing, i)
	if err != nil {
		return 0, err
	}

	return leaf.SignatureSize(), nil
}
