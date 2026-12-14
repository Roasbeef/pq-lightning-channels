// Package pqsig signs and verifies the post-quantum half of
// commitment_signed with SHRINCS.
//
// Each node holds one SHRINCS key, its pq_funding_key, whose stateful half is
// a balanced tree of 2**depth one-time leaves. By the owner's ruling, leaf n
// signs commitment number n, and there is no separate counter: the commitment
// number is the SHRINCS state counter. Sign therefore takes the commitment
// number (the "height") and a 32-byte digest, and returns the signature bytes.
//
// What this package does not do. The one property that keeps SHRINCS safe is
// that a leaf never signs two different digests. This package holds no state,
// so it cannot enforce that. The ledger's rule S2 (a commitment number is
// signed once) and exact replay of the stored signature do. A caller that
// signs the same height twice with different digests lets anyone forge. Sign
// is deterministic, so signing the same (key, height, digest) again returns
// the same bytes and a retransmission need not store anything extra.
//
// Past the last leaf the SHRINCS library silently falls back to a stateless
// signature. Here that is the caller's decision: Sign returns an error for a
// height the tree does not cover, and SignStateless is the only way to make
// a stateless signature. Verify accepts a stateless signature only when the
// caller passes allowStateless.
//
// The package keeps its API to plain values (uint64 height, 32-byte digest,
// byte slices) so the state machine can call it without importing SHRINCS.
package pqsig

import (
	"encoding/binary"
	"errors"
	"fmt"

	"github.com/btcsuite/btcd/shrincs"
)

// Context is the SHRINCS context string every commitment signature is made
// under. It separates these signatures from every other use of the key. It is
// a placeholder: the spec has not yet chosen a value.
const Context = "pq-lightning-channels/commitment_signed/v0"

// SeedSize is the size in bytes of the seed GenerateKey consumes.
const SeedSize = shrincs.SeedSize

// PublicKeySize is the size in bytes of a serialized public key.
const PublicKeySize = shrincs.PublicKeySize

// MaxDepth is the deepest tree this package accepts. Generating a key at
// depth d costs on the order of 2**d one-time key generations, so a deeper
// tree is not usable. The bound is the deepest tree the SHRINCS node cache
// holds, and it keeps 1<<depth far from overflowing a uint64.
const MaxDepth = 30

var (
	// ErrBadDepth is returned for a tree depth outside 1 to MaxDepth.
	ErrBadDepth = errors.New("pqsig: depth must be in 1..MaxDepth")

	// ErrHeightOutOfRange is returned by Sign for a height past the last
	// leaf of the tree. The caller must splice to fresh keys or choose
	// SignStateless.
	ErrHeightOutOfRange = errors.New("pqsig: height past the last leaf")

	// ErrStatelessNotAllowed is returned by Verify for a stateless
	// signature when the caller did not allow one.
	ErrStatelessNotAllowed = errors.New("pqsig: stateless signature " +
		"not allowed")

	// ErrWrongLeaf is returned by Verify for a stateful signature whose
	// own encoding names a leaf other than the one for the height, or a
	// tree of another depth.
	ErrWrongLeaf = errors.New("pqsig: signature is from another leaf")

	// ErrInvalidSignature is returned by Verify for a signature that is
	// malformed or does not verify.
	ErrInvalidSignature = errors.New("pqsig: invalid signature")
)

// Signer holds a pq_funding_key private key and the depth of its stateful
// tree. It holds no counter. A Signer must not be used from two goroutines at
// once, and a restored backup of the key is as safe as the ledger that records
// which heights were already signed.
type Signer struct {
	sk    *shrincs.PrivateKey
	depth uint8

	// closing is the number of closing leaves the key has beside its
	// commitment leaves, which is zero for a key from GenerateKey.
	closing uint8
}

// GenerateKey derives a key from a SeedSize-byte seed, which must come from a
// secure random source, with a balanced stateful tree of the given depth. The
// tree holds 2**depth leaves, so it covers heights 0 to 2**depth - 1. The
// cost is on the order of 2**depth one-time key generations, spread over all
// CPUs. The key keeps a cache of tree nodes, so that a signature does not
// recompute the tree.
func GenerateKey(seed []byte, depth uint8) (*Signer, error) {
	if depth < 1 || depth > MaxDepth {
		return nil, ErrBadDepth
	}

	// The depth is within MaxDepth, which is below the library's limit
	// for a balanced tree, so this cannot fail.
	tree, err := shrincs.Balanced(depth)
	if err != nil {
		return nil, fmt.Errorf("pqsig: balanced tree: %w", err)
	}

	return generate(seed, tree, depth, 0)
}

// generate makes the key for a layout whose commitment leaves are a
// balanced tree of the given depth, reached by the first 2**depth state
// counters, and which has the given number of closing leaves after them.
func generate(seed []byte, tree shrincs.Tree, depth,
	closing uint8) (*Signer, error) {

	sk, err := shrincs.GenerateKey(seed, tree, shrincs.WithNodeCache())
	if err != nil {
		return nil, fmt.Errorf("pqsig: generate key: %w", err)
	}

	return &Signer{sk: sk, depth: depth, closing: closing}, nil
}

// PublicKey returns the serialized public key. The verifier must also know
// the tree depth, which the public key does not carry.
func (s *Signer) PublicKey() [PublicKeySize]byte {
	return [PublicKeySize]byte(s.sk.PubKey().Serialize())
}

// Depth returns the depth of the stateful tree.
func (s *Signer) Depth() uint8 {
	return s.depth
}

// MaxHeight returns the last height the stateful tree covers, 2**depth - 1.
func (s *Signer) MaxHeight() uint64 {
	return maxHeight(s.depth)
}

func maxHeight(depth uint8) uint64 {
	return 1<<depth - 1
}

// Sign returns the stateful signature of commitment number height over
// digest.
//
// In a balanced tree the library maps state counter c to leaf index c at
// depth d (shrincs.Tree.Leaf), so the counter passed here is the height
// itself and leaf n signs commitment number n. A key with closing leaves
// keeps that mapping, since the commitment leaves come first in its counter
// order. The signature is a
// pure function of (key, height, digest), as the stateful path draws on no
// randomness. Sign reads the authentication path from the key's node cache,
// and rebuilds one 1,024-leaf subtree when the height moves into a new one.
//
// A height past MaxHeight returns ErrHeightOutOfRange; Sign never falls back
// to a stateless signature. The caller must ensure a height is never signed
// over two different digests; see the package comment.
func (s *Signer) Sign(height uint64, digest [32]byte) ([]byte, error) {
	if height > s.MaxHeight() {
		return nil, ErrHeightOutOfRange
	}

	sig, err := s.sk.Sign(
		digest[:], []byte(Context), shrincs.WithStateCounter(height),
	)
	if err != nil {
		return nil, fmt.Errorf("pqsig: sign: %w", err)
	}

	return sig, nil
}

// SignStateless returns a stateless signature over digest. It uses no leaf,
// so it is safe to repeat, and it is deterministic. It is much larger than a
// stateful signature and carries no height: the digest must commit to the
// commitment number.
func (s *Signer) SignStateless(digest [32]byte) []byte {
	sig, err := s.sk.Sign(digest[:], []byte(Context))
	if err != nil {
		// The context is a constant within the length limit, and
		// the stateless path has no other failure.
		panic(fmt.Sprintf("pqsig: stateless sign: %v", err))
	}

	return sig
}

// IsStateless reports whether sig is encoded as a stateless signature. It
// reads only the first byte and does not verify.
func IsStateless(sig []byte) bool {
	return len(sig) > 0 && sig[0] == shrincs.FXMSSHeight
}

// Verify checks sig as the signature of commitment number height over digest
// under pub, for a key whose tree has the given depth.
//
// For a stateful signature the signature's own encoding names its leaf: a
// height byte, which fixes the tree depth as 255 - byte, and the leaf index
// as a big-endian integer of ceil(depth/8) bytes. Verify requires that depth
// equal the expected depth and the index equal height, and then the library
// checks the whole signature. The index is also hashed into the signed
// digest, so a signature cannot be re-labelled to another leaf. A height
// past the tree has no leaf, so no stateful signature verifies for it.
//
// A stateless signature is accepted only when allowStateless is true. It
// carries no leaf, so it says nothing about height.
func Verify(pub [PublicKeySize]byte, depth uint8, height uint64,
	digest [32]byte, sig []byte, allowStateless bool) error {

	if depth < 1 || depth > MaxDepth {
		return ErrBadDepth
	}

	// A 48-byte array always parses; any 48 bytes are a well-formed key.
	pk, _ := shrincs.ParsePublicKey(pub[:])

	if IsStateless(sig) {
		if !allowStateless {
			return ErrStatelessNotAllowed
		}

		return verifyLib(pk, digest, sig)
	}

	if err := checkLeaf(depth, height, sig); err != nil {
		return err
	}

	return verifyLib(pk, digest, sig)
}

// checkLeaf checks that the leaf a stateful signature names is the one at
// the given depth whose index is height. For a balanced tree that is leaf
// height of a tree of that depth.
func checkLeaf(depth uint8, height uint64, sig []byte) error {
	idxSize := (int(depth) + 7) / 8
	if len(sig) < 1+16+idxSize {
		return ErrInvalidSignature
	}

	if sig[0] != shrincs.FXMSSHeight-depth {
		return ErrWrongLeaf
	}

	var idx [8]byte
	copy(idx[8-idxSize:], sig[1+16:1+16+idxSize])
	if binary.BigEndian.Uint64(idx[:]) != height {
		return ErrWrongLeaf
	}

	return nil
}

// verifyLib runs the library's full verification.
func verifyLib(pk *shrincs.PublicKey, digest [32]byte, sig []byte) error {
	if !shrincs.Verify(digest[:], sig, []byte(Context), pk) {
		return ErrInvalidSignature
	}

	return nil
}
