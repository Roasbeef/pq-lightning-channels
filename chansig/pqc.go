package chansig

import (
	"fmt"

	"github.com/roasbeef/pq-lightning-channels/pqsig"
)

// This file holds the PQC half, a thin adapter over package pqsig that adds
// the tagged message and the caller's choice about stateless signatures.

// pqcSigner is the PQC half's signer: leaf height of the sender's
// pq_funding_key signs the tagged message, the same in every mode, so leaf
// height signs the same bytes in ModePQC and ModeHybrid. It inherits pqsig's
// rule that it must not be used from two goroutines at once.
type pqcSigner struct {
	mode           Mode
	key            *pqsig.Signer
	allowStateless bool
}

// newPQCSigner returns the PQC half for mode over key, which must be set.
func newPQCSigner(mode Mode, key *pqsig.Signer,
	allowStateless bool) (*pqcSigner, error) {

	if key == nil {
		return nil, fmt.Errorf("%w: no pq_funding_key", ErrBadKey)
	}

	return &pqcSigner{
		mode:           mode,
		key:            key,
		allowStateless: allowStateless,
	}, nil
}

// Mode returns the mode the half signs for.
func (s *pqcSigner) Mode() Mode {
	return s.mode
}

// PublicKey returns the pqsig.PublicKeySize-byte SHRINCS public key.
func (s *pqcSigner) PublicKey() []byte {
	pub := s.key.PublicKey()
	return pub[:]
}

// Sign returns the stateful signature of leaf height over the tagged message.
// Past the last leaf it returns pqsig.ErrHeightOutOfRange, unless the signer
// allows stateless signatures, in which case it signs statelessly. The tagged
// message binds the height, which a stateless signature otherwise lacks.
func (s *pqcSigner) Sign(height uint64, digest [32]byte) ([]byte, error) {
	msg := message(halfPQC, height, digest)

	if height > s.key.MaxHeight() && s.allowStateless {
		return s.key.SignStateless(msg), nil
	}

	return s.key.Sign(height, msg)
}

// pqcVerifier is the PQC half's verifier.
type pqcVerifier struct {
	mode           Mode
	pub            [pqsig.PublicKeySize]byte
	depth          uint8
	allowStateless bool
}

// newPQCVerifier checks the public key's length and the tree depth for mode.
func newPQCVerifier(mode Mode, pub []byte, depth uint8,
	allowStateless bool) (*pqcVerifier, error) {

	if len(pub) != pqsig.PublicKeySize {
		return nil, fmt.Errorf("%w: pqc public key is %d bytes",
			ErrBadKey, len(pub))
	}
	if depth < 1 || depth > pqsig.MaxDepth {
		return nil, fmt.Errorf("%w: %w", ErrBadKey, pqsig.ErrBadDepth)
	}

	return &pqcVerifier{
		mode:           mode,
		pub:            [pqsig.PublicKeySize]byte(pub),
		depth:          depth,
		allowStateless: allowStateless,
	}, nil
}

// Mode returns the mode the half verifies for.
func (v *pqcVerifier) Mode() Mode {
	return v.mode
}

// Verify checks sig with pqsig.Verify over the tagged message, which requires
// a stateful signature to come from leaf height.
func (v *pqcVerifier) Verify(height uint64, digest [32]byte,
	sig []byte) error {

	msg := message(halfPQC, height, digest)

	return pqsig.Verify(
		v.pub, v.depth, height, msg, sig, v.allowStateless,
	)
}
