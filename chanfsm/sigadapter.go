package chanfsm

import (
	"crypto/sha256"

	"github.com/roasbeef/pq-lightning-channels/chansig"
	"github.com/roasbeef/pq-lightning-channels/ledger"
)

// This file closes the signature seam of sig.go with package chansig. The
// boundary exists because the two packages name a commitment differently:
// the ledger reduces a commitment to a Digest string, and chansig signs a
// 32-byte digest. The adapter turns one into the other and does nothing
// else. It holds no key, chooses no mode and keeps no state; the mode and the
// keys are fixed when the chansig.Signer or chansig.Verifier is built.

// DigestHash returns the 32 bytes chansig signs for a ledger digest: its
// SHA-256. It stands in for the sighash of the commitment transaction, which
// this repository does not build. Both nodes compute the same ledger digest
// for the same commitment, so they compute the same hash.
func DigestHash(d ledger.Digest) [32]byte {
	return sha256.Sum256([]byte(d))
}

// chansigSigner is a chansig.Signer seen as a Signer.
type chansigSigner struct {
	s chansig.Signer
}

// SignerOf returns s as the Signer the state machine's driver uses.
func SignerOf(s chansig.Signer) Signer {
	return chansigSigner{s: s}
}

// SignCommitment signs the hash of the digest at the given height.
//
// NOTE: This implements the Signer interface.
func (c chansigSigner) SignCommitment(height uint64,
	digest ledger.Digest) ([]byte, error) {

	return c.s.Sign(height, DigestHash(digest))
}

// chansigVerifier is a chansig.Verifier seen as a Verifier.
type chansigVerifier struct {
	v chansig.Verifier
}

// VerifierOf returns v as the Verifier the state machine's driver uses.
func VerifierOf(v chansig.Verifier) Verifier {
	return chansigVerifier{v: v}
}

// VerifyCommitment reports whether sig verifies over the hash of the digest
// at the given height.
//
// NOTE: This implements the Verifier interface.
func (c chansigVerifier) VerifyCommitment(height uint64,
	digest ledger.Digest, sig []byte) bool {

	return c.v.Verify(height, DigestHash(digest), sig) == nil
}
