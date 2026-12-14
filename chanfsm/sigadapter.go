package chanfsm

import (
	"crypto/sha256"

	"github.com/roasbeef/pq-lightning-channels/chansig"
	"github.com/roasbeef/pq-lightning-channels/ledger"
)

// This file closes the signature seam of sig.go with package chansig. The
// boundary exists because the two packages name a commitment differently:
// the ledger reduces a commitment to a Digest string, and chansig signs the
// two signature hashes of a commitment transaction, one for each leaf of the
// funding tree, and carries its result as a chansig.Signature. The adapter
// turns one into the other and does nothing else. It holds no key and keeps
// no state; the keys are fixed when the chansig.Node is built.

// Tags of the two stand-in signature hashes. They are placeholders, as the
// hashes are.
const (
	fundingECCTag    = "pq-lightning-channels/chanfsm/funding_ecc/v0"
	fundingHybridTag = "pq-lightning-channels/chanfsm/funding_hybrid/v0"
)

// DigestMessages returns the two messages chansig signs for a ledger digest:
// a tagged SHA-256 of the digest for each leaf, SHA-256(SHA-256(tag) ||
// SHA-256(tag) || digest). They stand in for the BIP 341 signature hashes of
// the commitment transaction for funding_ecc and funding_hybrid, which this
// repository does not build. Like those, they differ by leaf, and both nodes
// compute the same ledger digest for the same commitment, so they compute the
// same messages. The ledger's digest names the commitment number, so the
// messages commit to it, as a real signature hash does.
func DigestMessages(d ledger.Digest) chansig.Messages {
	tagged := func(tag string) [32]byte {
		t := sha256.Sum256([]byte(tag))
		buf := make([]byte, 0, 64+len(d))
		buf = append(buf, t[:]...)
		buf = append(buf, t[:]...)
		buf = append(buf, d...)

		return sha256.Sum256(buf)
	}

	return chansig.Messages{
		FundingECC:    tagged(fundingECCTag),
		FundingHybrid: tagged(fundingHybridTag),
	}
}

// chansigSigner is a chansig.Node seen as a Signer.
type chansigSigner struct {
	n          *chansig.Node
	peerNonces func(height uint64) chansig.Nonces
}

// SignerOf returns n as the Signer the state machine's driver uses.
// peerNonces returns the peer's verification nonces for the peer's
// commitment at a height. The nonce exchange is not in the ledger's messages
// (spec rules MV2 and ME1 put it in revoke_and_ack, channel_ready and
// channel_reestablish), so the driver supplies the nonces from outside the
// machine; the simulation asks the peer's chansig.Node directly.
func SignerOf(n *chansig.Node,
	peerNonces func(height uint64) chansig.Nonces) Signer {

	return chansigSigner{n: n, peerNonces: peerNonces}
}

// SignCommitment signs the messages of the digest at the given height and
// returns the signature's flat encoding.
//
// NOTE: This implements the Signer interface.
func (c chansigSigner) SignCommitment(height uint64,
	digest ledger.Digest) ([]byte, error) {

	sig, err := c.n.Sign(height, DigestMessages(digest),
		c.peerNonces(height))
	if err != nil {
		return nil, err
	}

	return sig.Bytes(), nil
}

// chansigVerifier is a chansig.Node seen as a Verifier.
type chansigVerifier struct {
	n *chansig.Node
}

// VerifierOf returns n as the Verifier the state machine's driver uses.
func VerifierOf(n *chansig.Node) Verifier {
	return chansigVerifier{n: n}
}

// VerifyCommitment reports whether sig parses and verifies over the messages
// of the digest at the given height.
//
// NOTE: This implements the Verifier interface.
func (c chansigVerifier) VerifyCommitment(height uint64,
	digest ledger.Digest, sig []byte) bool {

	s, err := chansig.ParseSignature(sig)
	if err != nil {
		return false
	}

	return c.n.Verify(height, DigestMessages(digest), s) == nil
}
