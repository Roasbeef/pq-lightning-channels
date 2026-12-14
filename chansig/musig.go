package chansig

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"fmt"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/schnorr/musig2"
)

// This file holds the two MuSig2 sessions of a commitment: how their nonces
// are derived, how the signer makes its partial signature, and how the owner
// checks and completes it. It is kept apart from chansig.go because it is the
// only place that touches nonce randomness, which is where MuSig2 is unsafe
// to get wrong.

// leaf names the leaf of the funding tree a MuSig2 session is for. Its value
// is the byte that separates the two sessions' nonces.
type leaf uint8

const (
	leafECC    leaf = 1
	leafHybrid leaf = 2
)

// String returns the leaf's name in the spec.
func (l leaf) String() string {
	if l == leafECC {
		return "funding_ecc"
	}

	return "funding_hybrid"
}

const (
	// verificationTag is the tag of the hash that gives a verification
	// nonce its randomness. It is a placeholder until the spec chooses
	// one.
	verificationTag = "pq-lightning-channels/chansig/verification-nonce/v0"

	// signingTag is the tag of the hash that gives a signing nonce its
	// randomness. It is a placeholder until the spec chooses one.
	signingTag = "pq-lightning-channels/chansig/signing-nonce/v0"
)

var (
	verificationTagHash = sha256.Sum256([]byte(verificationTag))
	signingTagHash      = sha256.Sum256([]byte(signingTag))
)

// taggedHash returns the BIP 340 style tagged hash SHA-256(tagHash ||
// tagHash || parts...).
func taggedHash(tagHash [32]byte, parts ...[]byte) [32]byte {
	h := sha256.New()
	h.Write(tagHash[:])
	h.Write(tagHash[:])
	for _, p := range parts {
		h.Write(p)
	}

	return [32]byte(h.Sum(nil))
}

// heightBytes returns height as eight big-endian bytes.
func heightBytes(height uint64) []byte {
	return binary.BigEndian.AppendUint64(nil, height)
}

// newSession starts a session whose nonce randomness is rand. A session fails
// to start only when the reader is short or the context's key is not in its
// roster, and New rules out both, so a failure here is a bug.
func (n *Node) newSession(rand [32]byte,
	opts ...musig2.SessionOption) *musig2.Session {

	opts = append(opts, musig2.WithNonceReader(bytes.NewReader(rand[:])))
	s, err := n.ctx.NewSession(opts...)
	if err != nil {
		panic(fmt.Sprintf("chansig: musig2 session: %v", err))
	}

	return s
}

// verificationSession returns the owner's session for its own commitment
// height and leaf, started with its verification nonce. The randomness is a
// tagged hash of the nonce seed, the height and the leaf alone (rule KY13),
// and no message is bound, since the nonce is sent before the message is
// known. libp521 also hashes the private key and the roster into the nonce.
func (n *Node) verificationSession(height uint64, l leaf) *musig2.Session {
	rand := taggedHash(
		verificationTagHash, n.seed[:], heightBytes(height), []byte{byte(l)},
	)

	return n.newSession(rand)
}

// signLeaf makes the signer's partial signature for the peer's commitment
// height and leaf l over msg, given the peer's verification nonce, and
// returns it with the signer's public signing nonce.
//
// The signing nonce's randomness is a tagged hash of the private key, the
// nonce seed, the height, the leaf, the message and the peer's nonce, and the
// message is bound into the session too. The signer contributes its nonce
// last, after it has the peer's, so this is BIP 327's deterministic signing:
// two sessions share a secret nonce only if they share the message and every
// other nonce, in which case they produce the same partial signature.
func (n *Node) signLeaf(height uint64, l leaf, msg [32]byte,
	peer [NonceSize]byte) (PartialSigWithNonce, error) {

	var out PartialSigWithNonce

	rand := taggedHash(
		signingTagHash, n.key.Serialize(), n.seed[:],
		heightBytes(height), []byte{byte(l)}, msg[:], peer[:],
	)
	s := n.newSession(rand, musig2.WithMessage(msg))

	if _, err := s.RegisterPubNonce(peer); err != nil {
		return out, fmt.Errorf("%w: %s: %v", ErrBadNonce, l, err)
	}

	// The session is fresh with both nonces in, so Sign fails only if
	// the two nonces sum to the point at infinity, which the peer cannot
	// arrange without knowing the signing nonce in advance.
	partial, err := s.Sign(msg)
	if err != nil {
		return out, fmt.Errorf("%w: %s: %v", ErrBadNonce, l, err)
	}

	// A write to a bytes.Buffer does not fail.
	var buf bytes.Buffer
	_ = partial.Encode(&buf)
	copy(out[:PartialSigSize], buf.Bytes())
	nonce := s.PublicNonce()
	copy(out[PartialSigSize:], nonce[:])

	return out, nil
}

// parsePart splits a partial signature with nonce into the partial signature
// and the signer's public nonce. It rejects a scalar out of range and a nonce
// whose halves are not both valid compressed points.
func parsePart(p PartialSigWithNonce) (*musig2.PartialSignature,
	[NonceSize]byte, error) {

	var nonce [NonceSize]byte

	partial := new(musig2.PartialSignature)
	err := partial.Decode(bytes.NewReader(p[:PartialSigSize]))
	if err != nil {
		return nil, nonce, fmt.Errorf("%w: partial signature: %v",
			ErrMalformed, err)
	}

	copy(nonce[:], p[PartialSigSize:])
	const half = NonceSize / 2
	for _, pt := range [][]byte{nonce[:half], nonce[half:]} {
		if _, err := p521.ParsePubKey(pt); err != nil {
			return nil, nonce, fmt.Errorf("%w: nonce: %v",
				ErrMalformed, err)
		}
	}

	return partial, nonce, nil
}

// completeLeaf checks the peer's partial signature on the node's own
// commitment height for leaf l over msg, and returns the completed signature.
// libp521 has no check of one partial signature, so the owner rebuilds its
// session from its verification nonce, makes its own share and combines the
// two; Combine checks both shares and the final signature. The owner's share
// never leaves this function except inside the completed signature.
func (n *Node) completeLeaf(height uint64, l leaf, msg [32]byte,
	p PartialSigWithNonce) ([CompletedSigSize]byte, error) {

	var out [CompletedSigSize]byte

	partial, nonce, err := parsePart(p)
	if err != nil {
		return out, err
	}

	s := n.verificationSession(height, l)
	if _, err := s.RegisterPubNonce(nonce); err != nil {
		return out, fmt.Errorf("%w: %s: %v", ErrInvalidSignature, l,
			err)
	}
	if _, err := s.Sign(msg); err != nil {
		return out, fmt.Errorf("%w: %s: %v", ErrInvalidSignature, l,
			err)
	}
	if _, err := s.CombineSig(partial); err != nil {
		return out, fmt.Errorf("%w: %s: %v", ErrInvalidSignature, l,
			err)
	}

	copy(out[:], s.FinalSig().Serialize())

	return out, nil
}
