package chansig

import (
	"fmt"

	"github.com/btcsuite/btcd/btcec/v2"
	"github.com/btcsuite/btcd/btcec/v2/schnorr"
)

// This file holds the single-signer ECC half that Signer and Verifier use.
// The MuSig2 form of the half is in musig.go and is not wired in. Replacing
// the curve with P-521 touches this file and musig.go, the two that import an
// elliptic-curve library.

// eccPubKeySize is the size of the ECC half's public key: a BIP 340 x-only
// secp256k1 key.
const eccPubKeySize = schnorr.PubKeyBytesLen

// eccSigner is the ECC half's signer. It stands in for the P-521 half of the
// design, and for its MuSig2 partial signature, with a single-signer BIP 340
// Schnorr signature on secp256k1 by the sender's funding key. It signs the
// same tagged message in ModeECC and as the half of ModeHybrid, so its
// signature is the same bytes in both. The mode is kept only for Mode.
type eccSigner struct {
	mode Mode
	key  *btcec.PrivateKey
}

// newECCSigner returns the ECC half for mode, rejecting a scalar that is zero
// or not below the group order.
func newECCSigner(mode Mode, priv [32]byte) (*eccSigner, error) {
	var k btcec.ModNScalar
	if overflow := k.SetBytes(&priv); overflow != 0 || k.IsZero() {
		return nil, fmt.Errorf("%w: ecc private key out of range",
			ErrBadKey)
	}

	return &eccSigner{mode: mode, key: btcec.PrivKeyFromScalar(&k)}, nil
}

// Mode returns the mode the half signs for.
func (s *eccSigner) Mode() Mode {
	return s.mode
}

// PublicKey returns the 32-byte x-only public key.
func (s *eccSigner) PublicKey() []byte {
	return schnorr.SerializePubKey(s.key.PubKey())
}

// Sign returns the 64-byte BIP 340 signature over the tagged message. The
// nonce comes from RFC 6979, with no auxiliary randomness, so the signature is
// deterministic.
func (s *eccSigner) Sign(height uint64, digest [32]byte) ([]byte, error) {
	msg := message(halfECC, height, digest)

	sig, err := schnorr.Sign(s.key, msg[:])
	if err != nil {
		return nil, fmt.Errorf("chansig: ecc sign: %w", err)
	}

	return sig.Serialize(), nil
}

// eccVerifier is the ECC half's verifier, the counterpart of eccSigner, and
// likewise a stand-in for the P-521 half.
type eccVerifier struct {
	mode Mode
	pub  *btcec.PublicKey
}

// newECCVerifier parses a 32-byte x-only public key for mode.
func newECCVerifier(mode Mode, pub []byte) (*eccVerifier, error) {
	pk, err := schnorr.ParsePubKey(pub)
	if err != nil {
		return nil, fmt.Errorf("%w: ecc public key: %v", ErrBadKey, err)
	}

	return &eccVerifier{mode: mode, pub: pk}, nil
}

// Mode returns the mode the half verifies for.
func (v *eccVerifier) Mode() Mode {
	return v.mode
}

// Verify checks a 64-byte BIP 340 signature over the tagged message. Any other
// length fails to parse, so a hybrid signature handed to a ModeECC verifier is
// rejected rather than read for its first half.
func (v *eccVerifier) Verify(height uint64, digest [32]byte,
	sig []byte) error {

	s, err := schnorr.ParseSignature(sig)
	if err != nil {
		return fmt.Errorf("%w: %v", ErrInvalidSignature, err)
	}

	msg := message(halfECC, height, digest)
	if !s.Verify(msg[:], v.pub) {
		return ErrInvalidSignature
	}

	return nil
}
