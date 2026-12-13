// Package chansig signs and verifies the signature in commitment_signed in
// one of three modes, so that a channel type can choose how its commitment
// signature is made by naming one Mode byte.
//
// The three modes match the three leaves of the funding tree in
// docs/design.md. ModeECC is the ECC leaf: one elliptic-curve signature.
// ModePQC is the PQC leaf: one SHRINCS signature from the sender's
// pq_funding_key, made by package pqsig. ModeHybrid is the combined leaf: both,
// and a verifier accepts the signature only when both halves verify, which is
// the "both halves or neither" property P3 of docs/spec/01-turn-protocol.md
// as seen by one signature.
//
// The ECC half is a stand-in. The design calls for P-521, and the ECC leaf is
// a two-of-two MuSig2 key, so the real ECC half of commitment_signed is a
// MuSig2 partial signature with a nonce exchange. Neither P-521 Schnorr for
// channels nor MuSig2 on P-521 exists in a library or a spec. This package
// uses a single-signer BIP 340 Schnorr signature on secp256k1 by the sender's
// funding key in its place, behind the same Signer and Verifier interfaces, so
// that the P-521 half can replace it without touching callers. The MuSig2 form
// of the half is in musig.go but is not wired into Signer or Verifier, because
// it needs a nonce exchange that commitment_signed does not yet carry; see
// chansig/README.md.
//
// What the caller supplies. The 32-byte digest comes from the caller, and this
// package assumes it commits to the commitment transaction, and through it to
// the channel and the commitment number. This package does not check that.
//
// Domain separation. Neither half signs the caller's digest directly. Each
// half signs a BIP 340 style tagged hash of a byte naming the half, the height
// as eight big-endian bytes, and the digest (see message). Binding the height
// gives the ECC half, which has no leaf index, the same tie to the commitment
// number that the PQC half's leaf gives it, and it ties a stateless SHRINCS
// signature, which has no leaf either, to its height. The tag is a placeholder
// until the spec chooses one.
//
// The mode is not signed, because each half of a hybrid signature must stand
// alone: the ECC leaf and the PQC leaf of the funding tree are each spent
// with one half, and falling back to the SHRINCS half is the point of
// ModeHybrid. So a half verifies in every mode that has it, and leaf n of a
// pq_funding_key signs the same message in ModePQC and ModeHybrid, which means
// a change of mode never makes a leaf sign two messages. Downgrade protection
// lies in the verifier's configured mode instead: a ModeHybrid verifier
// requires both halves, and a ModeECC or ModePQC verifier rejects a
// hybrid-encoded signature as bytes rather than reading one half out of it.
//
// Determinism. A retransmission of commitment_signed must be byte for byte the
// original (spec rule C4). The PQC half is a pure function of (key, height,
// digest), as pqsig documents. The ECC half uses btcec's default nonce, which
// is derived by RFC 6979 from the private key and the signed hash, and never
// passes auxiliary randomness, so it is also a pure function of (key, height,
// digest). The cost is that the nonce does not get the extra protection BIP
// 340's auxiliary randomness gives against fault and side-channel attacks.
// The hybrid signature is deterministic because both halves are.
package chansig

import (
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"

	"github.com/roasbeef/pq-lightning-channels/pqsig"
)

// Mode selects how a commitment signature is made. Its value is the one byte a
// channel type uses to name its mode. The zero value is not a mode.
type Mode uint8

const (
	// ModeECC makes one elliptic-curve signature. In the design this is
	// P-521; here it is secp256k1 BIP 340 Schnorr standing in for it.
	ModeECC Mode = 1

	// ModePQC makes one SHRINCS signature with the sender's
	// pq_funding_key.
	ModePQC Mode = 2

	// ModeHybrid makes both and requires both to verify.
	ModeHybrid Mode = 3
)

// String returns the name of the mode.
func (m Mode) String() string {
	switch m {
	case ModeECC:
		return "ecc"
	case ModePQC:
		return "pqc"
	case ModeHybrid:
		return "hybrid"
	default:
		return fmt.Sprintf("unknown(%d)", uint8(m))
	}
}

// Tag is the tag of the hash each half signs. It is a placeholder: the spec has
// not yet chosen a value.
const Tag = "pq-lightning-channels/chansig/v0"

var (
	// ErrUnknownMode is returned by NewSigner and NewVerifier for a mode
	// byte that names no mode.
	ErrUnknownMode = errors.New("chansig: unknown mode")

	// ErrBadKey is returned at construction for a private key or public
	// key that cannot be used.
	ErrBadKey = errors.New("chansig: bad key")

	// ErrMalformed is returned by a hybrid verifier for a signature whose
	// encoding does not parse into exactly two halves.
	ErrMalformed = errors.New("chansig: malformed hybrid signature")

	// ErrInvalidSignature is returned when the ECC half does not verify.
	// A PQC half that does not verify returns the error from pqsig.
	ErrInvalidSignature = errors.New("chansig: invalid signature")
)

// Signer makes the commitment signature of one node: its signature on the
// peer's commitment number height, whose transaction the caller has hashed to
// digest. It holds the node's own private keys.
type Signer interface {
	// Mode returns the mode the signer signs in.
	Mode() Mode

	// PublicKey returns the public key bytes a peer passes to NewVerifier
	// in the same mode.
	PublicKey() []byte

	// Sign returns the signature of commitment number height over digest.
	// It is deterministic in every mode.
	Sign(height uint64, digest [32]byte) ([]byte, error)
}

// Verifier checks the peer's commitment signatures. It holds the peer's public
// keys. This is the seam the state machine calls with height, digest and
// signature bytes.
type Verifier interface {
	// Mode returns the mode the verifier accepts.
	Mode() Mode

	// Verify returns nil if sig is a valid signature of commitment number
	// height over digest in the verifier's mode, and an error otherwise.
	Verify(height uint64, digest [32]byte, sig []byte) error
}

// SignerKeys are a node's own keys. A mode reads only the keys its halves use.
type SignerKeys struct {
	// ECC is the private scalar of the funding key, used by ModeECC and
	// ModeHybrid. It must be in 1 to n-1 for the secp256k1 order n.
	ECC [32]byte

	// PQC is the pq_funding_key, used by ModePQC and ModeHybrid.
	PQC *pqsig.Signer

	// AllowStateless lets the PQC half sign statelessly at a height past
	// the last leaf of PQC's tree. Without it, signing there is an error.
	AllowStateless bool
}

// VerifierKeys are the peer's public keys and the channel parameters needed to
// check its signatures.
type VerifierKeys struct {
	// PublicKey is the peer's Signer.PublicKey for the same mode: 32
	// bytes for ModeECC, pqsig.PublicKeySize bytes for ModePQC, and the
	// two concatenated, ECC first, for ModeHybrid.
	PublicKey []byte

	// Depth is the depth of the peer's pq_funding_key tree, read by
	// ModePQC and ModeHybrid.
	Depth uint8

	// AllowStateless lets the PQC half be a stateless signature, read by
	// ModePQC and ModeHybrid.
	AllowStateless bool
}

// NewSigner returns the signer for mode over keys. An unknown mode or a key
// the mode needs but cannot use is an error here, never at signing.
func NewSigner(mode Mode, keys SignerKeys) (Signer, error) {
	switch mode {
	case ModeECC:
		return newECCSigner(mode, keys.ECC)

	case ModePQC:
		return newPQCSigner(mode, keys.PQC, keys.AllowStateless)

	case ModeHybrid:
		ecc, err := newECCSigner(mode, keys.ECC)
		if err != nil {
			return nil, err
		}
		pqc, err := newPQCSigner(mode, keys.PQC, keys.AllowStateless)
		if err != nil {
			return nil, err
		}

		return &hybridSigner{ecc: ecc, pqc: pqc}, nil

	default:
		return nil, fmt.Errorf("%w: %d", ErrUnknownMode, uint8(mode))
	}
}

// NewVerifier returns the verifier for mode over keys. An unknown mode or a
// key the mode cannot use is an error here, never at verification.
func NewVerifier(mode Mode, keys VerifierKeys) (Verifier, error) {
	switch mode {
	case ModeECC:
		return newECCVerifier(mode, keys.PublicKey)

	case ModePQC:
		return newPQCVerifier(
			mode, keys.PublicKey, keys.Depth, keys.AllowStateless,
		)

	case ModeHybrid:
		if len(keys.PublicKey) != eccPubKeySize+pqsig.PublicKeySize {
			return nil, fmt.Errorf("%w: hybrid public key is %d "+
				"bytes", ErrBadKey, len(keys.PublicKey))
		}
		ecc, err := newECCVerifier(
			mode, keys.PublicKey[:eccPubKeySize],
		)
		if err != nil {
			return nil, err
		}
		pqc, err := newPQCVerifier(
			mode, keys.PublicKey[eccPubKeySize:], keys.Depth,
			keys.AllowStateless,
		)
		if err != nil {
			return nil, err
		}

		return &hybridVerifier{ecc: ecc, pqc: pqc}, nil

	default:
		return nil, fmt.Errorf("%w: %d", ErrUnknownMode, uint8(mode))
	}
}

// half names which half of a signature a message is for.
type half uint8

const (
	halfECC half = 1
	halfPQC half = 2
)

// tagHash is SHA-256 of Tag, computed once.
var tagHash = sha256.Sum256([]byte(Tag))

// message returns what a half signs: the BIP 340 style tagged hash
// SHA-256(SHA-256(Tag) || SHA-256(Tag) || half || height || digest), with
// height as eight big-endian bytes. The mode is deliberately not in it; see
// the package comment.
func message(h half, height uint64, digest [32]byte) [32]byte {
	var buf [32 + 32 + 1 + 8 + 32]byte
	copy(buf[0:32], tagHash[:])
	copy(buf[32:64], tagHash[:])
	buf[64] = byte(h)
	binary.BigEndian.PutUint64(buf[65:73], height)
	copy(buf[73:], digest[:])

	return sha256.Sum256(buf[:])
}
