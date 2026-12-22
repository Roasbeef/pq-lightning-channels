// Package chansig makes and checks the signatures commitment_signed carries
// for the funding output, so that the state machine's driver can sign and
// verify a commitment without knowing about MuSig2, P-521 or SHRINCS.
//
// The funding output has two leaves (docs/spec/03-transactions-and-scripts.md,
// section 3). The ECC leaf funding_ecc is <P_agg> OP_CHECKSIG, and the hybrid
// leaf funding_hybrid is OP_DUP OP_SHA256 <SHA256(P_agg)> OP_EQUALVERIFY
// OP_CHECKSIGVERIFY <pq_funding_1> OP_CHECKSIGVERIFY <pq_funding_2>
// OP_CHECKSIG, where P_agg is the untweaked two-of-two MuSig2 aggregate of the
// two nodes' P-521 funding keys, sorted. The hybrid leaf holds only the hash of
// P_agg, and the witness that spends it carries the key.
// For the receiver's commitment, commitment_signed carries three signatures
// (section 7 of the same document): a MuSig2 partial signature with the
// signer's public nonce for funding_ecc, the same for funding_hybrid, and a
// SHRINCS signature by the signer's pq_funding_key over the funding_hybrid
// signature hash, made with leaf n for commitment number n. The two leaves
// have different signature hashes, because a BIP 341 script-path signature
// hash commits to the leaf, so the caller passes two messages (Messages).
//
// All of the P-521 arithmetic is libp521's (github.com/roasbeef/libp521):
// key aggregation, nonces, partial signatures and their combination. This
// package arranges the inputs, derives the nonce randomness, and checks the
// encoding.
//
// Nonces. Each MuSig2 session of a commitment has two nonces. The owner of
// commitment k, the node that will broadcast it, has a verification nonce
// for k and each leaf, which it sends to the peer ahead of time
// (VerificationNonces). The peer signs commitment k with a signing nonce and
// sends the public half with its partial signature. Both are derived, never
// drawn at random:
//
//   - The owner's verification nonce for k and a leaf comes from 32 bytes
//     that are a tagged SHA-256 of its secret nonce seed, k and the leaf, as
//     rule KY13 recommends. The node stores no secret nonce and sends the same
//     nonce for k after a reconnection.
//   - The signer's signing nonce comes from 32 bytes that are a tagged SHA-256
//     of its secret funding key, its nonce seed, k, the leaf, the message and
//     the owner's verification nonce, and the message is also bound into the
//     nonce by libp521. This is the pattern of BIP 327's deterministic signing
//     for the last signer to contribute a nonce: any change to the message or
//     to the other nonce changes the signing nonce, so one secret nonce never
//     signs two sessions. It makes Sign deterministic, so a retransmission
//     re-signs to the same bytes (rule MC8). Rule KY13 says a signing nonce
//     MUST NOT be derived from a secret, k and the leaf; this derivation also
//     takes the message and the peer's nonce, which is the reason that rule
//     gives, and chansig/README.md records it as a choice.
//
// Checking a partial signature. libp521 exports no check of one partial
// signature on its own. So the owner checks the peer's by rebuilding its own
// session from its verification nonce for that height and leaf, registering
// the peer's nonce, making its own partial signature, and combining the two,
// which checks each share and the final signature (Verify and Complete). Its
// own share is never returned.
//
// Hazard: the completed signature reveals the owner's share. The combined
// 132-byte signature is the sum of the two shares, so the peer, who knows its
// own share, learns the owner's from it. The owner's verification nonce for a
// height is fixed, so every completed signature the owner releases at one
// height for a different challenge gives the peer another share made with
// the same secret nonce. The challenge changes with the message and also with
// the peer's signing nonce, so a retransmission of the same commitment with a
// fresh peer nonce is a second challenge. A MuSig2 nonce has two secret
// scalars, so three such shares let the peer compute the owner's funding key.
// A node may therefore complete and publish only the first peer partial
// signature and nonce it persisted at that height (rule KY12), and a share
// computed to check a signature that it rejects is discarded, never released.
// This package keeps no state and cannot enforce that; the turn protocol's
// rules S2 and C7 mean an honest node accepts and persists one commitment per
// height.
//
// What the caller supplies. The two messages come from the caller, and this
// package assumes they are the BIP 341 signature hashes of the commitment
// transaction for the two leaves, which commit to the commitment number.
// Nothing here checks that. The SHRINCS signature signs Messages.FundingHybrid
// as is, so a stateless SHRINCS signature, which names no leaf, is tied to its
// height only through that hash.
package chansig

import (
	"errors"
	"fmt"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/schnorr"
	"github.com/roasbeef/libp521/schnorr/musig2"
	"github.com/roasbeef/pq-lightning-channels/pqsig"
)

const (
	// PrivateKeySize is the size of a P-521 funding private key.
	PrivateKeySize = p521.PrivKeyBytesLen

	// FundingKeySize is the size of a P-521 funding public key as the
	// nodes exchange it: a parity byte then the x coordinate. Key
	// aggregation takes the full point.
	FundingKeySize = p521.PubKeyBytesLenCompressed

	// AggregateKeySize is the size of P_agg, the x-only aggregate key, as
	// funding_ecc holds it and as funding_hybrid hashes it.
	AggregateKeySize = schnorr.PubKeyBytesLen

	// NonceSeedSize is the size of a node's secret nonce seed.
	NonceSeedSize = 32

	// NonceSize is the size of a public MuSig2 nonce: two compressed
	// P-521 points.
	NonceSize = musig2.PubNonceSize

	// PartialSigSize is the size of a MuSig2 partial signature: one
	// scalar.
	PartialSigSize = 66

	// PartialSigWithNonceSize is the size of the wire field
	// partial_signature_with_nonce: the partial signature, then the
	// signer's public nonce.
	PartialSigWithNonceSize = PartialSigSize + NonceSize

	// CompletedSigSize is the size of a completed signature under P_agg.
	CompletedSigSize = schnorr.SignatureSize
)

var (
	// ErrBadKey is returned by New for a key or seed that cannot be used.
	ErrBadKey = errors.New("chansig: bad key")

	// ErrMalformed is returned for a signature whose encoding does not
	// parse: a short input, a partial signature scalar out of range, a
	// nonce that is not two valid points, or a SHRINCS part of a length
	// SHRINCS cannot have.
	ErrMalformed = errors.New("chansig: malformed signature")

	// ErrBadNonce is returned by Sign for a peer verification nonce that
	// is not two valid points or that equals the signer's own nonce.
	ErrBadNonce = errors.New("chansig: bad musig2 nonce")

	// ErrInvalidSignature is returned when a partial signature does not
	// verify. A SHRINCS signature that does not verify returns the error
	// from pqsig, wrapped.
	ErrInvalidSignature = errors.New("chansig: invalid signature")
)

// Messages are the two signature hashes of one commitment transaction, one
// for each leaf of the funding tree.
type Messages struct {
	// FundingECC is the signature hash for a spend through funding_ecc.
	FundingECC [32]byte

	// FundingHybrid is the signature hash for a spend through
	// funding_hybrid. The SHRINCS signature signs it too.
	FundingHybrid [32]byte
}

// Nonces are a node's two public verification nonces for one of its own
// commitments, one for each leaf's MuSig2 session.
type Nonces struct {
	// ECC is the nonce of the funding_ecc session.
	ECC [NonceSize]byte

	// Hybrid is the nonce of the funding_hybrid session.
	Hybrid [NonceSize]byte
}

// PartialSigWithNonce is the wire field partial_signature_with_nonce: a
// 66-byte partial signature, then the signer's 134-byte public nonce.
type PartialSigWithNonce [PartialSigWithNonceSize]byte

// Signature is what commitment_signed carries for the funding output.
type Signature struct {
	// ECC is partial_signature_with_nonce, for funding_ecc.
	ECC PartialSigWithNonce

	// Hybrid is hybrid_partial_signature_with_nonce, for funding_hybrid.
	Hybrid PartialSigWithNonce

	// PQ is pq_commitment_signature: the SHRINCS signature of the
	// signer's pq_funding_key over Messages.FundingHybrid.
	PQ []byte
}

// Completed holds the two completed signatures of the owner's commitment, one
// for each leaf, each a 132-byte signature under P_agg. A node may release
// them only for the one commitment it persisted at their height; see the
// package comment.
type Completed struct {
	// ECC is the signature for a spend through funding_ecc.
	ECC [CompletedSigSize]byte

	// Hybrid is the signature for a spend through funding_hybrid.
	Hybrid [CompletedSigSize]byte
}

// NodeKeys are a node's own secrets for one channel.
type NodeKeys struct {
	// FundingKey is the private scalar of the node's P-521 funding key.
	FundingKey [PrivateKeySize]byte

	// NonceSeed is the per-channel secret the node's nonces are derived
	// from. It must be secret, must not be all zero, and must never be
	// shared between channels.
	NonceSeed [NonceSeedSize]byte

	// PQFundingKey is the node's pq_funding_key.
	PQFundingKey *pqsig.Signer

	// AllowStateless lets Sign make a stateless SHRINCS signature at a
	// height past the last leaf. Without it, signing there is an error.
	AllowStateless bool
}

// PeerKeys are the peer's public keys and the parameters needed to check its
// signatures.
type PeerKeys struct {
	// FundingKey is the peer's P-521 funding public key, compressed.
	FundingKey [FundingKeySize]byte

	// PQFundingKey is the peer's pq_funding_key.
	PQFundingKey [pqsig.PublicKeySize]byte

	// Depth is the depth of the peer's pq_funding_key tree.
	Depth uint8

	// AllowStateless lets the peer's SHRINCS signature be stateless.
	AllowStateless bool
}

// Node signs the peer's commitments and checks the peer's signatures on the
// node's own commitments, for one channel. It keeps no per-height state: a
// nonce is recomputed whenever it is needed, so a restart loses nothing. A
// Node must not be used from two goroutines at once, as pqsig requires of its
// key.
type Node struct {
	key       *p521.PrivateKey
	ctx       *musig2.Context
	agg       [AggregateKeySize]byte
	own       [FundingKeySize]byte
	seed      [NonceSeedSize]byte
	pq        *pqsig.Signer
	stateless bool
	peer      PeerKeys
}

// New returns the Node for own and peer. Every key is checked here, never at
// signing: a funding private key out of range, a peer funding key that is not
// a point or equals the node's own, an all-zero nonce seed, a missing
// pq_funding_key, and a peer tree depth outside pqsig's range are ErrBadKey.
func New(own NodeKeys, peer PeerKeys) (*Node, error) {
	key, err := p521.ParsePrivateKey(own.FundingKey[:])
	if err != nil {
		return nil, fmt.Errorf("%w: funding key: %v", ErrBadKey, err)
	}
	peerKey, err := p521.ParsePubKey(peer.FundingKey[:])
	if err != nil {
		return nil, fmt.Errorf("%w: peer funding key: %v", ErrBadKey,
			err)
	}
	if own.NonceSeed == ([NonceSeedSize]byte{}) {
		return nil, fmt.Errorf("%w: nonce seed is zero", ErrBadKey)
	}
	if own.PQFundingKey == nil {
		return nil, fmt.Errorf("%w: no pq_funding_key", ErrBadKey)
	}
	if peer.Depth < 1 || peer.Depth > pqsig.MaxDepth {
		return nil, fmt.Errorf("%w: %w", ErrBadKey, pqsig.ErrBadDepth)
	}

	// Both nodes sort the roster, so they agree on P_agg without
	// agreeing on an order (rule FO1). libp521 refuses a roster with the
	// same key twice.
	ctx, err := musig2.NewContext(key, true, musig2.WithKnownSigners(
		[]*p521.PublicKey{key.PubKey(), peerKey},
	))
	if err != nil {
		return nil, fmt.Errorf("%w: musig2 context: %v", ErrBadKey, err)
	}

	// CombinedKey fails only for a context with no roster, which
	// NewContext never returns.
	combined, _ := ctx.CombinedKey()

	return &Node{
		key:       key,
		ctx:       ctx,
		agg:       [AggregateKeySize]byte(schnorr.SerializePubKey(combined)),
		own:       [FundingKeySize]byte(key.PubKey().SerializeCompressed()),
		seed:      own.NonceSeed,
		pq:        own.PQFundingKey,
		stateless: own.AllowStateless,
		peer:      peer,
	}, nil
}

// AggregateKey returns P_agg, the x-only aggregate of the two funding keys
// that both leaves of the funding tree check. Both nodes compute the same key.
// A completed signature verifies under it.
func (n *Node) AggregateKey() [AggregateKeySize]byte {
	return n.agg
}

// FundingKey returns the node's own P-521 funding public key, compressed:
// what the peer passes as PeerKeys.FundingKey.
func (n *Node) FundingKey() [FundingKeySize]byte {
	return n.own
}

// VerificationNonces returns the node's public verification nonces for its
// own commitment number height, which it sends to the peer ahead of time so
// the peer can sign that commitment. They depend only on the node's keys, its
// nonce seed and the height, so they are the same after a restart.
func (n *Node) VerificationNonces(height uint64) Nonces {
	return Nonces{
		ECC:    n.verificationSession(height, leafECC).PublicNonce(),
		Hybrid: n.verificationSession(height, leafHybrid).PublicNonce(),
	}
}

// Sign signs the peer's commitment number height, whose signature hashes are
// msgs, given the peer's verification nonces for that height. It returns the
// two partial signatures with their signing nonces and the SHRINCS signature
// of leaf height over msgs.FundingHybrid.
//
// Past the last leaf of the pq_funding_key it returns an error wrapping
// pqsig.ErrHeightOutOfRange, unless the node allows stateless signatures, in
// which case the SHRINCS signature is stateless. Sign is deterministic: the
// same height, messages and peer nonces give the same bytes, so a
// retransmission may sign again. The caller must still never ask for one
// height with two different messages (rule LF2).
func (n *Node) Sign(height uint64, msgs Messages,
	peer Nonces) (Signature, error) {

	var (
		sig Signature
		err error
	)
	if height > n.pq.MaxHeight() && n.stateless {
		sig.PQ = n.pq.SignStateless(msgs.FundingHybrid)
	} else {
		sig.PQ, err = n.pq.Sign(height, msgs.FundingHybrid)
		if err != nil {
			return Signature{}, fmt.Errorf("chansig: %w", err)
		}
	}

	sig.ECC, err = n.signLeaf(height, leafECC, msgs.FundingECC, peer.ECC)
	if err != nil {
		return Signature{}, err
	}
	sig.Hybrid, err = n.signLeaf(
		height, leafHybrid, msgs.FundingHybrid, peer.Hybrid,
	)
	if err != nil {
		return Signature{}, err
	}

	return sig, nil
}

// Verify checks sig as the peer's signature of the node's own commitment
// number height, whose signature hashes are msgs. It returns nil if both
// partial signatures and the SHRINCS signature verify. The owner's own shares,
// computed to check the partial signatures, are discarded.
func (n *Node) Verify(height uint64, msgs Messages, sig Signature) error {
	_, err := n.Complete(height, msgs, sig)
	return err
}

// Complete checks sig as Verify does and returns the two completed signatures
// under P_agg. It is deterministic, so completing the same signature again
// returns the same bytes. A node may release the result only for the one
// commitment it persisted at height; see the package comment.
func (n *Node) Complete(height uint64, msgs Messages,
	sig Signature) (Completed, error) {

	err := pqsig.Verify(
		n.peer.PQFundingKey, n.peer.Depth, height, msgs.FundingHybrid,
		sig.PQ, n.peer.AllowStateless,
	)
	if err != nil {
		return Completed{}, fmt.Errorf("chansig: %w", err)
	}

	var c Completed
	c.ECC, err = n.completeLeaf(height, leafECC, msgs.FundingECC, sig.ECC)
	if err != nil {
		return Completed{}, err
	}
	c.Hybrid, err = n.completeLeaf(
		height, leafHybrid, msgs.FundingHybrid, sig.Hybrid,
	)
	if err != nil {
		return Completed{}, err
	}

	return c, nil
}
