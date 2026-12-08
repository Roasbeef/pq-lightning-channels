package chansig

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"

	"github.com/btcsuite/btcd/btcec/v2"
	"github.com/btcsuite/btcd/btcec/v2/schnorr"
	"github.com/btcsuite/btcd/btcec/v2/schnorr/musig2"
)

// This file holds the two-party MuSig2 form of the ECC half: the funding
// output's ECC leaf is a MuSig2 key of both funding keys, so the ECC half of
// commitment_signed is a MuSig2 partial signature, made the way lnd makes it
// for simple taproot channels (lnwallet/musig_session.go). It is not yet wired
// into the modes: Signer and Verifier still use the single-signer half in
// ecc.go. secp256k1 stands in for P-521 here as it does there.
//
// The scheme has two nonces per commitment. The owner of a commitment, the
// node that will broadcast it, has a verification nonce for each height,
// derived from a per-channel seed and the height, so that its secret half is
// never written to disk; it sends the public half to the peer ahead of time.
// The peer signs the owner's commitment with a fresh signing nonce made at
// signing time and sends the public half of it with the partial signature.
// The owner verifies the partial signature on receipt and completes the
// signature with its own partial signature only when it broadcasts.
//
// Every piece of arithmetic is the musig2 package's: key aggregation, nonce
// generation and aggregation, partial signing and verification, and
// combination. This file only arranges the inputs.

const (
	// MuSig2PubKeySize is the size of a funding public key in the MuSig2
	// key set: a compressed secp256k1 point. Key aggregation takes full
	// points, not BIP 340 x-only keys.
	MuSig2PubKeySize = btcec.PubKeyBytesLenCompressed

	// MuSig2NonceSize is the size of a public MuSig2 nonce: two
	// compressed points.
	MuSig2NonceSize = musig2.PubNonceSize

	// PartialSigSize is the size of a MuSig2 partial signature: the
	// scalar s.
	PartialSigSize = 32

	// PartialSigWithNonceSize is the size of the ECC half in its MuSig2
	// form: the partial signature followed by the signer's public signing
	// nonce, as lnd's lnwire.PartialSigWithNonce encodes it.
	PartialSigWithNonceSize = PartialSigSize + MuSig2NonceSize

	// AggregateKeySize is the size of the aggregate key the completed
	// signature verifies under: a BIP 340 x-only key.
	AggregateKeySize = schnorr.PubKeyBytesLen
)

// nonceTag is the tag of the hash that turns the nonce seed and a height into
// the randomness of that height's verification nonce. Like Tag, it is a
// placeholder.
const nonceTag = "pq-lightning-channels/chansig/musig2-nonce/v0"

var (
	// ErrBadNonce is returned for a public nonce that is not two valid
	// compressed points.
	ErrBadNonce = errors.New("chansig: bad musig2 nonce")

	// ErrBadPartialSig is returned for a partial signature with nonce
	// that is not PartialSigWithNonceSize bytes, or whose scalar is not
	// below the group order.
	ErrBadPartialSig = errors.New("chansig: malformed partial signature")
)

// MuSig2Config is one node's view of a channel's MuSig2 funding key.
type MuSig2Config struct {
	// LocalKey is the private scalar of the node's own funding key. It
	// must be in 1 to n-1 for the secp256k1 order n.
	LocalKey [32]byte

	// RemoteKey is the peer's funding public key, MuSig2PubKeySize bytes.
	RemoteKey []byte

	// NonceSeed is the per-channel secret from which the node's
	// verification nonces are derived. It stands in for lnd's taproot
	// nonce shachain, which is itself derived from the revocation root
	// (chanstate.DeriveMusig2Shachain); like that shachain it must be
	// secret and must never be shared between channels.
	NonceSeed [32]byte

	// ScriptRoot, if set, is the 32-byte root of the scripts the
	// aggregate key is tweaked with, as BIP 341 tweaks an internal key.
	// If nil the aggregate key is used untweaked.
	ScriptRoot []byte
}

// MuSig2 makes and checks the MuSig2 form of the ECC half for one node of a
// channel. It holds the node's own funding key and nonce seed and the peer's
// funding public key, and it keeps no per-height state: a verification nonce
// is recomputed from the seed whenever it is needed, so a restart loses
// nothing.
//
// The caller must keep one rule that this type cannot keep for it, because it
// needs durable state: at each height, Complete is called with only one
// partial signature, the one persisted with the commitment. Completing two
// different partial signatures at one height signs twice with the same
// secret verification nonce. See chansig/README.md.
type MuSig2 struct {
	local     *btcec.PrivateKey
	remote    *btcec.PublicKey
	keys      []*btcec.PublicKey
	seed      [32]byte
	agg       *musig2.AggregateKey
	signOpts  []musig2.SignOption
	root      []byte
	nonceHash [32]byte
}

// NewMuSig2 returns the MuSig2 ECC half for cfg. A key out of range, a peer
// key that does not parse, or a script root that is not 32 bytes is an error
// here, never at signing.
func NewMuSig2(cfg MuSig2Config) (*MuSig2, error) {
	var k btcec.ModNScalar
	if overflow := k.SetBytes(&cfg.LocalKey); overflow != 0 || k.IsZero() {
		return nil, fmt.Errorf("%w: musig2 private key out of range",
			ErrBadKey)
	}
	local := btcec.PrivKeyFromScalar(&k)

	if len(cfg.RemoteKey) != MuSig2PubKeySize {
		return nil, fmt.Errorf("%w: musig2 remote key is %d bytes",
			ErrBadKey, len(cfg.RemoteKey))
	}
	remote, err := btcec.ParsePubKey(cfg.RemoteKey)
	if err != nil {
		return nil, fmt.Errorf("%w: musig2 remote key: %v", ErrBadKey,
			err)
	}

	if cfg.ScriptRoot != nil && len(cfg.ScriptRoot) != 32 {
		return nil, fmt.Errorf("%w: script root is %d bytes",
			ErrBadKey, len(cfg.ScriptRoot))
	}

	// Both nodes sort the key set, so they agree on it without agreeing
	// on an order.
	keys := []*btcec.PublicKey{local.PubKey(), remote}
	signOpts := []musig2.SignOption{musig2.WithSortedKeys()}
	var aggOpts []musig2.KeyAggOption
	if cfg.ScriptRoot != nil {
		signOpts = append(
			signOpts, musig2.WithTaprootSignTweak(cfg.ScriptRoot),
		)
		aggOpts = append(
			aggOpts, musig2.WithTaprootKeyTweak(cfg.ScriptRoot),
		)
	}

	agg, _, _, err := musig2.AggregateKeys(keys, true, aggOpts...)
	if err != nil {
		return nil, fmt.Errorf("%w: musig2 aggregate: %v", ErrBadKey,
			err)
	}

	return &MuSig2{
		local:     local,
		remote:    remote,
		keys:      keys,
		seed:      cfg.NonceSeed,
		agg:       agg,
		signOpts:  signOpts,
		root:      cfg.ScriptRoot,
		nonceHash: sha256.Sum256([]byte(nonceTag)),
	}, nil
}

// LocalPublicKey returns the node's own funding public key,
// MuSig2PubKeySize bytes: what the peer passes as its RemoteKey.
func (m *MuSig2) LocalPublicKey() []byte {
	return m.local.PubKey().SerializeCompressed()
}

// AggregateKey returns the x-only aggregate key, tweaked by the script root
// if there is one. A completed signature verifies under it with
// schnorr.Verify.
func (m *MuSig2) AggregateKey() []byte {
	return schnorr.SerializePubKey(m.agg.FinalKey)
}

// InternalKey returns the x-only aggregate key before any tweak.
func (m *MuSig2) InternalKey() []byte {
	return schnorr.SerializePubKey(m.agg.PreTweakedKey)
}

// verificationNonces derives the node's verification nonces, secret and
// public, for its own commitment number height. The randomness is a tagged
// hash of the seed and the height, fed to musig2.GenNonces in place of its
// CSPRNG, as lnd feeds it a shachain preimage (NewMusigVerificationNonce).
// Nothing else goes in, so the result depends only on the seed, the height
// and the node's public key.
func (m *MuSig2) verificationNonces(height uint64) *musig2.Nonces {
	var buf [32 + 32 + 32 + 8]byte
	copy(buf[0:32], m.nonceHash[:])
	copy(buf[32:64], m.nonceHash[:])
	copy(buf[64:96], m.seed[:])
	binary.BigEndian.PutUint64(buf[96:], height)
	rand := sha256.Sum256(buf[:])

	// GenNonces fails only when the reader fails or the public key is
	// missing, and neither can happen here.
	nonces, err := musig2.GenNonces(
		musig2.WithPublicKey(m.local.PubKey()),
		musig2.WithCustomRand(bytes.NewReader(rand[:])),
	)
	if err != nil {
		panic(fmt.Sprintf("chansig: verification nonce: %v", err))
	}

	return nonces
}

// VerificationNonce returns the public verification nonce for the node's own
// commitment number height. The node sends it to the peer, which needs it to
// sign that commitment. It is the same after a restart, since it depends only
// on the seed and the height.
func (m *MuSig2) VerificationNonce(height uint64) [MuSig2NonceSize]byte {
	return m.verificationNonces(height).PubNonce
}

// SignRemote signs the peer's commitment number height, whose transaction the
// caller hashed to digest, given the peer's verification nonce for that
// height. It makes a fresh signing nonce, so two calls return different
// bytes, and returns the PartialSigWithNonceSize-byte partial signature with
// the public signing nonce. The secret signing nonce is not kept.
func (m *MuSig2) SignRemote(height uint64, digest [32]byte,
	remoteNonce [MuSig2NonceSize]byte) ([]byte, error) {

	if err := checkNonce(remoteNonce); err != nil {
		return nil, err
	}

	msg := message(halfECC, height, digest)

	signing, err := musig2.GenNonces(
		musig2.WithPublicKey(m.local.PubKey()),
		musig2.WithNonceSecretKeyAux(m.local),
		musig2.WithNonceCombinedKeyAux(m.agg.FinalKey),
		musig2.WithNonceMessageAux(msg),
	)
	if err != nil {
		return nil, fmt.Errorf("chansig: signing nonce: %w", err)
	}

	aggNonce, err := musig2.AggregateNonces(
		[][MuSig2NonceSize]byte{signing.PubNonce, remoteNonce},
	)
	if err != nil {
		return nil, fmt.Errorf("chansig: aggregate nonces: %w", err)
	}

	sig, err := musig2.Sign(
		signing.SecNonce, m.local, aggNonce, m.keys, msg, m.signOpts...,
	)
	if err != nil {
		return nil, fmt.Errorf("chansig: musig2 sign: %w", err)
	}

	out := make([]byte, 0, PartialSigWithNonceSize)
	s := sig.S.Bytes()
	out = append(out, s[:]...)
	out = append(out, signing.PubNonce[:]...)

	return out, nil
}

// checkNonce returns ErrBadNonce unless both halves of a public nonce are
// valid compressed points. musig2.AggregateNonces is not enough: it accepts
// 33 zero bytes as the point at infinity, which BIP 327 allows in an
// aggregate nonce but not in one signer's nonce. lnd checks the same way
// (lnwire.ValidateMusig2Nonce).
func checkNonce(nonce [MuSig2NonceSize]byte) error {
	const half = btcec.PubKeyBytesLenCompressed
	for _, p := range [][]byte{nonce[:half], nonce[half:]} {
		if _, err := btcec.ParsePubKey(p); err != nil {
			return fmt.Errorf("%w: %v", ErrBadNonce, err)
		}
	}

	return nil
}

// parsePartialSig splits a partial signature with nonce into its scalar and
// the signer's public nonce.
func parsePartialSig(sig []byte) (*musig2.PartialSignature,
	[MuSig2NonceSize]byte, error) {

	var nonce [MuSig2NonceSize]byte
	if len(sig) != PartialSigWithNonceSize {
		return nil, nonce, fmt.Errorf("%w: %d bytes", ErrBadPartialSig,
			len(sig))
	}

	var sBytes [PartialSigSize]byte
	copy(sBytes[:], sig[:PartialSigSize])
	s := new(btcec.ModNScalar)
	if s.SetBytes(&sBytes) != 0 {
		return nil, nonce, fmt.Errorf("%w: s overflows",
			ErrBadPartialSig)
	}
	copy(nonce[:], sig[PartialSigSize:])
	if err := checkNonce(nonce); err != nil {
		return nil, nonce, err
	}

	return &musig2.PartialSignature{S: s}, nonce, nil
}

// verifyRemote checks the peer's partial signature on the node's own
// commitment number height and returns it with the aggregate nonce and the
// message, which Complete needs.
func (m *MuSig2) verifyRemote(height uint64, digest [32]byte,
	sig []byte) (*musig2.PartialSignature, [MuSig2NonceSize]byte, [32]byte,
	error) {

	var aggNonce [MuSig2NonceSize]byte
	msg := message(halfECC, height, digest)

	partial, signerNonce, err := parsePartialSig(sig)
	if err != nil {
		return nil, aggNonce, msg, err
	}

	aggNonce, err = musig2.AggregateNonces([][MuSig2NonceSize]byte{
		signerNonce, m.VerificationNonce(height),
	})
	if err != nil {
		return nil, aggNonce, msg, fmt.Errorf("chansig: aggregate "+
			"nonces: %w", err)
	}

	if !partial.Verify(
		signerNonce, aggNonce, m.keys, m.remote, msg, m.signOpts...,
	) {

		return nil, aggNonce, msg, ErrInvalidSignature
	}

	return partial, aggNonce, msg, nil
}

// VerifyRemote checks a partial signature with nonce that the peer made on the
// node's own commitment number height over digest, against the peer's funding
// key and the node's verification nonce for that height, as lnd's
// VerifyCommitSig does. It returns nil if the partial signature is valid.
func (m *MuSig2) VerifyRemote(height uint64, digest [32]byte,
	sig []byte) error {

	_, _, _, err := m.verifyRemote(height, digest, sig)

	return err
}

// Complete turns the peer's partial signature on the node's own commitment
// number height into the 64-byte BIP 340 signature under AggregateKey, by
// adding the node's own partial signature made with its verification nonce
// for that height. It checks the peer's partial signature first.
//
// Call it only when broadcasting, and at each height only with the one
// partial signature persisted with the commitment: see the MuSig2 type. The
// result is deterministic, so completing the same partial signature again is
// safe and returns the same bytes.
func (m *MuSig2) Complete(height uint64, digest [32]byte,
	sig []byte) ([]byte, error) {

	remote, aggNonce, msg, err := m.verifyRemote(height, digest, sig)
	if err != nil {
		return nil, err
	}

	own := m.verificationNonces(height)
	local, err := musig2.Sign(
		own.SecNonce, m.local, aggNonce, m.keys, msg, m.signOpts...,
	)
	if err != nil {
		return nil, fmt.Errorf("chansig: musig2 sign: %w", err)
	}

	var combineOpts []musig2.CombineOption
	if m.root != nil {
		combineOpts = append(combineOpts,
			musig2.WithTaprootTweakedCombine(
				msg, m.keys, m.root, true,
			),
		)
	}

	final := musig2.CombineSigs(
		local.R, []*musig2.PartialSignature{local, remote},
		combineOpts...,
	)

	return final.Serialize(), nil
}
