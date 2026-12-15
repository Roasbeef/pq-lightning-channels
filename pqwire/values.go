package pqwire

import (
	"encoding/binary"
	"fmt"
)

// This file holds the value types of the TLVs and their codecs, as
// PqChain.Wire.Prim and PqChain.Wire.Fields define them. Fixed-width values are
// Go arrays, so their widths need no check once they are built.

const (
	// Point521Size is a P-521 point on the wire: a parity byte and the
	// 66-byte x coordinate (point521).
	Point521Size = 67

	// Scalar521Size is a P-521 scalar, such as a PTLC's adaptor secret.
	Scalar521Size = 66

	// PartialSigSize is a MuSig2 partial signature over P-521.
	PartialSigSize = 66

	// PubNonceSize is a MuSig2 public nonce pair over P-521.
	PubNonceSize = 134

	// Sig521Size is a P-521 Schnorr signature.
	Sig521Size = 132

	// PreSigSize is a single-signer pre-signature: a 67-byte nonce point
	// and a 66-byte scalar (document 4, rule PT6).
	PreSigSize = Point521Size + Scalar521Size

	// PartialSigWithNonceSize is a partial signature followed by its
	// signing nonce (partial_signature_with_nonce).
	PartialSigWithNonceSize = PartialSigSize + PubNonceSize

	// ShrincsKeySize is a SHRINCS public key.
	ShrincsKeySize = 48

	// FundingNonceSize is one entry of next_local_nonces and
	// next_hybrid_nonces: a funding transaction id and a public nonce.
	FundingNonceSize = 32 + PubNonceSize

	// P521ChannelKeysSize is the six points of type 40.
	P521ChannelKeysSize = 6 * Point521Size

	// PqChannelKeysSize is the four SHRINCS keys and the depth of type 42.
	PqChannelKeysSize = 4*ShrincsKeySize + 1

	// MinShrincsStateful and MaxShrincsStateful bound the length of a
	// stateful SHRINCS signature, and ShrincsStatelessSize is the length
	// of a stateless one (README, encodings, and the design draft).
	MinShrincsStateful   = 548
	MaxShrincsStateful   = 4619
	ShrincsStatelessSize = 5777

	// maxEntries bounds every list: fewer than 2^16 entries (Lean: BList).
	maxEntries = 1 << 16
)

// ValidShrincsLen reports whether n is a length a SHRINCS signature may have:
// 548 to 4,619 bytes stateful, or 5,777 stateless (Lean:
// ShrincsSig.ValidLen).
func ValidShrincsLen(n int) bool {
	return (n >= MinShrincsStateful && n <= MaxShrincsStateful) ||
		n == ShrincsStatelessSize
}

// ShrincsSig is a SHRINCS signature of a valid length. The zero value is not
// a signature; build one with NewShrincsSig.
type ShrincsSig struct {
	b []byte
}

// NewShrincsSig returns b as a SHRINCS signature, or ErrBadValue if its
// length is not one a SHRINCS signature may have. It keeps b.
func NewShrincsSig(b []byte) (ShrincsSig, error) {
	if !ValidShrincsLen(len(b)) {
		return ShrincsSig{}, fmt.Errorf("%w: SHRINCS signature of %d "+
			"bytes", ErrBadValue, len(b))
	}

	return ShrincsSig{b: b}, nil
}

// Bytes returns the signature's bytes.
func (s ShrincsSig) Bytes() []byte {
	return s.b
}

// PartialSigWithNonce is a MuSig2 partial signature followed by its signing
// nonce.
type PartialSigWithNonce struct {
	// Sig is the partial signature.
	Sig [PartialSigSize]byte

	// Nonce is the signing nonce.
	Nonce [PubNonceSize]byte
}

// encode returns the 200 bytes: the signature, then the nonce.
func (p PartialSigWithNonce) encode() []byte {
	b := make([]byte, 0, PartialSigWithNonceSize)
	b = append(b, p.Sig[:]...)

	return append(b, p.Nonce[:]...)
}

// decodePartialSigWithNonce reads exactly 200 bytes.
func decodePartialSigWithNonce(v []byte) (PartialSigWithNonce, error) {
	var p PartialSigWithNonce
	if len(v) != PartialSigWithNonceSize {
		return p, badLen("partial signature with nonce", len(v))
	}
	copy(p.Sig[:], v[:PartialSigSize])
	copy(p.Nonce[:], v[PartialSigSize:])

	return p, nil
}

// PreSig is a single-signer P-521 pre-signature under an adaptor point.
type PreSig struct {
	// Nonce is the compressed nonce point.
	Nonce [Point521Size]byte

	// Scalar is the scalar.
	Scalar [Scalar521Size]byte
}

// encode returns the 133 bytes: the nonce point, then the scalar.
func (p PreSig) encode() []byte {
	b := make([]byte, 0, PreSigSize)
	b = append(b, p.Nonce[:]...)

	return append(b, p.Scalar[:]...)
}

// decodePreSig reads one pre-signature from the front of v.
func decodePreSig(v []byte) (PreSig, []byte, error) {
	var p PreSig
	if len(v) < PreSigSize {
		return p, nil, badLen("pre-signature", len(v))
	}
	copy(p.Nonce[:], v[:Point521Size])
	copy(p.Scalar[:], v[Point521Size:PreSigSize])

	return p, v[PreSigSize:], nil
}

// FundingNonce is one entry of next_local_nonces and next_hybrid_nonces.
type FundingNonce struct {
	// FundingTxid is the funding transaction id.
	FundingTxid [32]byte

	// Nonce is the public nonce.
	Nonce [PubNonceSize]byte
}

// P521ChannelKeys is the six P-521 points a node sends when the channel opens
// (type 40).
type P521ChannelKeys struct {
	// FundingPubkey is the funding key.
	FundingPubkey [Point521Size]byte

	// RevocationBasepoint is the revocation basepoint.
	RevocationBasepoint [Point521Size]byte

	// PaymentBasepoint is the payment basepoint.
	PaymentBasepoint [Point521Size]byte

	// DelayedPaymentBasepoint is the delayed payment basepoint.
	DelayedPaymentBasepoint [Point521Size]byte

	// HtlcBasepoint is the HTLC basepoint.
	HtlcBasepoint [Point521Size]byte

	// FirstPerCommitmentPoint is the per-commitment point of commitment 0.
	FirstPerCommitmentPoint [Point521Size]byte
}

// encode returns the six points in wire order.
func (k P521ChannelKeys) encode() []byte {
	b := make([]byte, 0, P521ChannelKeysSize)
	b = append(b, k.FundingPubkey[:]...)
	b = append(b, k.RevocationBasepoint[:]...)
	b = append(b, k.PaymentBasepoint[:]...)
	b = append(b, k.DelayedPaymentBasepoint[:]...)
	b = append(b, k.HtlcBasepoint[:]...)

	return append(b, k.FirstPerCommitmentPoint[:]...)
}

// decodeP521ChannelKeys reads exactly 402 bytes.
func decodeP521ChannelKeys(v []byte) (P521ChannelKeys, error) {
	var k P521ChannelKeys
	if len(v) != P521ChannelKeysSize {
		return k, badLen("p521_channel_keys", len(v))
	}
	copy(k.FundingPubkey[:], v[0:67])
	copy(k.RevocationBasepoint[:], v[67:134])
	copy(k.PaymentBasepoint[:], v[134:201])
	copy(k.DelayedPaymentBasepoint[:], v[201:268])
	copy(k.HtlcBasepoint[:], v[268:335])
	copy(k.FirstPerCommitmentPoint[:], v[335:402])

	return k, nil
}

// PqChannelKeys is the four fixed SHRINCS keys and the depth of the funding
// key's tree, sent when the channel opens (type 42).
type PqChannelKeys struct {
	// PqFundingKey is the stateful funding key.
	PqFundingKey [ShrincsKeySize]byte

	// PqRevocationKey is the revocation key.
	PqRevocationKey [ShrincsKeySize]byte

	// PqDelayedKey is the delayed key.
	PqDelayedKey [ShrincsKeySize]byte

	// PqPaymentKey is the payment key.
	PqPaymentKey [ShrincsKeySize]byte

	// PqFundingDepth is the depth of the funding key's tree.
	PqFundingDepth uint8
}

// encode returns the four keys and the depth in wire order.
func (k PqChannelKeys) encode() []byte {
	b := make([]byte, 0, PqChannelKeysSize)
	b = append(b, k.PqFundingKey[:]...)
	b = append(b, k.PqRevocationKey[:]...)
	b = append(b, k.PqDelayedKey[:]...)
	b = append(b, k.PqPaymentKey[:]...)

	return append(b, k.PqFundingDepth)
}

// decodePqChannelKeys reads exactly 193 bytes.
func decodePqChannelKeys(v []byte) (PqChannelKeys, error) {
	var k PqChannelKeys
	if len(v) != PqChannelKeysSize {
		return k, badLen("pq_channel_keys", len(v))
	}
	copy(k.PqFundingKey[:], v[0:48])
	copy(k.PqRevocationKey[:], v[48:96])
	copy(k.PqDelayedKey[:], v[96:144])
	copy(k.PqPaymentKey[:], v[144:192])
	k.PqFundingDepth = v[192]

	return k, nil
}

// HybridCloserSig is the hybrid set a closer sends for one closing
// transaction (rule CL2): its MuSig2 partial signature and closer nonce for
// the leaf funding_hybrid, then its SHRINCS signature, which runs to the end
// of the value.
type HybridCloserSig struct {
	// PartialSig is the partial signature and the closer nonce.
	PartialSig PartialSigWithNonce

	// Shrincs is the SHRINCS signature.
	Shrincs ShrincsSig
}

// encode returns the partial signature and nonce, then the SHRINCS
// signature's bytes.
func (h HybridCloserSig) encode() []byte {
	return append(h.PartialSig.encode(), h.Shrincs.b...)
}

// HybridCloseeSig is the hybrid set a closee sends for one closing
// transaction (rule CL2): its MuSig2 partial signature for the leaf
// funding_hybrid, then its SHRINCS signature.
type HybridCloseeSig struct {
	// PartialSig is the partial signature.
	PartialSig [PartialSigSize]byte

	// Shrincs is the SHRINCS signature.
	Shrincs ShrincsSig
}

// encode returns the partial signature, then the SHRINCS signature's bytes.
func (h HybridCloseeSig) encode() []byte {
	return append(append([]byte{}, h.PartialSig[:]...), h.Shrincs.b...)
}

// EntryKind is the kind of an entry of p521_htlc_signatures and
// hybrid_p521_htlc_signatures (rule PT17).
type EntryKind uint8

const (
	// EntryPlain is a 132-byte signature.
	EntryPlain EntryKind = 0

	// EntryPre is a 133-byte pre-signature, for a PTLC the sender
	// offered.
	EntryPre EntryKind = 1
)

// Shape is the kind of each entry of the receiver's commitment, in output
// order. The receiver computes it before it reads commitment_signed (rule
// SG3, step 2), since nothing in the bytes says which entry is which.
type Shape []EntryKind

// HtlcSig is one entry of a P-521 HTLC signature list: a plain signature or a
// pre-signature, by Kind.
type HtlcSig struct {
	// Kind says which of the two fields is the entry.
	Kind EntryKind

	// Sig is the signature of a plain entry.
	Sig [Sig521Size]byte

	// Pre is the pre-signature of a pre entry.
	Pre PreSig
}

// encodeSigs returns the entries one after another, each by its kind.
func encodeSigs(sigs []HtlcSig) []byte {
	var b []byte
	for _, s := range sigs {
		if s.Kind == EntryPre {
			b = append(b, s.Pre.encode()...)
		} else {
			b = append(b, s.Sig[:]...)
		}
	}

	return b
}

// decodeSigs splits v into entries of the shape's kinds, and requires it to
// end exactly after the last (Lean: Sigs shape as a whole codec).
func decodeSigs(v []byte, shape Shape) ([]HtlcSig, error) {
	if len(shape) >= maxEntries {
		return nil, fmt.Errorf("%w: shape of %d entries", ErrTooMany,
			len(shape))
	}

	sigs := make([]HtlcSig, 0, len(shape))
	for _, k := range shape {
		var s HtlcSig
		s.Kind = k
		if k == EntryPre {
			p, rest, err := decodePreSig(v)
			if err != nil {
				return nil, err
			}
			s.Pre, v = p, rest
		} else {
			if len(v) < Sig521Size {
				return nil, badLen("HTLC signature", len(v))
			}
			copy(s.Sig[:], v[:Sig521Size])
			v = v[Sig521Size:]
		}
		sigs = append(sigs, s)
	}
	if len(v) != 0 {
		return nil, fmt.Errorf("%w: %d bytes after the HTLC "+
			"signatures", ErrBadValue, len(v))
	}

	return sigs, nil
}

// checkShape returns an error unless sigs has one entry of the right kind for
// each entry of shape. A message built with entries that do not match the
// receiver's shape could not be read back.
func checkShape(sigs []HtlcSig, shape Shape) error {
	if len(sigs) != len(shape) {
		return fmt.Errorf("%w: %d signatures for a shape of %d",
			ErrBadValue, len(sigs), len(shape))
	}
	for i := range sigs {
		if sigs[i].Kind != shape[i] {
			return fmt.Errorf("%w: signature %d is of the wrong "+
				"kind", ErrBadValue, i)
		}
	}

	return nil
}

// encodeFundingNonces returns the entries one after another.
func encodeFundingNonces(ns []FundingNonce) ([]byte, error) {
	if len(ns) >= maxEntries {
		return nil, ErrTooMany
	}
	b := make([]byte, 0, len(ns)*FundingNonceSize)
	for _, n := range ns {
		b = append(b, n.FundingTxid[:]...)
		b = append(b, n.Nonce[:]...)
	}

	return b, nil
}

// decodeFundingNonces reads 166-byte entries to the end of v.
func decodeFundingNonces(v []byte) ([]FundingNonce, error) {
	var ns []FundingNonce
	for len(v) > 0 {
		if len(v) < FundingNonceSize {
			return nil, badLen("funding nonce", len(v))
		}
		var n FundingNonce
		copy(n.FundingTxid[:], v[:32])
		copy(n.Nonce[:], v[32:FundingNonceSize])
		ns = append(ns, n)
		v = v[FundingNonceSize:]
	}
	if len(ns) >= maxEntries {
		return nil, ErrTooMany
	}

	return ns, nil
}

// encodePreSigs returns the pre-signatures one after another.
func encodePreSigs(ps []PreSig) ([]byte, error) {
	if len(ps) >= maxEntries {
		return nil, ErrTooMany
	}
	b := make([]byte, 0, len(ps)*PreSigSize)
	for _, p := range ps {
		b = append(b, p.encode()...)
	}

	return b, nil
}

// decodePreSigs reads 133-byte pre-signatures to the end of v.
func decodePreSigs(v []byte) ([]PreSig, error) {
	var ps []PreSig
	for len(v) > 0 {
		p, rest, err := decodePreSig(v)
		if err != nil {
			return nil, err
		}
		ps = append(ps, p)
		v = rest
	}
	if len(ps) >= maxEntries {
		return nil, ErrTooMany
	}

	return ps, nil
}

// encodeShrincsSigs returns each signature with a big-endian u16 length in
// front (type 56).
func encodeShrincsSigs(ss []ShrincsSig) ([]byte, error) {
	if len(ss) >= maxEntries {
		return nil, ErrTooMany
	}
	var b []byte
	for _, s := range ss {
		b = binary.BigEndian.AppendUint16(b, uint16(len(s.b)))
		b = append(b, s.b...)
	}

	return b, nil
}

// decodeShrincsSigs reads length-prefixed SHRINCS signatures to the end of v,
// each of a valid length (Lean: ShrincsSig.decodePrefixed).
func decodeShrincsSigs(v []byte) ([]ShrincsSig, error) {
	var ss []ShrincsSig
	for len(v) > 0 {
		if len(v) < 2 {
			return nil, badLen("SHRINCS signature length", len(v))
		}
		n := int(binary.BigEndian.Uint16(v))
		v = v[2:]
		if !ValidShrincsLen(n) {
			return nil, fmt.Errorf("%w: SHRINCS signature of %d "+
				"bytes", ErrBadValue, n)
		}
		if len(v) < n {
			return nil, badLen("SHRINCS signature", len(v))
		}
		ss = append(ss, ShrincsSig{b: v[:n]})
		v = v[n:]
	}
	if len(ss) >= maxEntries {
		return nil, ErrTooMany
	}

	return ss, nil
}

// fixed returns v as an n-byte value, or ErrBadValue if it is another length.
func fixed(v []byte, n int, what string) ([]byte, error) {
	if len(v) != n {
		return nil, badLen(what, len(v))
	}

	return v, nil
}

// badLen is the error for a value of the wrong length.
func badLen(what string, n int) error {
	return fmt.Errorf("%w: %s of %d bytes", ErrBadValue, what, n)
}
