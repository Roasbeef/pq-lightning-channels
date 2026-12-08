package chansig

import (
	"encoding/binary"
	"fmt"
)

// This file composes the two halves into ModeHybrid. It signs and verifies
// nothing itself; the halves do, each under the hybrid mode byte.

// The hybrid encoding is two length-prefixed halves, ECC first:
//
//	ecc_len (2 bytes, big-endian) || ecc || pqc_len (2 bytes, big-endian) || pqc
//
// and the signature must end exactly after the PQC half. The lengths make the
// encoding parse the same way whatever size the ECC half has, so a P-521 half
// of another size changes no parsing code. A truncated signature runs short
// of a length it declares, and a padded one has bytes after the PQC half, and
// both are rejected before either half is verified. Two bytes cover a
// stateless SHRINCS signature of 5777 bytes.

// lenSize is the size of each length prefix.
const lenSize = 2

// encodeHybrid returns the hybrid encoding of the two halves.
func encodeHybrid(ecc, pqc []byte) []byte {
	out := make([]byte, 0, 2*lenSize+len(ecc)+len(pqc))
	out = binary.BigEndian.AppendUint16(out, uint16(len(ecc)))
	out = append(out, ecc...)
	out = binary.BigEndian.AppendUint16(out, uint16(len(pqc)))
	out = append(out, pqc...)

	return out
}

// decodeHybrid splits a hybrid signature into its two halves, or returns
// ErrMalformed if it is not exactly two length-prefixed halves.
func decodeHybrid(sig []byte) (ecc, pqc []byte, err error) {
	ecc, rest, ok := cutPrefixed(sig)
	if !ok {
		return nil, nil, fmt.Errorf("%w: ecc half", ErrMalformed)
	}
	pqc, rest, ok = cutPrefixed(rest)
	if !ok {
		return nil, nil, fmt.Errorf("%w: pqc half", ErrMalformed)
	}
	if len(rest) != 0 {
		return nil, nil, fmt.Errorf("%w: %d trailing bytes",
			ErrMalformed, len(rest))
	}

	return ecc, pqc, nil
}

// cutPrefixed reads one length-prefixed field from b and returns it and the
// bytes after it.
func cutPrefixed(b []byte) (field, rest []byte, ok bool) {
	if len(b) < lenSize {
		return nil, nil, false
	}
	n := int(binary.BigEndian.Uint16(b))
	b = b[lenSize:]
	if len(b) < n {
		return nil, nil, false
	}

	return b[:n], b[n:], true
}

// hybridSigner makes both halves under ModeHybrid.
type hybridSigner struct {
	ecc *eccSigner
	pqc *pqcSigner
}

// Mode returns ModeHybrid.
func (s *hybridSigner) Mode() Mode {
	return ModeHybrid
}

// PublicKey returns the ECC half's key followed by the PQC half's key. Both
// have fixed sizes, so the concatenation needs no prefix.
func (s *hybridSigner) PublicKey() []byte {
	return append(s.ecc.PublicKey(), s.pqc.PublicKey()...)
}

// Sign makes both halves and encodes them.
func (s *hybridSigner) Sign(height uint64, digest [32]byte) ([]byte, error) {
	ecc, err := s.ecc.Sign(height, digest)
	if err != nil {
		return nil, err
	}
	pqc, err := s.pqc.Sign(height, digest)
	if err != nil {
		return nil, err
	}

	return encodeHybrid(ecc, pqc), nil
}

// hybridVerifier requires both halves to verify under ModeHybrid.
type hybridVerifier struct {
	ecc *eccVerifier
	pqc *pqcVerifier
}

// Mode returns ModeHybrid.
func (v *hybridVerifier) Mode() Mode {
	return ModeHybrid
}

// Verify decodes the two halves and returns nil only if both verify. A
// signature with one half missing does not decode, and a half made in another
// mode does not verify, since each half signs the mode byte.
func (v *hybridVerifier) Verify(height uint64, digest [32]byte,
	sig []byte) error {

	ecc, pqc, err := decodeHybrid(sig)
	if err != nil {
		return err
	}
	if err := v.ecc.Verify(height, digest, ecc); err != nil {
		return fmt.Errorf("ecc half: %w", err)
	}
	if err := v.pqc.Verify(height, digest, pqc); err != nil {
		return fmt.Errorf("pqc half: %w", err)
	}

	return nil
}
