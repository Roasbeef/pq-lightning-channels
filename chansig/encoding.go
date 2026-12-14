package chansig

import (
	"fmt"

	"github.com/btcsuite/btcd/shrincs"
)

// This file holds the flat encoding of a Signature that the state machine's
// signature seam carries as one byte string. It is not a wire format: the
// wire carries the three parts of a Signature as the TLV records
// partial_signature_with_nonce (type 2), hybrid_partial_signature_with_nonce
// (type 58) and pq_commitment_signature (type 50), which another package
// encodes.

// Bytes returns the flat encoding of s: ECC (200 bytes), then Hybrid (200
// bytes), then PQ, which runs to the end.
func (s Signature) Bytes() []byte {
	out := make([]byte, 0, 2*PartialSigWithNonceSize+len(s.PQ))
	out = append(out, s.ECC[:]...)
	out = append(out, s.Hybrid[:]...)

	return append(out, s.PQ...)
}

// validPQLen reports whether a SHRINCS signature can have n bytes: a stateful
// signature of a balanced tree of any depth from 1 to 255, or a stateless
// one. These are the lengths the Lean codec accepts (ShrincsSig.ValidLen in
// docs/formal/chain).
func validPQLen(n int) bool {
	return n == shrincs.StatelessSignatureSize ||
		(n >= shrincs.StatefulSignatureSizeMin &&
			n <= shrincs.StatefulSignatureSizeMax)
}

// ParseSignature parses the flat encoding Bytes makes. It returns
// ErrMalformed for an input too short to hold the two partial signatures, a
// partial signature scalar out of range, a nonce that is not two valid
// compressed points, or a SHRINCS part of a length no SHRINCS signature has.
// It does not verify anything.
func ParseSignature(b []byte) (Signature, error) {
	var s Signature
	if len(b) < 2*PartialSigWithNonceSize {
		return s, fmt.Errorf("%w: %d bytes", ErrMalformed, len(b))
	}

	s.ECC = PartialSigWithNonce(b[:PartialSigWithNonceSize])
	s.Hybrid = PartialSigWithNonce(
		b[PartialSigWithNonceSize : 2*PartialSigWithNonceSize],
	)
	for _, p := range []PartialSigWithNonce{s.ECC, s.Hybrid} {
		if _, _, err := parsePart(p); err != nil {
			return Signature{}, err
		}
	}

	pq := b[2*PartialSigWithNonceSize:]
	if !validPQLen(len(pq)) {
		return Signature{}, fmt.Errorf("%w: SHRINCS signature of %d "+
			"bytes", ErrMalformed, len(pq))
	}
	s.PQ = append([]byte(nil), pq...)

	return s, nil
}
