package pqwire

import (
	"encoding/binary"
	"fmt"
)

// This file holds the TLV set of commitment_signed, which needs the
// receiver's commitment to be read, and the whole message of
// PqChain.Wire.CommitmentSigned.

// CommitmentSignedTlvs is the TLV set of commitment_signed (section 6 of
// document 2, and section 4 of document 4).
type CommitmentSignedTlvs struct {
	// PartialSig is type 2, for funding_ecc.
	PartialSig PartialSigWithNonce

	// PqCommitmentSig is type 50, for funding_hybrid.
	PqCommitmentSig ShrincsSig

	// PqHtlcKey is type 52.
	PqHtlcKey [ShrincsKeySize]byte

	// P521HtlcSigs is type 54, for the ECC two-key leaves, one entry for
	// each entry of the receiver's shape. It is present even when empty
	// (rule MC9).
	P521HtlcSigs []HtlcSig

	// PqHtlcSigs is type 56, present even when empty.
	PqHtlcSigs []ShrincsSig

	// HybridPartialSig is type 58, for funding_hybrid.
	HybridPartialSig PartialSigWithNonce

	// HybridP521HtlcSigs is type 64, for the hybrid two-key leaves, one
	// entry for each entry of the shape, present even when empty.
	HybridP521HtlcSigs []HtlcSig

	// ClaimSigs is type 70, the PTLC claim pre-signatures for the ECC
	// claim leaves. The record is left out when the list is empty, and a
	// record that is present must not be empty.
	ClaimSigs []PreSig

	// HybridClaimSigs is type 72, the same for the hybrid claim leaves.
	HybridClaimSigs []PreSig
}

// commitmentSignedKnown is the types the set knows.
var commitmentSignedKnown = []uint64{2, 50, 52, 54, 56, 58, 64, 70, 72}

// records returns the set's records in type order. The signature lists must
// match the shape.
func (m *CommitmentSignedTlvs) records(shape Shape) ([]Record, error) {
	if err := checkShape(m.P521HtlcSigs, shape); err != nil {
		return nil, err
	}
	if err := checkShape(m.HybridP521HtlcSigs, shape); err != nil {
		return nil, err
	}
	pq, err := encodeShrincsSigs(m.PqHtlcSigs)
	if err != nil {
		return nil, err
	}
	claims, err := encodePreSigs(m.ClaimSigs)
	if err != nil {
		return nil, err
	}
	hybridClaims, err := encodePreSigs(m.HybridClaimSigs)
	if err != nil {
		return nil, err
	}

	rs := []Record{
		rec(TypePartialSignatureWithNonce, m.PartialSig.encode()),
		rec(TypePqCommitmentSignature, m.PqCommitmentSig.b),
		rec(TypePqHtlcKey, m.PqHtlcKey[:]),
		rec(TypeP521HtlcSignatures, encodeSigs(m.P521HtlcSigs)),
		rec(TypePqHtlcSignatures, pq),
		rec(TypeHybridPartialSignatureWithNonce,
			m.HybridPartialSig.encode()),
		rec(TypeHybridP521HtlcSignatures,
			encodeSigs(m.HybridP521HtlcSigs)),
	}
	if len(m.ClaimSigs) > 0 {
		rs = append(rs, rec(TypeP521PtlcClaimSignatures, claims))
	}
	if len(m.HybridClaimSigs) > 0 {
		rs = append(rs, rec(TypeHybridP521PtlcClaimSignatures,
			hybridClaims))
	}

	return rs, nil
}

// Encode returns the set's TLV stream for a receiver's commitment of the
// given shape. Both P-521 HTLC signature lists must have one entry of the
// shape's kind for each entry of the shape.
func (m *CommitmentSignedTlvs) Encode(shape Shape) ([]byte, error) {
	rs, err := m.records(shape)
	if err != nil {
		return nil, err
	}

	return EncodeStream(rs), nil
}

// fromRecords reads the set from records by type, for a commitment of the
// given shape.
func (m *CommitmentSignedTlvs) fromRecords(rs []Record,
	shape Shape) ([]Record, error) {

	v, err := required(rs, TypePartialSignatureWithNonce)
	if err != nil {
		return nil, err
	}
	if m.PartialSig, err = decodePartialSigWithNonce(v); err != nil {
		return nil, err
	}

	if v, err = required(rs, TypePqCommitmentSignature); err != nil {
		return nil, err
	}
	if m.PqCommitmentSig, err = NewShrincsSig(v); err != nil {
		return nil, err
	}

	v, err = requiredFixed(rs, TypePqHtlcKey, ShrincsKeySize)
	if err != nil {
		return nil, err
	}
	copy(m.PqHtlcKey[:], v)

	if v, err = required(rs, TypeP521HtlcSignatures); err != nil {
		return nil, err
	}
	if m.P521HtlcSigs, err = decodeSigs(v, shape); err != nil {
		return nil, err
	}

	if v, err = required(rs, TypePqHtlcSignatures); err != nil {
		return nil, err
	}
	if m.PqHtlcSigs, err = decodeShrincsSigs(v); err != nil {
		return nil, err
	}

	v, err = required(rs, TypeHybridPartialSignatureWithNonce)
	if err != nil {
		return nil, err
	}
	m.HybridPartialSig, err = decodePartialSigWithNonce(v)
	if err != nil {
		return nil, err
	}

	if v, err = required(rs, TypeHybridP521HtlcSignatures); err != nil {
		return nil, err
	}
	if m.HybridP521HtlcSigs, err = decodeSigs(v, shape); err != nil {
		return nil, err
	}

	// The claim lists are optional: an absent record is the empty list
	// (Lean: Field.lookupList).
	if r, ok := lookup(rs, TypeP521PtlcClaimSignatures); ok {
		if m.ClaimSigs, err = decodePreSigs(r.Value); err != nil {
			return nil, err
		}
	}
	if r, ok := lookup(rs, TypeHybridP521PtlcClaimSignatures); ok {
		m.HybridClaimSigs, err = decodePreSigs(r.Value)
		if err != nil {
			return nil, err
		}
	}

	return m.records(shape)
}

// DecodeCommitmentSignedTlvs is the strict decoder of the set, for a
// receiver's commitment of the given shape.
func DecodeCommitmentSignedTlvs(b []byte,
	shape Shape) (*CommitmentSignedTlvs, error) {

	return decodeCommitmentSignedTlvs(b, shape, false)
}

// DecodeCommitmentSignedTlvsLenient is the lenient decoder of the set.
func DecodeCommitmentSignedTlvsLenient(b []byte,
	shape Shape) (*CommitmentSignedTlvs, error) {

	return decodeCommitmentSignedTlvs(b, shape, true)
}

// decodeCommitmentSignedTlvs decodes the set strictly or leniently.
func decodeCommitmentSignedTlvs(b []byte, shape Shape,
	lenient bool) (*CommitmentSignedTlvs, error) {

	m := new(CommitmentSignedTlvs)
	read := func(rs []Record) ([]Record, error) {
		return m.fromRecords(rs, shape)
	}
	if err := decodeWith(b, commitmentSignedKnown, lenient,
		read); err != nil {

		return nil, err
	}

	return m, nil
}

// MsgCommitmentSigned is the message type of commitment_signed, 132 in BOLT 2.
const MsgCommitmentSigned = 132

// commitmentSignedHeaderSize is the type, channel_id, signature and
// num_htlcs in front of the TLV stream.
const commitmentSignedHeaderSize = 2 + 32 + 64 + 2

// CommitmentSigned is a whole commitment_signed: the message type, BOLT 2's
// channel_id, signature and num_htlcs, and the TLV stream. The type and
// num_htlcs are fixed and are not fields.
type CommitmentSigned struct {
	// ChannelID is BOLT 2's channel_id.
	ChannelID [32]byte

	// Signature is BOLT 2's signature, which the sender sets to zero and
	// the receiver ignores (rule MC1). The decoder keeps whatever 64 bytes
	// it is given.
	Signature [64]byte

	// TLVs is the TLV stream.
	TLVs CommitmentSignedTlvs
}

// Encode returns the whole message: type 132, the fixed fields with
// num_htlcs 0 (rule MC1), then the stream.
func (m *CommitmentSigned) Encode(shape Shape) ([]byte, error) {
	tlvs, err := m.TLVs.Encode(shape)
	if err != nil {
		return nil, err
	}

	b := make([]byte, 0, commitmentSignedHeaderSize+len(tlvs))
	b = binary.BigEndian.AppendUint16(b, MsgCommitmentSigned)
	b = append(b, m.ChannelID[:]...)
	b = append(b, m.Signature[:]...)
	b = binary.BigEndian.AppendUint16(b, 0)

	return append(b, tlvs...), nil
}

// DecodeCommitmentSigned reads a whole message strictly: the type must be
// 132, num_htlcs must be 0, and the stream must decode strictly for the
// given shape.
func DecodeCommitmentSigned(b []byte, shape Shape) (*CommitmentSigned,
	error) {

	if len(b) < commitmentSignedHeaderSize {
		return nil, fmt.Errorf("%w: commitment_signed of %d bytes",
			ErrShort, len(b))
	}
	if t := binary.BigEndian.Uint16(b); t != MsgCommitmentSigned {
		return nil, fmt.Errorf("%w: message type %d", ErrBadValue, t)
	}
	if n := binary.BigEndian.Uint16(b[98:100]); n != 0 {
		return nil, fmt.Errorf("%w: num_htlcs %d", ErrBadValue, n)
	}

	tlvs, err := DecodeCommitmentSignedTlvs(
		b[commitmentSignedHeaderSize:], shape,
	)
	if err != nil {
		return nil, err
	}

	m := &CommitmentSigned{TLVs: *tlvs}
	copy(m.ChannelID[:], b[2:34])
	copy(m.Signature[:], b[34:98])

	return m, nil
}
