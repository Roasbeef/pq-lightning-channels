package pqwire

import "fmt"

// This file holds the nine TLV sets of PqChain.Wire.Messages. Each set is a
// struct with one field per TLV, in type order, an encoder that lists its
// records, a function that reads it from a list of records by type, and a
// strict and a lenient decoder built from those. A field the spec requires
// is a field of the struct, so a stream without it does not decode (rules
// MO7, MF5, MR2, MC9, MV4 and ME2, as far as they are about the bytes). The
// sets are written for ECC leaves enabled, as the spec's requirements are.

// The TLV types of section 4 of document 2 and section 4 of document 4. A
// number means the same in every message that carries it, except in the
// three closing messages, which number their own streams (section 4.1).
const (
	TypePartialSignatureWithNonce       = 2
	TypeNextLocalNonce                  = 4
	TypeNextLocalNonces                 = 22
	TypeP521ChannelKeys                 = 40
	TypePqChannelKeys                   = 42
	TypePerCommitmentHash               = 44
	TypeNextPqHtlcKey                   = 46
	TypeNextPerCommitmentPoint521       = 48
	TypePqCommitmentSignature           = 50
	TypePqHtlcKey                       = 52
	TypeP521HtlcSignatures              = 54
	TypePqHtlcSignatures                = 56
	TypeHybridPartialSignatureWithNonce = 58
	TypeNextHybridNonce                 = 60
	TypeNextHybridNonces                = 62
	TypeHybridP521HtlcSignatures        = 64
	TypeP521PtlcClaimSignatures         = 70
	TypeHybridP521PtlcClaimSignatures   = 72
	TypeTurnUnfinished                  = 74
)

// The types of the closing messages' own streams (section 4.1 of document
// 2).
const (
	TypeShutdownNonce         = 8
	TypeShutdownHybridNonce   = 48
	TypeCloserNoClosee        = 5
	TypeNoCloserClosee        = 6
	TypeCloserAndClosee       = 7
	TypeNextCloseeNonce       = 22
	TypeHybridCloserNoClosee  = 45
	TypeHybridNoCloserClosee  = 46
	TypeHybridCloserAndClosee = 47
	TypeNextCloseeHybridNonce = 62
)

// required returns the value of the record of type t, or ErrMissing.
func required(rs []Record, t uint64) ([]byte, error) {
	r, ok := lookup(rs, t)
	if !ok {
		return nil, fmt.Errorf("%w: type %d", ErrMissing, t)
	}

	return r.Value, nil
}

// requiredFixed returns the value of the record of type t, which must be n
// bytes.
func requiredFixed(rs []Record, t uint64, n int) ([]byte, error) {
	v, err := required(rs, t)
	if err != nil {
		return nil, err
	}

	return fixed(v, n, fmt.Sprintf("type %d", t))
}

// rec is the record of type t with value v.
func rec(t uint64, v []byte) Record {
	return Record{Type: t, Value: v}
}

// decodeWith runs a set's decoder: read the stream, strictly or leniently,
// read the set from its records, and require the set to encode back to those
// records.
func decodeWith(b []byte, known []uint64, lenient bool,
	read func([]Record) ([]Record, error)) error {

	rs, err := readSet(b, known, lenient)
	if err != nil {
		return err
	}
	encoded, err := read(rs)
	if err != nil {
		return err
	}

	return checkCanonical(rs, encoded)
}

// OpenChannelTlvs is the TLV set of open_channel and accept_channel (section
// 5.1).
type OpenChannelTlvs struct {
	// NextLocalNonce is type 4.
	NextLocalNonce [PubNonceSize]byte

	// P521ChannelKeys is type 40.
	P521ChannelKeys P521ChannelKeys

	// PqChannelKeys is type 42.
	PqChannelKeys PqChannelKeys

	// PerCommitmentHash is type 44.
	PerCommitmentHash [32]byte

	// NextHybridNonce is type 60.
	NextHybridNonce [PubNonceSize]byte
}

// openChannelKnown is the types the set knows.
var openChannelKnown = []uint64{4, 40, 42, 44, 60}

// records returns the set's records in type order.
func (m *OpenChannelTlvs) records() []Record {
	return []Record{
		rec(TypeNextLocalNonce, m.NextLocalNonce[:]),
		rec(TypeP521ChannelKeys, m.P521ChannelKeys.encode()),
		rec(TypePqChannelKeys, m.PqChannelKeys.encode()),
		rec(TypePerCommitmentHash, m.PerCommitmentHash[:]),
		rec(TypeNextHybridNonce, m.NextHybridNonce[:]),
	}
}

// Encode returns the set's TLV stream.
func (m *OpenChannelTlvs) Encode() []byte {
	return EncodeStream(m.records())
}

// fromRecords reads the set from records by type.
func (m *OpenChannelTlvs) fromRecords(rs []Record) ([]Record, error) {
	v, err := requiredFixed(rs, TypeNextLocalNonce, PubNonceSize)
	if err != nil {
		return nil, err
	}
	copy(m.NextLocalNonce[:], v)

	if v, err = required(rs, TypeP521ChannelKeys); err != nil {
		return nil, err
	}
	if m.P521ChannelKeys, err = decodeP521ChannelKeys(v); err != nil {
		return nil, err
	}

	if v, err = required(rs, TypePqChannelKeys); err != nil {
		return nil, err
	}
	if m.PqChannelKeys, err = decodePqChannelKeys(v); err != nil {
		return nil, err
	}

	v, err = requiredFixed(rs, TypePerCommitmentHash, 32)
	if err != nil {
		return nil, err
	}
	copy(m.PerCommitmentHash[:], v)

	v, err = requiredFixed(rs, TypeNextHybridNonce, PubNonceSize)
	if err != nil {
		return nil, err
	}
	copy(m.NextHybridNonce[:], v)

	return m.records(), nil
}

// DecodeOpenChannelTlvs is the strict decoder of the set.
func DecodeOpenChannelTlvs(b []byte) (*OpenChannelTlvs, error) {
	return decodeOpenChannelTlvs(b, false)
}

// DecodeOpenChannelTlvsLenient is the lenient decoder of the set.
func DecodeOpenChannelTlvsLenient(b []byte) (*OpenChannelTlvs, error) {
	return decodeOpenChannelTlvs(b, true)
}

// decodeOpenChannelTlvs decodes the set strictly or leniently.
func decodeOpenChannelTlvs(b []byte, lenient bool) (*OpenChannelTlvs,
	error) {

	m := new(OpenChannelTlvs)
	if err := decodeWith(b, openChannelKnown, lenient,
		m.fromRecords); err != nil {

		return nil, err
	}

	return m, nil
}

// FundingCreatedTlvs is the TLV set of funding_created and funding_signed
// (section 5.2).
type FundingCreatedTlvs struct {
	// PartialSig is type 2.
	PartialSig PartialSigWithNonce

	// PqCommitmentSig is type 50.
	PqCommitmentSig ShrincsSig

	// HybridPartialSig is type 58.
	HybridPartialSig PartialSigWithNonce
}

// fundingCreatedKnown is the types the set knows.
var fundingCreatedKnown = []uint64{2, 50, 58}

// records returns the set's records in type order.
func (m *FundingCreatedTlvs) records() []Record {
	return []Record{
		rec(TypePartialSignatureWithNonce, m.PartialSig.encode()),
		rec(TypePqCommitmentSignature, m.PqCommitmentSig.b),
		rec(TypeHybridPartialSignatureWithNonce,
			m.HybridPartialSig.encode()),
	}
}

// Encode returns the set's TLV stream.
func (m *FundingCreatedTlvs) Encode() []byte {
	return EncodeStream(m.records())
}

// fromRecords reads the set from records by type.
func (m *FundingCreatedTlvs) fromRecords(rs []Record) ([]Record, error) {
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

	v, err = required(rs, TypeHybridPartialSignatureWithNonce)
	if err != nil {
		return nil, err
	}
	m.HybridPartialSig, err = decodePartialSigWithNonce(v)
	if err != nil {
		return nil, err
	}

	return m.records(), nil
}

// DecodeFundingCreatedTlvs is the strict decoder of the set.
func DecodeFundingCreatedTlvs(b []byte) (*FundingCreatedTlvs, error) {
	return decodeFundingCreatedTlvs(b, false)
}

// DecodeFundingCreatedTlvsLenient is the lenient decoder of the set.
func DecodeFundingCreatedTlvsLenient(b []byte) (*FundingCreatedTlvs, error) {
	return decodeFundingCreatedTlvs(b, true)
}

// decodeFundingCreatedTlvs decodes the set strictly or leniently.
func decodeFundingCreatedTlvs(b []byte, lenient bool) (*FundingCreatedTlvs,
	error) {

	m := new(FundingCreatedTlvs)
	if err := decodeWith(b, fundingCreatedKnown, lenient,
		m.fromRecords); err != nil {

		return nil, err
	}

	return m, nil
}

// ChannelReadyTlvs is the TLV set of channel_ready (section 5.3), all for the
// sender's commitment 1.
type ChannelReadyTlvs struct {
	// NextLocalNonce is type 4.
	NextLocalNonce [PubNonceSize]byte

	// PerCommitmentHash is type 44.
	PerCommitmentHash [32]byte

	// NextPqHtlcKey is type 46.
	NextPqHtlcKey [ShrincsKeySize]byte

	// NextPerCommitmentPoint is type 48.
	NextPerCommitmentPoint [Point521Size]byte

	// NextHybridNonce is type 60.
	NextHybridNonce [PubNonceSize]byte
}

// channelReadyKnown is the types the set knows.
var channelReadyKnown = []uint64{4, 44, 46, 48, 60}

// records returns the set's records in type order.
func (m *ChannelReadyTlvs) records() []Record {
	return []Record{
		rec(TypeNextLocalNonce, m.NextLocalNonce[:]),
		rec(TypePerCommitmentHash, m.PerCommitmentHash[:]),
		rec(TypeNextPqHtlcKey, m.NextPqHtlcKey[:]),
		rec(TypeNextPerCommitmentPoint521, m.NextPerCommitmentPoint[:]),
		rec(TypeNextHybridNonce, m.NextHybridNonce[:]),
	}
}

// Encode returns the set's TLV stream.
func (m *ChannelReadyTlvs) Encode() []byte {
	return EncodeStream(m.records())
}

// fromRecords reads the set from records by type.
func (m *ChannelReadyTlvs) fromRecords(rs []Record) ([]Record, error) {
	v, err := requiredFixed(rs, TypeNextLocalNonce, PubNonceSize)
	if err != nil {
		return nil, err
	}
	copy(m.NextLocalNonce[:], v)

	v, err = requiredFixed(rs, TypePerCommitmentHash, 32)
	if err != nil {
		return nil, err
	}
	copy(m.PerCommitmentHash[:], v)

	v, err = requiredFixed(rs, TypeNextPqHtlcKey, ShrincsKeySize)
	if err != nil {
		return nil, err
	}
	copy(m.NextPqHtlcKey[:], v)

	v, err = requiredFixed(rs, TypeNextPerCommitmentPoint521, Point521Size)
	if err != nil {
		return nil, err
	}
	copy(m.NextPerCommitmentPoint[:], v)

	v, err = requiredFixed(rs, TypeNextHybridNonce, PubNonceSize)
	if err != nil {
		return nil, err
	}
	copy(m.NextHybridNonce[:], v)

	return m.records(), nil
}

// DecodeChannelReadyTlvs is the strict decoder of the set.
func DecodeChannelReadyTlvs(b []byte) (*ChannelReadyTlvs, error) {
	return decodeChannelReadyTlvs(b, false)
}

// DecodeChannelReadyTlvsLenient is the lenient decoder of the set.
func DecodeChannelReadyTlvsLenient(b []byte) (*ChannelReadyTlvs, error) {
	return decodeChannelReadyTlvs(b, true)
}

// decodeChannelReadyTlvs decodes the set strictly or leniently.
func decodeChannelReadyTlvs(b []byte, lenient bool) (*ChannelReadyTlvs,
	error) {

	m := new(ChannelReadyTlvs)
	if err := decodeWith(b, channelReadyKnown, lenient,
		m.fromRecords); err != nil {

		return nil, err
	}

	return m, nil
}

// RevokeAndAckTlvs is the TLV set of revoke_and_ack (section 7), for the
// sender's next commitment. BOLT 2's fixed per_commitment_secret is not a TLV
// and is not here.
type RevokeAndAckTlvs struct {
	// NextLocalNonces is type 22.
	NextLocalNonces []FundingNonce

	// PerCommitmentHash is type 44.
	PerCommitmentHash [32]byte

	// NextPqHtlcKey is type 46.
	NextPqHtlcKey [ShrincsKeySize]byte

	// NextPerCommitmentPoint is type 48.
	NextPerCommitmentPoint [Point521Size]byte

	// NextHybridNonces is type 62.
	NextHybridNonces []FundingNonce
}

// revokeAndAckKnown is the types the set knows.
var revokeAndAckKnown = []uint64{22, 44, 46, 48, 62}

// records returns the set's records in type order.
func (m *RevokeAndAckTlvs) records() ([]Record, error) {
	local, err := encodeFundingNonces(m.NextLocalNonces)
	if err != nil {
		return nil, err
	}
	hybrid, err := encodeFundingNonces(m.NextHybridNonces)
	if err != nil {
		return nil, err
	}

	return []Record{
		rec(TypeNextLocalNonces, local),
		rec(TypePerCommitmentHash, m.PerCommitmentHash[:]),
		rec(TypeNextPqHtlcKey, m.NextPqHtlcKey[:]),
		rec(TypeNextPerCommitmentPoint521, m.NextPerCommitmentPoint[:]),
		rec(TypeNextHybridNonces, hybrid),
	}, nil
}

// Encode returns the set's TLV stream, or ErrTooMany for a nonce list of
// 2^16 entries or more.
func (m *RevokeAndAckTlvs) Encode() ([]byte, error) {
	rs, err := m.records()
	if err != nil {
		return nil, err
	}

	return EncodeStream(rs), nil
}

// fromRecords reads the set from records by type.
func (m *RevokeAndAckTlvs) fromRecords(rs []Record) ([]Record, error) {
	v, err := required(rs, TypeNextLocalNonces)
	if err != nil {
		return nil, err
	}
	if m.NextLocalNonces, err = decodeFundingNonces(v); err != nil {
		return nil, err
	}

	v, err = requiredFixed(rs, TypePerCommitmentHash, 32)
	if err != nil {
		return nil, err
	}
	copy(m.PerCommitmentHash[:], v)

	v, err = requiredFixed(rs, TypeNextPqHtlcKey, ShrincsKeySize)
	if err != nil {
		return nil, err
	}
	copy(m.NextPqHtlcKey[:], v)

	v, err = requiredFixed(rs, TypeNextPerCommitmentPoint521, Point521Size)
	if err != nil {
		return nil, err
	}
	copy(m.NextPerCommitmentPoint[:], v)

	if v, err = required(rs, TypeNextHybridNonces); err != nil {
		return nil, err
	}
	if m.NextHybridNonces, err = decodeFundingNonces(v); err != nil {
		return nil, err
	}

	return m.records()
}

// DecodeRevokeAndAckTlvs is the strict decoder of the set.
func DecodeRevokeAndAckTlvs(b []byte) (*RevokeAndAckTlvs, error) {
	return decodeRevokeAndAckTlvs(b, false)
}

// DecodeRevokeAndAckTlvsLenient is the lenient decoder of the set.
func DecodeRevokeAndAckTlvsLenient(b []byte) (*RevokeAndAckTlvs, error) {
	return decodeRevokeAndAckTlvs(b, true)
}

// decodeRevokeAndAckTlvs decodes the set strictly or leniently.
func decodeRevokeAndAckTlvs(b []byte, lenient bool) (*RevokeAndAckTlvs,
	error) {

	m := new(RevokeAndAckTlvs)
	if err := decodeWith(b, revokeAndAckKnown, lenient,
		m.fromRecords); err != nil {

		return nil, err
	}

	return m, nil
}

// ChannelReestablishTlvs is the TLV set of channel_reestablish (section 8):
// the two nonce lists, and the flag turn_unfinished of the turn protocol's
// rule E2, which is present exactly when it is set.
type ChannelReestablishTlvs struct {
	// NextLocalNonces is type 22.
	NextLocalNonces []FundingNonce

	// NextHybridNonces is type 62.
	NextHybridNonces []FundingNonce

	// TurnUnfinished is type 74, present when the sender's turn is
	// unfinished.
	TurnUnfinished bool
}

// channelReestablishKnown is the types the set knows.
var channelReestablishKnown = []uint64{22, 62, 74}

// records returns the set's records in type order.
func (m *ChannelReestablishTlvs) records() ([]Record, error) {
	local, err := encodeFundingNonces(m.NextLocalNonces)
	if err != nil {
		return nil, err
	}
	hybrid, err := encodeFundingNonces(m.NextHybridNonces)
	if err != nil {
		return nil, err
	}

	rs := []Record{
		rec(TypeNextLocalNonces, local),
		rec(TypeNextHybridNonces, hybrid),
	}
	if m.TurnUnfinished {
		rs = append(rs, rec(TypeTurnUnfinished, []byte{}))
	}

	return rs, nil
}

// Encode returns the set's TLV stream, or ErrTooMany for a nonce list of
// 2^16 entries or more.
func (m *ChannelReestablishTlvs) Encode() ([]byte, error) {
	rs, err := m.records()
	if err != nil {
		return nil, err
	}

	return EncodeStream(rs), nil
}

// fromRecords reads the set from records by type. A flag with a non-empty
// value is rejected.
func (m *ChannelReestablishTlvs) fromRecords(rs []Record) ([]Record, error) {
	v, err := required(rs, TypeNextLocalNonces)
	if err != nil {
		return nil, err
	}
	if m.NextLocalNonces, err = decodeFundingNonces(v); err != nil {
		return nil, err
	}

	if v, err = required(rs, TypeNextHybridNonces); err != nil {
		return nil, err
	}
	if m.NextHybridNonces, err = decodeFundingNonces(v); err != nil {
		return nil, err
	}

	if r, ok := lookup(rs, TypeTurnUnfinished); ok {
		if len(r.Value) != 0 {
			return nil, badLen("turn_unfinished", len(r.Value))
		}
		m.TurnUnfinished = true
	}

	return m.records()
}

// DecodeChannelReestablishTlvs is the strict decoder of the set.
func DecodeChannelReestablishTlvs(b []byte) (*ChannelReestablishTlvs, error) {
	return decodeChannelReestablishTlvs(b, false)
}

// DecodeChannelReestablishTlvsLenient is the lenient decoder of the set.
func DecodeChannelReestablishTlvsLenient(b []byte) (*ChannelReestablishTlvs,
	error) {

	return decodeChannelReestablishTlvs(b, true)
}

// decodeChannelReestablishTlvs decodes the set strictly or leniently.
func decodeChannelReestablishTlvs(b []byte,
	lenient bool) (*ChannelReestablishTlvs, error) {

	m := new(ChannelReestablishTlvs)
	if err := decodeWith(b, channelReestablishKnown, lenient,
		m.fromRecords); err != nil {

		return nil, err
	}

	return m, nil
}

// ShutdownTlvs is the TLV set of shutdown (sections 4.1 and 9): the sender's
// closee nonce for each funding leaf.
type ShutdownTlvs struct {
	// ShutdownNonce is type 8, for funding_ecc.
	ShutdownNonce [PubNonceSize]byte

	// ShutdownHybridNonce is type 48, for funding_hybrid.
	ShutdownHybridNonce [PubNonceSize]byte
}

// shutdownKnown is the types the set knows.
var shutdownKnown = []uint64{8, 48}

// records returns the set's records in type order.
func (m *ShutdownTlvs) records() []Record {
	return []Record{
		rec(TypeShutdownNonce, m.ShutdownNonce[:]),
		rec(TypeShutdownHybridNonce, m.ShutdownHybridNonce[:]),
	}
}

// Encode returns the set's TLV stream.
func (m *ShutdownTlvs) Encode() []byte {
	return EncodeStream(m.records())
}

// fromRecords reads the set from records by type.
func (m *ShutdownTlvs) fromRecords(rs []Record) ([]Record, error) {
	v, err := requiredFixed(rs, TypeShutdownNonce, PubNonceSize)
	if err != nil {
		return nil, err
	}
	copy(m.ShutdownNonce[:], v)

	v, err = requiredFixed(rs, TypeShutdownHybridNonce, PubNonceSize)
	if err != nil {
		return nil, err
	}
	copy(m.ShutdownHybridNonce[:], v)

	return m.records(), nil
}

// DecodeShutdownTlvs is the strict decoder of the set.
func DecodeShutdownTlvs(b []byte) (*ShutdownTlvs, error) {
	return decodeShutdownTlvs(b, false)
}

// DecodeShutdownTlvsLenient is the lenient decoder of the set.
func DecodeShutdownTlvsLenient(b []byte) (*ShutdownTlvs, error) {
	return decodeShutdownTlvs(b, true)
}

// decodeShutdownTlvs decodes the set strictly or leniently.
func decodeShutdownTlvs(b []byte, lenient bool) (*ShutdownTlvs, error) {
	m := new(ShutdownTlvs)
	if err := decodeWith(b, shutdownKnown, lenient,
		m.fromRecords); err != nil {

		return nil, err
	}

	return m, nil
}

// ClosingCompleteTlvs is the TLV set of closing_complete (sections 4.1 and 9,
// rules CL1 and CL2). For each of the three closing transactions the closer
// may sign, the ECC-leaf partial signature with its closer nonce and the
// hybrid set. Each is optional on its own: a nil pointer is absent.
type ClosingCompleteTlvs struct {
	// CloserNoClosee is type 5.
	CloserNoClosee *PartialSigWithNonce

	// NoCloserClosee is type 6.
	NoCloserClosee *PartialSigWithNonce

	// CloserAndClosee is type 7.
	CloserAndClosee *PartialSigWithNonce

	// HybridCloserNoClosee is type 45.
	HybridCloserNoClosee *HybridCloserSig

	// HybridNoCloserClosee is type 46.
	HybridNoCloserClosee *HybridCloserSig

	// HybridCloserAndClosee is type 47.
	HybridCloserAndClosee *HybridCloserSig
}

// closingCompleteKnown is the types the set knows.
var closingCompleteKnown = []uint64{5, 6, 7, 45, 46, 47}

// records returns the set's records in type order.
func (m *ClosingCompleteTlvs) records() []Record {
	var rs []Record
	rs = appendPartialSigWithNonce(rs, TypeCloserNoClosee, m.CloserNoClosee)
	rs = appendPartialSigWithNonce(rs, TypeNoCloserClosee, m.NoCloserClosee)
	rs = appendPartialSigWithNonce(rs, TypeCloserAndClosee,
		m.CloserAndClosee)
	rs = appendHybridCloserSig(rs, TypeHybridCloserNoClosee,
		m.HybridCloserNoClosee)
	rs = appendHybridCloserSig(rs, TypeHybridNoCloserClosee,
		m.HybridNoCloserClosee)

	return appendHybridCloserSig(rs, TypeHybridCloserAndClosee,
		m.HybridCloserAndClosee)
}

// appendPartialSigWithNonce appends the record of type t holding p, or
// nothing if p is nil.
func appendPartialSigWithNonce(rs []Record, t uint64,
	p *PartialSigWithNonce) []Record {

	if p == nil {
		return rs
	}

	return append(rs, rec(t, p.encode()))
}

// appendHybridCloserSig appends the record of type t holding h, or nothing
// if h is nil.
func appendHybridCloserSig(rs []Record, t uint64, h *HybridCloserSig) []Record {
	if h == nil {
		return rs
	}

	return append(rs, rec(t, h.encode()))
}

// Encode returns the set's TLV stream.
func (m *ClosingCompleteTlvs) Encode() []byte {
	return EncodeStream(m.records())
}

// optPartialSigWithNonce reads an optional partial signature with nonce.
func optPartialSigWithNonce(rs []Record, t uint64) (*PartialSigWithNonce,
	error) {

	r, ok := lookup(rs, t)
	if !ok {
		return nil, nil
	}
	p, err := decodePartialSigWithNonce(r.Value)
	if err != nil {
		return nil, err
	}

	return &p, nil
}

// optHybridCloserSig reads an optional closer's hybrid set: 200 bytes, then a
// SHRINCS signature to the end of the value.
func optHybridCloserSig(rs []Record, t uint64) (*HybridCloserSig, error) {
	r, ok := lookup(rs, t)
	if !ok {
		return nil, nil
	}
	if len(r.Value) < PartialSigWithNonceSize {
		return nil, badLen("hybrid closer set", len(r.Value))
	}
	p, err := decodePartialSigWithNonce(
		r.Value[:PartialSigWithNonceSize],
	)
	if err != nil {
		return nil, err
	}
	s, err := NewShrincsSig(r.Value[PartialSigWithNonceSize:])
	if err != nil {
		return nil, err
	}

	return &HybridCloserSig{PartialSig: p, Shrincs: s}, nil
}

// fromRecords reads the set from records by type.
func (m *ClosingCompleteTlvs) fromRecords(rs []Record) ([]Record, error) {
	p, err := optPartialSigWithNonce(rs, TypeCloserNoClosee)
	if err != nil {
		return nil, err
	}
	m.CloserNoClosee = p

	p, err = optPartialSigWithNonce(rs, TypeNoCloserClosee)
	if err != nil {
		return nil, err
	}
	m.NoCloserClosee = p

	p, err = optPartialSigWithNonce(rs, TypeCloserAndClosee)
	if err != nil {
		return nil, err
	}
	m.CloserAndClosee = p

	h, err := optHybridCloserSig(rs, TypeHybridCloserNoClosee)
	if err != nil {
		return nil, err
	}
	m.HybridCloserNoClosee = h

	h, err = optHybridCloserSig(rs, TypeHybridNoCloserClosee)
	if err != nil {
		return nil, err
	}
	m.HybridNoCloserClosee = h

	h, err = optHybridCloserSig(rs, TypeHybridCloserAndClosee)
	if err != nil {
		return nil, err
	}
	m.HybridCloserAndClosee = h

	return m.records(), nil
}

// DecodeClosingCompleteTlvs is the strict decoder of the set.
func DecodeClosingCompleteTlvs(b []byte) (*ClosingCompleteTlvs, error) {
	return decodeClosingCompleteTlvs(b, false)
}

// DecodeClosingCompleteTlvsLenient is the lenient decoder of the set.
func DecodeClosingCompleteTlvsLenient(b []byte) (*ClosingCompleteTlvs,
	error) {

	return decodeClosingCompleteTlvs(b, true)
}

// decodeClosingCompleteTlvs decodes the set strictly or leniently.
func decodeClosingCompleteTlvs(b []byte,
	lenient bool) (*ClosingCompleteTlvs, error) {

	m := new(ClosingCompleteTlvs)
	if err := decodeWith(b, closingCompleteKnown, lenient,
		m.fromRecords); err != nil {

		return nil, err
	}

	return m, nil
}

// ClosingSigTlvs is the TLV set of closing_sig (sections 4.1 and 9, rules CL1
// and CL2). For the closing transaction the closee signs, the ECC-leaf
// partial signature and the hybrid set, and the closee's next nonce for each
// funding leaf. A nil pointer is absent.
type ClosingSigTlvs struct {
	// CloserNoClosee is type 5.
	CloserNoClosee *[PartialSigSize]byte

	// NoCloserClosee is type 6.
	NoCloserClosee *[PartialSigSize]byte

	// CloserAndClosee is type 7.
	CloserAndClosee *[PartialSigSize]byte

	// NextCloseeNonce is type 22.
	NextCloseeNonce [PubNonceSize]byte

	// HybridCloserNoClosee is type 45.
	HybridCloserNoClosee *HybridCloseeSig

	// HybridNoCloserClosee is type 46.
	HybridNoCloserClosee *HybridCloseeSig

	// HybridCloserAndClosee is type 47.
	HybridCloserAndClosee *HybridCloseeSig

	// NextCloseeHybridNonce is type 62.
	NextCloseeHybridNonce [PubNonceSize]byte
}

// closingSigKnown is the types the set knows.
var closingSigKnown = []uint64{5, 6, 7, 22, 45, 46, 47, 62}

// records returns the set's records in type order.
func (m *ClosingSigTlvs) records() []Record {
	var rs []Record
	rs = appendPartialSig(rs, TypeCloserNoClosee, m.CloserNoClosee)
	rs = appendPartialSig(rs, TypeNoCloserClosee, m.NoCloserClosee)
	rs = appendPartialSig(rs, TypeCloserAndClosee, m.CloserAndClosee)
	rs = append(rs, rec(TypeNextCloseeNonce, m.NextCloseeNonce[:]))
	rs = appendHybridCloseeSig(rs, TypeHybridCloserNoClosee,
		m.HybridCloserNoClosee)
	rs = appendHybridCloseeSig(rs, TypeHybridNoCloserClosee,
		m.HybridNoCloserClosee)
	rs = appendHybridCloseeSig(rs, TypeHybridCloserAndClosee,
		m.HybridCloserAndClosee)

	return append(rs, rec(TypeNextCloseeHybridNonce,
		m.NextCloseeHybridNonce[:]))
}

// appendPartialSig appends the record of type t holding p, or nothing if p
// is nil.
func appendPartialSig(rs []Record, t uint64, p *[PartialSigSize]byte) []Record {
	if p == nil {
		return rs
	}

	return append(rs, rec(t, p[:]))
}

// appendHybridCloseeSig appends the record of type t holding h, or nothing
// if h is nil.
func appendHybridCloseeSig(rs []Record, t uint64, h *HybridCloseeSig) []Record {
	if h == nil {
		return rs
	}

	return append(rs, rec(t, h.encode()))
}

// Encode returns the set's TLV stream.
func (m *ClosingSigTlvs) Encode() []byte {
	return EncodeStream(m.records())
}

// optPartialSig reads an optional 66-byte partial signature.
func optPartialSig(rs []Record, t uint64) (*[PartialSigSize]byte, error) {
	r, ok := lookup(rs, t)
	if !ok {
		return nil, nil
	}
	if len(r.Value) != PartialSigSize {
		return nil, badLen("partial signature", len(r.Value))
	}
	p := [PartialSigSize]byte(r.Value)

	return &p, nil
}

// optHybridCloseeSig reads an optional closee's hybrid set: 66 bytes, then a
// SHRINCS signature to the end of the value.
func optHybridCloseeSig(rs []Record, t uint64) (*HybridCloseeSig, error) {
	r, ok := lookup(rs, t)
	if !ok {
		return nil, nil
	}
	if len(r.Value) < PartialSigSize {
		return nil, badLen("hybrid closee set", len(r.Value))
	}
	s, err := NewShrincsSig(r.Value[PartialSigSize:])
	if err != nil {
		return nil, err
	}

	return &HybridCloseeSig{
		PartialSig: [PartialSigSize]byte(r.Value[:PartialSigSize]),
		Shrincs:    s,
	}, nil
}

// fromRecords reads the set from records by type.
func (m *ClosingSigTlvs) fromRecords(rs []Record) ([]Record, error) {
	p, err := optPartialSig(rs, TypeCloserNoClosee)
	if err != nil {
		return nil, err
	}
	m.CloserNoClosee = p

	p, err = optPartialSig(rs, TypeNoCloserClosee)
	if err != nil {
		return nil, err
	}
	m.NoCloserClosee = p

	p, err = optPartialSig(rs, TypeCloserAndClosee)
	if err != nil {
		return nil, err
	}
	m.CloserAndClosee = p

	v, err := requiredFixed(rs, TypeNextCloseeNonce, PubNonceSize)
	if err != nil {
		return nil, err
	}
	copy(m.NextCloseeNonce[:], v)

	h, err := optHybridCloseeSig(rs, TypeHybridCloserNoClosee)
	if err != nil {
		return nil, err
	}
	m.HybridCloserNoClosee = h

	h, err = optHybridCloseeSig(rs, TypeHybridNoCloserClosee)
	if err != nil {
		return nil, err
	}
	m.HybridNoCloserClosee = h

	h, err = optHybridCloseeSig(rs, TypeHybridCloserAndClosee)
	if err != nil {
		return nil, err
	}
	m.HybridCloserAndClosee = h

	v, err = requiredFixed(rs, TypeNextCloseeHybridNonce, PubNonceSize)
	if err != nil {
		return nil, err
	}
	copy(m.NextCloseeHybridNonce[:], v)

	return m.records(), nil
}

// DecodeClosingSigTlvs is the strict decoder of the set.
func DecodeClosingSigTlvs(b []byte) (*ClosingSigTlvs, error) {
	return decodeClosingSigTlvs(b, false)
}

// DecodeClosingSigTlvsLenient is the lenient decoder of the set.
func DecodeClosingSigTlvsLenient(b []byte) (*ClosingSigTlvs, error) {
	return decodeClosingSigTlvs(b, true)
}

// decodeClosingSigTlvs decodes the set strictly or leniently.
func decodeClosingSigTlvs(b []byte, lenient bool) (*ClosingSigTlvs, error) {
	m := new(ClosingSigTlvs)
	if err := decodeWith(b, closingSigKnown, lenient,
		m.fromRecords); err != nil {

		return nil, err
	}

	return m, nil
}
