package pqwire

import (
	"bytes"
	"testing"

	"github.com/stretchr/testify/require"
)

// The vectors exercise most rejections through the strict decoder, which
// also re-encodes and compares. The tests here reach the checks that the
// re-encoding would otherwise mask, or that guard a slice, by asserting the
// error each check returns.

// stream encodes records.
func stream(rs ...Record) []byte {
	return EncodeStream(rs)
}

// zeros returns n zero bytes.
func zeros(n int) []byte {
	return make([]byte, n)
}

// validShrincs returns a valid SHRINCS signature of 548 bytes.
func validShrincs() []byte {
	return bytes.Repeat([]byte{0x5a}, 548)
}

// TestReadBigSizeShort checks that a BigSize whose prefix promises more
// bytes than the input holds is refused.
func TestReadBigSizeShort(t *testing.T) {
	for _, b := range [][]byte{{0xfd, 0x00}, {0xfe, 0, 0, 1}, {0xff, 0}} {
		_, _, err := ReadBigSize(b)
		require.ErrorIs(t, err, ErrShort, "%x", b)
	}
}

// TestRequiredRecordMissing checks that a missing required record is
// reported as missing, not as a bad value.
func TestRequiredRecordMissing(t *testing.T) {
	b := stream(Record{Type: 2, Value: zeros(200)},
		Record{Type: 58, Value: zeros(200)})
	_, err := DecodeFundingCreatedTlvs(b)
	require.ErrorIs(t, err, ErrMissing)
}

// TestHybridSetsShort checks that a closer's or closee's hybrid set shorter
// than its fixed part is refused, and does not run past the value.
func TestHybridSetsShort(t *testing.T) {
	_, err := DecodeClosingCompleteTlvs(stream(
		Record{Type: 45, Value: zeros(PartialSigWithNonceSize - 1)}))
	require.ErrorIs(t, err, ErrBadValue)

	_, err = DecodeClosingSigTlvs(stream(
		Record{Type: 22, Value: zeros(PubNonceSize)},
		Record{Type: 45, Value: zeros(PartialSigSize - 1)},
		Record{Type: 62, Value: zeros(PubNonceSize)}))
	require.ErrorIs(t, err, ErrBadValue)
}

// commitmentRecords returns a valid commitment_signed stream for a shape of
// one plain entry, with the type 54 value given.
func commitmentRecords(sigs54 []byte) []byte {
	return stream(
		Record{Type: 2, Value: zeros(200)},
		Record{Type: 50, Value: validShrincs()},
		Record{Type: 52, Value: zeros(48)},
		Record{Type: 54, Value: sigs54},
		Record{Type: 56, Value: nil},
		Record{Type: 58, Value: zeros(200)},
		Record{Type: 64, Value: zeros(Sig521Size)},
	)
}

// TestHtlcSigsTrailing checks that bytes after the last HTLC signature of
// the shape are refused as a bad value.
func TestHtlcSigsTrailing(t *testing.T) {
	shape := Shape{EntryPlain}

	_, err := DecodeCommitmentSignedTlvs(commitmentRecords(
		zeros(Sig521Size)), shape)
	require.NoError(t, err)

	_, err = DecodeCommitmentSignedTlvs(commitmentRecords(
		zeros(Sig521Size+1)), shape)
	require.ErrorIs(t, err, ErrBadValue)
}

// TestEncodeShapeMismatch checks that the encoder refuses HTLC signatures
// that do not match the shape, in number or in kind.
func TestEncodeShapeMismatch(t *testing.T) {
	sig, err := NewShrincsSig(validShrincs())
	require.NoError(t, err)

	m := CommitmentSignedTlvs{
		PqCommitmentSig:    sig,
		P521HtlcSigs:       []HtlcSig{{Kind: EntryPlain}},
		HybridP521HtlcSigs: []HtlcSig{{Kind: EntryPlain}},
	}
	_, err = m.Encode(Shape{EntryPlain})
	require.NoError(t, err)

	_, err = m.Encode(Shape{})
	require.ErrorIs(t, err, ErrBadValue)

	_, err = m.Encode(Shape{EntryPre})
	require.ErrorIs(t, err, ErrBadValue)
}

// TestListBounds checks the bound of every list: 2^16 entries or more is
// refused, on decoding and on encoding.
func TestListBounds(t *testing.T) {
	n := maxEntries

	// Funding nonces.
	_, err := decodeFundingNonces(zeros(n * FundingNonceSize))
	require.ErrorIs(t, err, ErrTooMany)
	_, err = encodeFundingNonces(make([]FundingNonce, n))
	require.ErrorIs(t, err, ErrTooMany)
	_, err = encodeFundingNonces(make([]FundingNonce, n-1))
	require.NoError(t, err)

	// Pre-signatures.
	_, err = decodePreSigs(zeros(n * PreSigSize))
	require.ErrorIs(t, err, ErrTooMany)
	_, err = encodePreSigs(make([]PreSig, n))
	require.ErrorIs(t, err, ErrTooMany)

	// Length-prefixed SHRINCS signatures.
	one := append([]byte{0x02, 0x24}, validShrincs()...)
	_, err = decodeShrincsSigs(bytes.Repeat(one, n))
	require.ErrorIs(t, err, ErrTooMany)
	_, err = encodeShrincsSigs(make([]ShrincsSig, n))
	require.ErrorIs(t, err, ErrTooMany)

	// A shape of 2^16 entries.
	_, err = decodeSigs(nil, make(Shape, n))
	require.ErrorIs(t, err, ErrTooMany)
}

// TestValidShrincsLen checks the SHRINCS lengths at each boundary: 548 to
// 4,619 bytes, or exactly 5,777.
func TestValidShrincsLen(t *testing.T) {
	for n, ok := range map[int]bool{
		547: false, 548: true, 4619: true, 4620: false,
		5776: false, 5777: true, 5778: false,
	} {
		require.Equal(t, ok, ValidShrincsLen(n), "%d", n)
	}
}

// TestBigSizeWidths checks each width of a BigSize: the smallest and
// largest value of each read back, and the largest value of the width below
// written in it is refused as non-minimal.
func TestBigSizeWidths(t *testing.T) {
	for _, n := range []uint64{0, 0xfc, 0xfd, 0xffff, 0x10000, 0xffffffff,
		0x100000000, 1<<64 - 1} {

		got, rest, err := ReadBigSize(AppendBigSize(nil, n))
		require.NoError(t, err, "%x", n)
		require.Equal(t, n, got)
		require.Empty(t, rest)
	}

	for _, b := range [][]byte{
		{0xfd, 0x00, 0xfc},
		{0xfe, 0x00, 0x00, 0xff, 0xff},
		{0xff, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff},
	} {
		_, _, err := ReadBigSize(b)
		require.ErrorIs(t, err, ErrNonMinimal, "%x", b)
	}
}

// TestStreamRepeatedType checks that a type that appears twice is refused,
// whatever the type, so a repeated unknown odd type is refused by the
// lenient decoders as by Lean's.
func TestStreamRepeatedType(t *testing.T) {
	b := append(stream(Record{Type: 1001, Value: []byte{1}}),
		stream(Record{Type: 1001, Value: []byte{2}})...)
	_, err := DecodeStream(b)
	require.ErrorIs(t, err, ErrOrder)
}

// TestPartialSigLength checks that a partial signature with nonce must be
// exactly 200 bytes, so a short value is refused rather than read past.
func TestPartialSigLength(t *testing.T) {
	for _, n := range []int{10, PartialSigWithNonceSize - 1,
		PartialSigWithNonceSize + 1} {

		_, err := decodePartialSigWithNonce(zeros(n))
		require.ErrorIs(t, err, ErrBadValue, "%d", n)
	}
	_, err := decodePartialSigWithNonce(zeros(PartialSigWithNonceSize))
	require.NoError(t, err)
}
