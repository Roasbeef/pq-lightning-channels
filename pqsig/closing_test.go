package pqsig

import (
	"bytes"
	"errors"
	"testing"

	"github.com/stretchr/testify/require"
)

// closingTestKey returns a small key with closing leaves.
func closingTestKey(t *testing.T, depth, closing uint8) *Signer {
	t.Helper()

	s, err := GenerateKeyWithClosing(
		bytes.Repeat([]byte{0x5c}, SeedSize), depth, closing,
	)
	require.NoError(t, err)

	return s
}

// TestClosingRoundTrip signs with every commitment leaf and every closing
// leaf of a small key and checks that each signature verifies as what it is
// and as nothing else.
func TestClosingRoundTrip(t *testing.T) {
	t.Parallel()

	const depth, closing = 3, 4
	s := closingTestKey(t, depth, closing)
	pub := s.PublicKey()
	digest := [32]byte{1, 2, 3}

	require.Equal(t, uint8(closing), s.ClosingLeaves())
	require.Equal(t, uint64(1<<depth-1), s.MaxHeight())

	for height := uint64(0); height <= s.MaxHeight(); height++ {
		sig, err := s.Sign(height, digest)
		require.NoError(t, err)

		require.NoError(t, VerifyWithClosing(
			pub, depth, closing, height, digest, sig, false,
		))

		// Another height, another layout and a closing leaf must
		// each be refused before the library is asked.
		other := (height + 1) % (s.MaxHeight() + 1)
		require.ErrorIs(t, VerifyWithClosing(
			pub, depth, closing, other, digest, sig, false,
		), ErrWrongLeaf)
		require.ErrorIs(t, Verify(
			pub, depth, height, digest, sig, false,
		), ErrWrongLeaf)
		for i := range uint8(closing) {
			require.ErrorIs(t, VerifyClosing(
				pub, depth, closing, i, digest, sig, false,
			), ErrWrongLeaf)
		}
	}

	for i := range uint8(closing) {
		sig, err := s.SignClosing(i, digest)
		require.NoError(t, err)

		size, err := ClosingSignatureSize(depth, closing, i)
		require.NoError(t, err)
		require.Len(t, sig, size)

		require.NoError(t, VerifyClosing(
			pub, depth, closing, i, digest, sig, false,
		))
		require.ErrorIs(t, VerifyClosing(
			pub, depth, closing, (i+1)%closing, digest, sig, false,
		), ErrWrongLeaf)

		// A closing signature is not a commitment signature at any
		// height, including the heights just past the commitment
		// leaves, where the state counter of this leaf lies.
		for height := uint64(0); height <= 1<<depth+closing; height++ {
			require.ErrorIs(t, VerifyWithClosing(
				pub, depth, closing, height, digest, sig, false,
			), ErrWrongLeaf)
		}

		wrong := digest
		wrong[0] ^= 1
		require.ErrorIs(t, VerifyClosing(
			pub, depth, closing, i, wrong, sig, false,
		), ErrInvalidSignature)
	}
}

// TestClosingBounds checks that a key signs only with leaves it has, and
// that Sign cannot be made to use a closing leaf by passing a height past
// the commitment leaves.
func TestClosingBounds(t *testing.T) {
	t.Parallel()

	const depth, closing = 2, 2
	s := closingTestKey(t, depth, closing)
	digest := [32]byte{9}

	_, err := s.Sign(1<<depth, digest)
	require.ErrorIs(t, err, ErrHeightOutOfRange)

	_, err = s.SignClosing(closing, digest)
	require.ErrorIs(t, err, ErrNoClosingLeaf)

	plain, err := GenerateKey(bytes.Repeat([]byte{0x5c}, SeedSize), depth)
	require.NoError(t, err)
	require.Zero(t, plain.ClosingLeaves())
	_, err = plain.SignClosing(0, digest)
	require.ErrorIs(t, err, ErrNoClosingLeaf)

	require.ErrorIs(t, VerifyClosing(
		s.PublicKey(), depth, closing, closing, digest, nil, false,
	), ErrNoClosingLeaf)

	bad := []struct {
		depth, closing uint8
		want           error
	}{
		{0, 1, ErrBadDepth},
		{MaxDepth + 1, 1, ErrBadDepth},
		{depth, 0, ErrBadClosing},
		{depth, MaxClosingLeaves + 1, ErrBadClosing},
	}
	for _, b := range bad {
		_, err := GenerateKeyWithClosing(
			make([]byte, SeedSize), b.depth, b.closing,
		)
		require.ErrorIs(t, err, b.want)

		_, err = CommitmentSignatureSize(b.depth, b.closing)
		require.ErrorIs(t, err, b.want)

		err = VerifyWithClosing(
			s.PublicKey(), b.depth, b.closing, 0, digest, nil, false,
		)
		require.ErrorIs(t, err, b.want)
	}

	// The largest layout the bounds allow is one the library accepts.
	_, err = CommitmentSignatureSize(MaxDepth, MaxClosingLeaves)
	require.NoError(t, err)
}

// TestClosingStateless checks that a stateless signature is accepted for a
// key with closing leaves only when the caller allows it.
func TestClosingStateless(t *testing.T) {
	t.Parallel()

	const depth, closing = 2, 1
	s := closingTestKey(t, depth, closing)
	pub := s.PublicKey()
	digest := [32]byte{4}
	sig := s.SignStateless(digest)

	require.ErrorIs(t, VerifyClosing(
		pub, depth, closing, 0, digest, sig, false,
	), ErrStatelessNotAllowed)
	require.NoError(t, VerifyClosing(
		pub, depth, closing, 0, digest, sig, true,
	))
	require.ErrorIs(t, VerifyWithClosing(
		pub, depth, closing, 0, digest, sig, false,
	), ErrStatelessNotAllowed)
	require.NoError(t, VerifyWithClosing(
		pub, depth, closing, 1<<depth, digest, sig, true,
	))
}

// TestClosingSizes pins the sizes the layout gives against the formula of
// the spec README, 531 + ceil(d/8) + 16d for a leaf at depth d, without
// generating a key.
func TestClosingSizes(t *testing.T) {
	t.Parallel()

	size := func(depth int) int {
		return 531 + (depth+7)/8 + 16*depth
	}

	// The commitment leaves of a depth 20 key move to depth 21.
	got, err := CommitmentSignatureSize(20, 8)
	require.NoError(t, err)
	require.Equal(t, size(21), got)
	require.Equal(t, 870, got)

	// Closing leaf i is at depth i+2, except the last, which shares the
	// depth of the one before it.
	for i := range uint8(8) {
		got, err := ClosingSignatureSize(20, 8, i)
		require.NoError(t, err)
		require.Equal(t, size(min(int(i)+2, 8)), got)
	}
	first, err := ClosingSignatureSize(20, 8, 0)
	require.NoError(t, err)
	require.Equal(t, 564, first)

	// A key with one closing leaf has it directly under the root.
	only, err := ClosingSignatureSize(20, 1, 0)
	require.NoError(t, err)
	require.Equal(t, 548, only)

	_, err = ClosingSignatureSize(20, 8, 8)
	require.True(t, errors.Is(err, ErrNoClosingLeaf))
}
