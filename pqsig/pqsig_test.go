package pqsig

import (
	"bytes"
	"crypto/sha256"
	"math"
	"testing"

	"github.com/btcsuite/btcd/shrincs"
	"github.com/stretchr/testify/require"
	"pgregory.net/rapid"
)

// testDepth is the tree depth most tests use: 16 leaves, so signing takes
// well under a millisecond.
const testDepth = 4

// testKey returns a key from a seed derived from tag, at the given depth.
func testKey(t testing.TB, tag string, depth uint8) *Signer {
	t.Helper()

	h := sha256.Sum256([]byte(tag))
	seed := append(h[:], h[:SeedSize-len(h)]...)

	s, err := GenerateKey(seed, depth)
	require.NoError(t, err)

	return s
}

func digestOf(tag string) [32]byte {
	return sha256.Sum256([]byte(tag))
}

// verify is Verify with the signer's own key and depth.
func verify(s *Signer, height uint64, d [32]byte, sig []byte,
	stateless bool) error {

	return Verify(s.PublicKey(), s.Depth(), height, d, sig, stateless)
}

func TestRoundTrip(t *testing.T) {
	t.Parallel()

	// Depth 9 has a two-byte leaf index; depth 4 and 8 have one byte.
	for _, depth := range []uint8{1, testDepth, 8, 9} {
		s := testKey(t, "round trip", depth)
		d := digestOf("commitment")

		heights := []uint64{0, 1, s.MaxHeight() / 2, s.MaxHeight()}
		for _, h := range heights {
			sig, err := s.Sign(h, d)
			require.NoError(t, err)
			require.False(t, IsStateless(sig))
			require.NoError(t, verify(s, h, d, sig, false))

			// A stateful signature also verifies where stateless
			// ones are allowed.
			require.NoError(t, verify(s, h, d, sig, true))
		}
	}
}

// TestLeafMapping pins down how a height maps to a leaf: the signature names
// leaf index == height at depth 255 - first byte, so counter n selects leaf
// n of a balanced tree.
func TestLeafMapping(t *testing.T) {
	t.Parallel()

	s := testKey(t, "mapping", 9)
	d := digestOf("m")

	for _, h := range []uint64{0, 1, 255, 256, 511} {
		sig, err := s.Sign(h, d)
		require.NoError(t, err)

		require.Equal(t, byte(shrincs.FXMSSHeight-9), sig[0])
		idx := uint64(sig[17])<<8 | uint64(sig[18])
		require.Equal(t, h, idx)
	}
}

// TestSignatureSize checks the stateful size formula the README tabulates:
// height byte, 16-byte R, ceil(depth/8) index bytes, a 2-byte counter, 32
// WOTS+C chains of 16 bytes, and one 16-byte sibling per level.
func TestSignatureSize(t *testing.T) {
	t.Parallel()

	for _, depth := range []uint8{1, 4, 8, 9, 10, 12} {
		s := testKey(t, "size", depth)
		sig, err := s.Sign(s.MaxHeight(), digestOf("x"))
		require.NoError(t, err)

		want := 1 + 16 + (int(depth)+7)/8 + 2 + 32*16 + 16*int(depth)
		require.Len(t, sig, want, "depth %d", depth)
		t.Logf("depth %d: %d bytes", depth, len(sig))
	}
}

func TestSignPastTreeRefused(t *testing.T) {
	t.Parallel()

	s := testKey(t, "past", testDepth)
	d := digestOf("x")

	for _, h := range []uint64{s.MaxHeight() + 1, 1 << 20, math.MaxUint64} {
		sig, err := s.Sign(h, d)
		require.ErrorIs(t, err, ErrHeightOutOfRange)
		require.Nil(t, sig)
	}

	// The library would have fallen back to a stateless signature here;
	// that is the behavior Sign exists to prevent.
	sig, err := s.sk.Sign(
		d[:], []byte(Context),
		shrincs.WithStateCounter(s.MaxHeight()+1),
	)
	require.NoError(t, err)
	require.True(t, IsStateless(sig))
}

func TestWrongHeightRejected(t *testing.T) {
	t.Parallel()

	s := testKey(t, "height", testDepth)
	d := digestOf("x")

	for n := uint64(0); n <= s.MaxHeight(); n++ {
		sig, err := s.Sign(n, d)
		require.NoError(t, err)

		for m := uint64(0); m <= s.MaxHeight()+2; m++ {
			err := verify(s, m, d, sig, true)
			if m == n {
				require.NoError(t, err)
				continue
			}
			require.ErrorIs(t, err, ErrWrongLeaf, "n=%d m=%d", n, m)
		}
	}
}

// TestIndexBeyondTreeRejected builds a signature whose encoded index has a
// bit set above the tree depth, and checks the library refuses it even when
// the caller's height matches the forged index.
func TestIndexBeyondTreeRejected(t *testing.T) {
	t.Parallel()

	s := testKey(t, "beyond", testDepth)
	d := digestOf("x")

	sig, err := s.Sign(3, d)
	require.NoError(t, err)

	sig[17] |= 1 << testDepth
	require.ErrorIs(
		t, verify(s, 3|1<<testDepth, d, sig, false),
		ErrInvalidSignature,
	)
}

func TestWrongDepthRejected(t *testing.T) {
	t.Parallel()

	s := testKey(t, "depth", testDepth)
	d := digestOf("x")
	sig, err := s.Sign(2, d)
	require.NoError(t, err)

	for _, depth := range []uint8{1, testDepth - 1, testDepth + 1, 9} {
		err := Verify(s.PublicKey(), depth, 2, d, sig, false)
		require.Error(t, err)
	}
	require.ErrorIs(
		t, Verify(s.PublicKey(), testDepth+1, 2, d, sig, false),
		ErrWrongLeaf,
	)

	require.ErrorIs(
		t, Verify(s.PublicKey(), 0, 2, d, sig, false), ErrBadDepth,
	)
	require.ErrorIs(
		t, Verify(s.PublicKey(), MaxDepth+1, 2, d, sig, false),
		ErrBadDepth,
	)
}

func TestWrongDigestRejected(t *testing.T) {
	t.Parallel()

	s := testKey(t, "digest", testDepth)
	sig, err := s.Sign(5, digestOf("a"))
	require.NoError(t, err)

	require.ErrorIs(
		t, verify(s, 5, digestOf("b"), sig, false), ErrInvalidSignature,
	)

	st := s.SignStateless(digestOf("a"))
	require.ErrorIs(
		t, verify(s, 5, digestOf("b"), st, true), ErrInvalidSignature,
	)
}

func TestWrongKeyRejected(t *testing.T) {
	t.Parallel()

	a := testKey(t, "key a", testDepth)
	b := testKey(t, "key b", testDepth)
	d := digestOf("x")

	sig, err := a.Sign(1, d)
	require.NoError(t, err)
	require.ErrorIs(t, verify(b, 1, d, sig, false), ErrInvalidSignature)

	st := a.SignStateless(d)
	require.ErrorIs(t, verify(b, 1, d, st, true), ErrInvalidSignature)
}

func TestStatelessPolicy(t *testing.T) {
	t.Parallel()

	s := testKey(t, "stateless", testDepth)
	d := digestOf("x")
	st := s.SignStateless(d)

	require.True(t, IsStateless(st))
	require.Len(t, st, shrincs.StatelessSignatureSize)

	require.ErrorIs(t, verify(s, 3, d, st, false), ErrStatelessNotAllowed)
	require.NoError(t, verify(s, 3, d, st, true))

	// A stateless signature carries no leaf, so any height will do,
	// including one past the tree.
	require.NoError(t, verify(s, s.MaxHeight()+10, d, st, true))
}

func TestContextSeparation(t *testing.T) {
	t.Parallel()

	s := testKey(t, "context", testDepth)
	d := digestOf("x")

	other, err := s.sk.Sign(
		d[:], []byte("other use"), shrincs.WithStateCounter(1),
	)
	require.NoError(t, err)
	require.ErrorIs(t, verify(s, 1, d, other, false), ErrInvalidSignature)

	st, err := s.sk.Sign(d[:], []byte("other use"))
	require.NoError(t, err)
	require.ErrorIs(t, verify(s, 1, d, st, true), ErrInvalidSignature)
}

func TestTruncatedRejected(t *testing.T) {
	t.Parallel()

	s := testKey(t, "trunc", testDepth)
	d := digestOf("x")

	sig, err := s.Sign(6, d)
	require.NoError(t, err)

	for n := 0; n < len(sig); n++ {
		require.Error(t, verify(s, 6, d, sig[:n], true), "len %d", n)
	}
	require.Error(t, verify(s, 6, d, append(sig[:len(sig):len(sig)], 0), true))

	st := s.SignStateless(d)
	for _, n := range []int{0, 1, 17, 100, len(st) - 1} {
		require.Error(t, verify(s, 6, d, st[:n], true), "len %d", n)
	}
	require.Error(t, verify(s, 6, d, append(st[:len(st):len(st)], 0), true))
}

func TestBitFlipRejected(t *testing.T) {
	t.Parallel()

	s := testKey(t, "flip", testDepth)
	d := digestOf("x")

	sig, err := s.Sign(6, d)
	require.NoError(t, err)

	// Every bit of a stateful signature matters.
	for i := range sig {
		for bit := 0; bit < 8; bit++ {
			bad := bytes.Clone(sig)
			bad[i] ^= 1 << bit
			require.Error(
				t, verify(s, 6, d, bad, true),
				"byte %d bit %d", i, bit,
			)
		}
	}

	// A sample of a stateless signature, since each check costs more.
	st := s.SignStateless(d)
	for i := 0; i < len(st); i += 211 {
		bad := bytes.Clone(st)
		bad[i] ^= 0x01
		require.Error(t, verify(s, 6, d, bad, true), "byte %d", i)
	}
}

func TestDeterministic(t *testing.T) {
	t.Parallel()

	s := testKey(t, "det", testDepth)
	d := digestOf("x")

	a, err := s.Sign(4, d)
	require.NoError(t, err)
	b, err := s.Sign(4, d)
	require.NoError(t, err)
	require.Equal(t, a, b)

	// A key rebuilt from the same seed signs the same bytes.
	c, err := testKey(t, "det", testDepth).Sign(4, d)
	require.NoError(t, err)
	require.Equal(t, a, c)

	require.Equal(t, s.SignStateless(d), s.SignStateless(d))

	// Different heights or digests give different bytes.
	e, err := s.Sign(5, d)
	require.NoError(t, err)
	require.NotEqual(t, a, e)
}

func TestGenerateKeyArgs(t *testing.T) {
	t.Parallel()

	seed := make([]byte, SeedSize)

	_, err := GenerateKey(seed, 0)
	require.ErrorIs(t, err, ErrBadDepth)
	_, err = GenerateKey(seed, MaxDepth+1)
	require.ErrorIs(t, err, ErrBadDepth)
	_, err = GenerateKey(seed[:SeedSize-1], testDepth)
	require.ErrorIs(t, err, shrincs.ErrInvalidSeedSize)

	s, err := GenerateKey(seed, testDepth)
	require.NoError(t, err)
	require.Equal(t, uint8(testDepth), s.Depth())
	require.Equal(t, uint64(15), s.MaxHeight())
}

// TestProperties checks, for random heights and digests, that a signature
// verifies at its own height and at no other.
func TestProperties(t *testing.T) {
	t.Parallel()

	s := testKey(t, "props", testDepth)

	rapid.Check(t, func(t *rapid.T) {
		d := [32]byte(rapid.SliceOfN(rapid.Byte(), 32, 32).Draw(t, "d"))
		h := rapid.Uint64Range(0, s.MaxHeight()).Draw(t, "h")
		m := rapid.Uint64Range(0, 2*s.MaxHeight()).Draw(t, "m")

		sig, err := s.Sign(h, d)
		require.NoError(t, err)
		require.NoError(t, verify(s, h, d, sig, false))

		again, err := s.Sign(h, d)
		require.NoError(t, err)
		require.True(t, bytes.Equal(sig, again))

		if m != h {
			require.Error(t, verify(s, m, d, sig, true))
		}

		d[0] ^= 1
		require.Error(t, verify(s, h, d, sig, true))
	})
}

var errSink error

func BenchmarkKeyGen(b *testing.B) {
	for _, depth := range []uint8{4, 8, 10, 12} {
		b.Run(depthName(depth), func(b *testing.B) {
			seed := make([]byte, SeedSize)
			for b.Loop() {
				_, errSink = GenerateKey(seed, depth)
			}
		})
	}
}

func BenchmarkSign(b *testing.B) {
	for _, depth := range []uint8{4, 8, 10, 12} {
		b.Run(depthName(depth), func(b *testing.B) {
			s := testKey(b, "bench", depth)
			d := digestOf("x")
			for b.Loop() {
				_, errSink = s.Sign(s.MaxHeight(), d)
			}
		})
	}
}

func BenchmarkSignStateless(b *testing.B) {
	s := testKey(b, "bench", testDepth)
	d := digestOf("x")
	for b.Loop() {
		s.SignStateless(d)
	}
}

func BenchmarkVerify(b *testing.B) {
	for _, depth := range []uint8{4, 8, 10, 12} {
		b.Run(depthName(depth), func(b *testing.B) {
			s := testKey(b, "bench", depth)
			d := digestOf("x")
			sig, err := s.Sign(s.MaxHeight(), d)
			require.NoError(b, err)
			for b.Loop() {
				errSink = verify(s, s.MaxHeight(), d, sig, false)
			}
		})
	}
}

func BenchmarkVerifyStateless(b *testing.B) {
	s := testKey(b, "bench", testDepth)
	d := digestOf("x")
	sig := s.SignStateless(d)
	for b.Loop() {
		errSink = verify(s, 0, d, sig, true)
	}
}

func depthName(d uint8) string {
	return "depth" + string(rune('0'+d/10)) + string(rune('0'+d%10))
}
