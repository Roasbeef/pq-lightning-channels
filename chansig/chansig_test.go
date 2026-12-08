package chansig

import (
	"bytes"
	"encoding/hex"
	"fmt"
	"sync"
	"testing"

	"github.com/roasbeef/pq-lightning-channels/pqsig"
	"github.com/stretchr/testify/require"
	"pgregory.net/rapid"
)

// testDepth is the SHRINCS tree depth the tests use: 16 leaves, heights 0 to
// 15, which keeps key generation and stateful signing cheap.
const testDepth = 4

// allModes lists every mode.
var allModes = []Mode{ModeECC, ModePQC, ModeHybrid}

// The keys are generated once, since key generation is the slow part.
var (
	keysOnce sync.Once
	testPQ   *pqsig.Signer
	otherPQ  *pqsig.Signer
)

// testECC and otherECC are fixed ECC private scalars.
var (
	testECC  = [32]byte{31: 1}
	otherECC = [32]byte{0: 0x42, 31: 7}
)

// pqKeys returns two pq_funding_keys of depth testDepth from fixed seeds.
func pqKeys(t testing.TB) (*pqsig.Signer, *pqsig.Signer) {
	keysOnce.Do(func() {
		var err error
		testPQ, err = pqsig.GenerateKey(
			bytes.Repeat([]byte{1}, pqsig.SeedSize), testDepth,
		)
		if err != nil {
			panic(err)
		}
		otherPQ, err = pqsig.GenerateKey(
			bytes.Repeat([]byte{2}, pqsig.SeedSize), testDepth,
		)
		if err != nil {
			panic(err)
		}
	})

	return testPQ, otherPQ
}

// pair returns a signer for mode and a verifier for its public key.
func pair(t testing.TB, mode Mode, stateless bool) (Signer, Verifier) {
	pq, _ := pqKeys(t)

	s, err := NewSigner(mode, SignerKeys{
		ECC: testECC, PQC: pq, AllowStateless: stateless,
	})
	require.NoError(t, err)

	v, err := NewVerifier(mode, VerifierKeys{
		PublicKey:      s.PublicKey(),
		Depth:          testDepth,
		AllowStateless: stateless,
	})
	require.NoError(t, err)

	return s, v
}

// sign signs or fails the test.
func sign(t testing.TB, s Signer, height uint64, digest [32]byte) []byte {
	sig, err := s.Sign(height, digest)
	require.NoError(t, err)

	return sig
}

// digestOf returns a digest made from b.
func digestOf(b byte) [32]byte {
	var d [32]byte
	for i := range d {
		d[i] = b + byte(i)
	}

	return d
}

// TestRoundTrip checks that every mode verifies its own signature at the first,
// a middle and the last leaf, and that the signer and verifier report the
// mode they were built for.
func TestRoundTrip(t *testing.T) {
	for _, mode := range allModes {
		t.Run(mode.String(), func(t *testing.T) {
			s, v := pair(t, mode, false)
			require.Equal(t, mode, s.Mode())
			require.Equal(t, mode, v.Mode())

			for _, h := range []uint64{0, 7, 1<<testDepth - 1} {
				d := digestOf(byte(h))
				sig := sign(t, s, h, d)
				require.NoError(t, v.Verify(h, d, sig))
			}
		})
	}
}

// TestPublicKeySize checks each mode's public key length, which NewVerifier
// relies on to split a hybrid key.
func TestPublicKeySize(t *testing.T) {
	want := map[Mode]int{
		ModeECC:    32,
		ModePQC:    pqsig.PublicKeySize,
		ModeHybrid: 32 + pqsig.PublicKeySize,
	}
	for _, mode := range allModes {
		s, _ := pair(t, mode, false)
		require.Len(t, s.PublicKey(), want[mode], mode.String())
	}
}

// TestDeterministic checks that signing the same (keys, height, digest) twice,
// and with a second signer built from the same keys, gives the same bytes in
// every mode, so a retransmission is byte for byte the original.
func TestDeterministic(t *testing.T) {
	for _, mode := range allModes {
		t.Run(mode.String(), func(t *testing.T) {
			s, _ := pair(t, mode, false)
			s2, _ := pair(t, mode, false)
			d := digestOf(9)

			first := sign(t, s, 5, d)
			require.Equal(t, first, sign(t, s, 5, d))
			require.Equal(t, first, sign(t, s2, 5, d))
		})
	}

	// TestStateless checks that the stateless path is deterministic.
}

// TestHeightBinding checks that a signature for height n fails at height m in
// every mode. For ModeECC this is the tagged message's height alone, since the
// ECC half has no leaf index.
func TestHeightBinding(t *testing.T) {
	for _, mode := range allModes {
		t.Run(mode.String(), func(t *testing.T) {
			s, v := pair(t, mode, false)
			d := digestOf(1)
			sig := sign(t, s, 3, d)

			for _, m := range []uint64{0, 2, 4, 15, 16, 1 << 40} {
				require.Error(t, v.Verify(m, d, sig), "height %d", m)
			}
		})
	}
}

// TestDigestBinding checks that a signature fails over another digest.
func TestDigestBinding(t *testing.T) {
	for _, mode := range allModes {
		t.Run(mode.String(), func(t *testing.T) {
			s, v := pair(t, mode, false)
			sig := sign(t, s, 3, digestOf(1))
			require.Error(t, v.Verify(3, digestOf(2), sig))
		})
	}
}

// TestWrongKey checks that a signature fails under another node's keys.
func TestWrongKey(t *testing.T) {
	_, other := pqKeys(t)
	for _, mode := range allModes {
		t.Run(mode.String(), func(t *testing.T) {
			s, _ := pair(t, mode, false)
			o, err := NewSigner(mode, SignerKeys{
				ECC: otherECC, PQC: other,
			})
			require.NoError(t, err)
			v, err := NewVerifier(mode, VerifierKeys{
				PublicKey: o.PublicKey(), Depth: testDepth,
			})
			require.NoError(t, err)

			d := digestOf(4)
			require.Error(t, v.Verify(2, d, sign(t, s, 2, d)))
		})
	}
}

// TestHybridDowngrade checks that the hybrid verifier rejects a signature that
// carries only one half, whether as that half's own mode encodes it or in the
// hybrid encoding with the other half empty.
func TestHybridDowngrade(t *testing.T) {
	eccS, eccV := pair(t, ModeECC, false)
	pqcS, pqcV := pair(t, ModePQC, false)
	hybS, hybV := pair(t, ModeHybrid, false)

	const h = 6
	d := digestOf(6)
	eccSig := sign(t, eccS, h, d)
	pqcSig := sign(t, pqcS, h, d)
	hybECC, hybPQC, err := decodeHybrid(sign(t, hybS, h, d))
	require.NoError(t, err)

	// Each half alone, as its own mode encodes it, does not parse as a
	// hybrid signature.
	require.ErrorIs(t, hybV.Verify(h, d, eccSig), ErrMalformed)
	require.ErrorIs(t, hybV.Verify(h, d, pqcSig), ErrMalformed)

	// Each half alone, in the hybrid encoding with the other half empty,
	// parses but does not verify.
	require.Error(t, hybV.Verify(h, d, encodeHybrid(hybECC, nil)))
	require.Error(t, hybV.Verify(h, d, encodeHybrid(nil, hybPQC)))

	// The control: the hybrid halves re-encoded verify.
	require.NoError(t, hybV.Verify(h, d, encodeHybrid(hybECC, hybPQC)))

	// The single-mode signatures verify in their own modes.
	require.NoError(t, eccV.Verify(h, d, eccSig))
	require.NoError(t, pqcV.Verify(h, d, pqcSig))
}

// TestHalvesStandAlone checks that the mode is not signed, so each half of a
// hybrid signature stands alone: the ECC half verifies under a ModeECC
// verifier and the PQC half under a ModePQC verifier with the same keys, and
// a hybrid encoding of a ModeECC and a ModePQC signature of the same keys,
// height and digest verifies under a ModeHybrid verifier.
func TestHalvesStandAlone(t *testing.T) {
	eccS, eccV := pair(t, ModeECC, false)
	pqcS, pqcV := pair(t, ModePQC, false)
	hybS, hybV := pair(t, ModeHybrid, false)

	const h = 6
	d := digestOf(6)
	hybECC, hybPQC, err := decodeHybrid(sign(t, hybS, h, d))
	require.NoError(t, err)

	require.NoError(t, eccV.Verify(h, d, hybECC))
	require.NoError(t, pqcV.Verify(h, d, hybPQC))

	glued := encodeHybrid(sign(t, eccS, h, d), sign(t, pqcS, h, d))
	require.NoError(t, hybV.Verify(h, d, glued))
}

// TestPQCHalfSameAcrossModes checks that leaf height signs the same bytes in
// ModePQC and ModeHybrid for the same key, height and digest, so a channel
// that changes mode never makes a leaf sign two messages. The ECC half is the
// same across modes too.
func TestPQCHalfSameAcrossModes(t *testing.T) {
	eccS, _ := pair(t, ModeECC, false)
	pqcS, _ := pair(t, ModePQC, false)
	hybS, _ := pair(t, ModeHybrid, false)

	for _, h := range []uint64{0, 9, 1<<testDepth - 1} {
		d := digestOf(byte(h))
		hybECC, hybPQC, err := decodeHybrid(sign(t, hybS, h, d))
		require.NoError(t, err)

		require.Equal(t, sign(t, pqcS, h, d), hybPQC, "height %d", h)
		require.Equal(t, sign(t, eccS, h, d), hybECC, "height %d", h)
	}
}

// TestSingleModeRejectsHybrid checks that the ECC and PQC verifiers reject a
// hybrid-encoded signature as bytes rather than reading the half they
// understand out of it.
func TestSingleModeRejectsHybrid(t *testing.T) {
	_, eccV := pair(t, ModeECC, false)
	_, pqcV := pair(t, ModePQC, false)
	hybS, _ := pair(t, ModeHybrid, false)

	const h = 2
	d := digestOf(2)
	hyb := sign(t, hybS, h, d)

	require.ErrorIs(t, eccV.Verify(h, d, hyb), ErrInvalidSignature)
	require.Error(t, pqcV.Verify(h, d, hyb))
}

// TestHybridBothHalves checks that the hybrid verifier rejects a signature
// whose ECC half or whose PQC half is corrupted while the other is intact.
func TestHybridBothHalves(t *testing.T) {
	s, v := pair(t, ModeHybrid, false)
	const h = 4
	d := digestOf(4)
	ecc, pqc, err := decodeHybrid(sign(t, s, h, d))
	require.NoError(t, err)

	badECC := bytes.Clone(ecc)
	badECC[40] ^= 1
	require.ErrorIs(
		t, v.Verify(h, d, encodeHybrid(badECC, pqc)),
		ErrInvalidSignature,
	)

	badPQC := bytes.Clone(pqc)
	badPQC[len(badPQC)-1] ^= 1
	require.ErrorIs(
		t, v.Verify(h, d, encodeHybrid(ecc, badPQC)),
		pqsig.ErrInvalidSignature,
	)
}

// TestHybridEncoding checks that every truncation of a hybrid signature, a
// padded one, and ones whose length prefixes disagree with their contents are
// rejected as malformed.
func TestHybridEncoding(t *testing.T) {
	s, v := pair(t, ModeHybrid, false)
	const h = 1
	d := digestOf(1)
	sig := sign(t, s, h, d)
	ecc, pqc, err := decodeHybrid(sig)
	require.NoError(t, err)
	require.Len(t, ecc, 64)
	require.Equal(t, sig, encodeHybrid(ecc, pqc))

	for n := 0; n < len(sig); n++ {
		require.ErrorIs(t, v.Verify(h, d, sig[:n]), ErrMalformed,
			"truncated to %d", n)
	}

	padded := append(bytes.Clone(sig), 0)
	require.ErrorIs(t, v.Verify(h, d, padded), ErrMalformed)

	// An ECC length one too long swallows the PQC prefix's first byte.
	longECC := bytes.Clone(sig)
	longECC[1]++
	require.ErrorIs(t, v.Verify(h, d, longECC), ErrMalformed)

	// A PQC length one too short leaves a trailing byte.
	shortPQC := bytes.Clone(sig)
	shortPQC[lenSize+len(ecc)+1]--
	require.ErrorIs(t, v.Verify(h, d, shortPQC), ErrMalformed)
}

// TestPQCPadding records that a PQC-mode signature with a byte appended or
// removed is rejected. That check is pqsig's and the library's, not this
// package's.
func TestPQCPadding(t *testing.T) {
	s, v := pair(t, ModePQC, false)
	d := digestOf(8)
	sig := sign(t, s, 8, d)

	require.Error(t, v.Verify(8, d, append(bytes.Clone(sig), 0)))
	require.Error(t, v.Verify(8, d, sig[:len(sig)-1]))
}

// TestStateless checks the caller's choice about stateless signatures: without
// it a height past the last leaf is an error, with it the signer signs
// statelessly, and only a verifier that allows them accepts the result. It
// also checks that a stateless signature is bound to its height and is
// deterministic. Stateless signing is slow under -race, so this one test
// makes all of the package's stateless signatures.
func TestStateless(t *testing.T) {
	const past = 1 << testDepth
	d := digestOf(5)

	for _, mode := range []Mode{ModePQC, ModeHybrid} {
		t.Run(mode.String(), func(t *testing.T) {
			s, _ := pair(t, mode, false)
			_, err := s.Sign(past, d)
			require.ErrorIs(t, err, pqsig.ErrHeightOutOfRange)

			s, v := pair(t, mode, true)
			sig := sign(t, s, past, d)
			require.NoError(t, v.Verify(past, d, sig))

			// It is deterministic: the hybrid signer's PQC half
			// signs statelessly again with the same bytes.
			if mode == ModeHybrid {
				require.Equal(t, sig, sign(t, s, past, d))
			}

			// A stateless signature has no leaf, so only the
			// tagged message ties it to its height.
			require.Error(t, v.Verify(past+1, d, sig))
			require.Error(t, v.Verify(3, d, sig))

			_, strict := pair(t, mode, false)
			require.ErrorIs(
				t, strict.Verify(past, d, sig),
				pqsig.ErrStatelessNotAllowed,
			)
		})
	}

	// ModeECC has no leaves, so every height signs.
	s, v := pair(t, ModeECC, false)
	require.NoError(t, v.Verify(past, d, sign(t, s, past, d)))
}

// TestNewSignerErrors checks that an unknown mode and unusable keys fail at
// construction.
func TestNewSignerErrors(t *testing.T) {
	pq, _ := pqKeys(t)

	for _, m := range []Mode{0, 4, 255} {
		_, err := NewSigner(m, SignerKeys{ECC: testECC, PQC: pq})
		require.ErrorIs(t, err, ErrUnknownMode, m.String())
	}

	// The secp256k1 group order n, which reduces to zero.
	order, _ := hex.DecodeString("fffffffffffffffffffffffffffffffe" +
		"baaedce6af48a03bbfd25e8cd0364141")
	badScalars := [][32]byte{
		{},
		[32]byte(order),
		[32]byte(bytes.Repeat([]byte{0xff}, 32)),
	}
	for _, mode := range []Mode{ModeECC, ModeHybrid} {
		for _, k := range badScalars {
			_, err := NewSigner(mode, SignerKeys{ECC: k, PQC: pq})
			require.ErrorIs(t, err, ErrBadKey, mode.String())
		}
	}

	for _, mode := range []Mode{ModePQC, ModeHybrid} {
		_, err := NewSigner(mode, SignerKeys{ECC: testECC})
		require.ErrorIs(t, err, ErrBadKey, mode.String())
	}

	// n - 1 is the largest valid scalar.
	top := [32]byte(order)
	top[31]--
	_, err := NewSigner(ModeECC, SignerKeys{ECC: top})
	require.NoError(t, err)
}

// TestNewVerifierErrors checks that an unknown mode, a public key of the wrong
// length or encoding, and a bad depth fail at construction.
func TestNewVerifierErrors(t *testing.T) {
	good := map[Mode][]byte{}
	for _, mode := range allModes {
		s, _ := pair(t, mode, false)
		good[mode] = s.PublicKey()
	}

	for _, m := range []Mode{0, 4, 255} {
		_, err := NewVerifier(m, VerifierKeys{
			PublicKey: good[ModeHybrid], Depth: testDepth,
		})
		require.ErrorIs(t, err, ErrUnknownMode)
	}

	// Each mode rejects a key one byte short, one byte long, and the key
	// of every other mode.
	for _, mode := range allModes {
		pub := good[mode]
		bad := [][]byte{
			pub[:len(pub)-1], append(bytes.Clone(pub), 0), nil,
		}
		for _, other := range allModes {
			if other != mode {
				bad = append(bad, good[other])
			}
		}
		for _, b := range bad {
			_, err := NewVerifier(mode, VerifierKeys{
				PublicKey: b, Depth: testDepth,
			})
			require.ErrorIs(t, err, ErrBadKey,
				"%v key of %d bytes", mode, len(b))
		}
	}

	// An x coordinate at or above the field prime is not a key, in ModeECC
	// and as the ECC half of a hybrid key.
	notOnCurve := bytes.Repeat([]byte{0xff}, 32)
	_, err := NewVerifier(ModeECC, VerifierKeys{PublicKey: notOnCurve})
	require.ErrorIs(t, err, ErrBadKey)
	hyb := append(bytes.Clone(notOnCurve), good[ModePQC]...)
	_, err = NewVerifier(ModeHybrid, VerifierKeys{
		PublicKey: hyb, Depth: testDepth,
	})
	require.ErrorIs(t, err, ErrBadKey)

	for _, mode := range []Mode{ModePQC, ModeHybrid} {
		for _, depth := range []uint8{0, pqsig.MaxDepth + 1} {
			_, err := NewVerifier(mode, VerifierKeys{
				PublicKey: good[mode], Depth: depth,
			})
			require.ErrorIs(t, err, ErrBadKey)
			require.ErrorIs(t, err, pqsig.ErrBadDepth)
		}
	}
}

// TestModeString checks the mode names.
func TestModeString(t *testing.T) {
	require.Equal(t, "ecc", ModeECC.String())
	require.Equal(t, "pqc", ModePQC.String())
	require.Equal(t, "hybrid", ModeHybrid.String())
	require.Equal(t, "unknown(0)", Mode(0).String())
}

// TestMessageSeparation checks that the message each half signs differs by
// half, height and digest.
func TestMessageSeparation(t *testing.T) {
	base := message(halfECC, 1, digestOf(1))
	require.NotEqual(t, base, message(halfPQC, 1, digestOf(1)))
	require.NotEqual(t, base, message(halfECC, 2, digestOf(1)))
	require.NotEqual(t, base, message(halfECC, 1, digestOf(2)))
}

// TestRapidRoundTrip checks, for random modes, heights and digests, that a
// signature verifies at its own height and digest and nowhere else drawn, and
// that flipping any one bit of it makes it fail.
func TestRapidRoundTrip(t *testing.T) {
	signers := map[Mode]Signer{}
	verifiers := map[Mode]Verifier{}
	for _, mode := range allModes {
		signers[mode], verifiers[mode] = pair(t, mode, false)
	}

	rapid.Check(t, func(rt *rapid.T) {
		mode := rapid.SampledFrom(allModes).Draw(rt, "mode")
		h := rapid.Uint64Range(0, 1<<testDepth-1).Draw(rt, "height")
		d := [32]byte(rapid.SliceOfN(rapid.Byte(), 32, 32).
			Draw(rt, "digest"))
		s, v := signers[mode], verifiers[mode]

		sig, err := s.Sign(h, d)
		if err != nil {
			rt.Fatalf("sign: %v", err)
		}
		if err := v.Verify(h, d, sig); err != nil {
			rt.Fatalf("verify: %v", err)
		}

		h2 := rapid.Uint64().Draw(rt, "other height")
		if h2 != h && v.Verify(h2, d, sig) == nil {
			rt.Fatalf("verified at height %d, signed at %d", h2, h)
		}
		d2 := [32]byte(rapid.SliceOfN(rapid.Byte(), 32, 32).
			Draw(rt, "other digest"))
		if d2 != d && v.Verify(h, d2, sig) == nil {
			rt.Fatalf("verified over another digest")
		}

		i := rapid.IntRange(0, len(sig)-1).Draw(rt, "byte")
		bit := rapid.IntRange(0, 7).Draw(rt, "bit")
		bad := bytes.Clone(sig)
		bad[i] ^= 1 << bit
		if v.Verify(h, d, bad) == nil {
			rt.Fatalf("verified with byte %d bit %d flipped", i, bit)
		}
	})
}

// BenchmarkModes measures signing and verifying in each mode at the last leaf
// of trees of several depths. The signature size is reported as a metric.
func BenchmarkModes(b *testing.B) {
	for _, depth := range []uint8{4, 8, 10} {
		pq, err := pqsig.GenerateKey(
			bytes.Repeat([]byte{3}, pqsig.SeedSize), depth,
		)
		require.NoError(b, err)

		for _, mode := range allModes {
			s, err := NewSigner(mode, SignerKeys{ECC: testECC, PQC: pq})
			require.NoError(b, err)
			v, err := NewVerifier(mode, VerifierKeys{
				PublicKey: s.PublicKey(), Depth: depth,
			})
			require.NoError(b, err)

			h := pq.MaxHeight()
			d := digestOf(7)
			sig := sign(b, s, h, d)
			name := fmt.Sprintf("%s/depth=%d", mode, depth)

			b.Run(name+"/sign", func(b *testing.B) {
				for b.Loop() {
					_, _ = s.Sign(h, d)
				}
				b.ReportMetric(float64(len(sig)), "sigbytes")
			})
			b.Run(name+"/verify", func(b *testing.B) {
				for b.Loop() {
					_ = v.Verify(h, d, sig)
				}
				b.ReportMetric(float64(len(sig)), "sigbytes")
			})
		}
	}
}
