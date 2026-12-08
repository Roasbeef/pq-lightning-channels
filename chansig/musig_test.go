package chansig

import (
	"bytes"
	"testing"

	"github.com/btcsuite/btcd/btcec/v2"
	"github.com/btcsuite/btcd/btcec/v2/schnorr"
	"github.com/stretchr/testify/require"
	"pgregory.net/rapid"
)

// The MuSig2 tests use two nodes, alice and bob, and a third key that is in
// neither node's key set.
var (
	aliceKey = [32]byte{31: 3}
	bobKey   = [32]byte{0: 0x17, 31: 5}
	carolKey = [32]byte{0: 0x29, 31: 9}

	aliceSeed = [32]byte{0: 0xa1}
	bobSeed   = [32]byte{0: 0xb0}

	testRoot = bytes.Repeat([]byte{0x5c}, 32)
)

// pubOf returns the compressed public key of a private scalar.
func pubOf(priv [32]byte) []byte {
	k, _ := btcec.PrivKeyFromBytes(priv[:])

	return k.PubKey().SerializeCompressed()
}

// musigPair returns alice's and bob's MuSig2 halves for one channel, tweaked
// by root if it is not nil.
func musigPair(t testing.TB, root []byte) (*MuSig2, *MuSig2) {
	alice, err := NewMuSig2(MuSig2Config{
		LocalKey: aliceKey, RemoteKey: pubOf(bobKey),
		NonceSeed: aliceSeed, ScriptRoot: root,
	})
	require.NoError(t, err)

	bob, err := NewMuSig2(MuSig2Config{
		LocalKey: bobKey, RemoteKey: pubOf(aliceKey),
		NonceSeed: bobSeed, ScriptRoot: root,
	})
	require.NoError(t, err)

	return alice, bob
}

// signFor has signer sign owner's commitment at height over digest, using
// owner's verification nonce for that height.
func signFor(t require.TestingT, signer, owner *MuSig2, height uint64,
	digest [32]byte) []byte {

	sig, err := signer.SignRemote(
		height, digest, owner.VerificationNonce(height),
	)
	require.NoError(t, err)
	require.Len(t, sig, PartialSigWithNonceSize)

	return sig
}

// requireFinal checks that final is a BIP 340 signature of the ECC message at
// height over digest under the owner's aggregate key.
func requireFinal(t require.TestingT, owner *MuSig2, height uint64,
	digest [32]byte, final []byte) {

	require.Len(t, final, schnorr.SignatureSize)
	sig, err := schnorr.ParseSignature(final)
	require.NoError(t, err)
	pub, err := schnorr.ParsePubKey(owner.AggregateKey())
	require.NoError(t, err)

	msg := message(halfECC, height, digest)
	require.True(t, sig.Verify(msg[:], pub))
}

// TestMuSig2Sizes pins the sizes the README quotes.
func TestMuSig2Sizes(t *testing.T) {
	require.Equal(t, 33, MuSig2PubKeySize)
	require.Equal(t, 66, MuSig2NonceSize)
	require.Equal(t, 32, PartialSigSize)
	require.Equal(t, 98, PartialSigWithNonceSize)
	require.Equal(t, 32, AggregateKeySize)

	alice, _ := musigPair(t, nil)
	require.Len(t, alice.LocalPublicKey(), MuSig2PubKeySize)
	require.Len(t, alice.AggregateKey(), AggregateKeySize)
	require.Len(t, alice.InternalKey(), AggregateKeySize)
}

// TestMuSig2RoundTrip signs each node's commitment at several heights, checks
// the partial signature, completes it, and verifies the result under the
// aggregate key with schnorr.Verify, with and without a tweak.
func TestMuSig2RoundTrip(t *testing.T) {
	for _, root := range [][]byte{nil, testRoot} {
		alice, bob := musigPair(t, root)

		// Both nodes compute the same aggregate key, whatever their
		// order in the key set.
		require.Equal(t, alice.AggregateKey(), bob.AggregateKey())
		require.Equal(t, alice.InternalKey(), bob.InternalKey())

		for _, h := range []uint64{0, 1, 2, 7, 1 << 40} {
			digest := [32]byte{0: byte(h), 31: 0xd1}

			// Alice signs bob's commitment; bob completes it.
			sig := signFor(t, alice, bob, h, digest)
			require.NoError(t, bob.VerifyRemote(h, digest, sig))
			final, err := bob.Complete(h, digest, sig)
			require.NoError(t, err)
			requireFinal(t, bob, h, digest, final)

			// Completing the same partial signature again gives
			// the same bytes.
			again, err := bob.Complete(h, digest, sig)
			require.NoError(t, err)
			require.Equal(t, final, again)

			// And the other way round.
			sig = signFor(t, bob, alice, h, digest)
			final, err = alice.Complete(h, digest, sig)
			require.NoError(t, err)
			requireFinal(t, alice, h, digest, final)
		}
	}
}

// TestMuSig2Tweak checks that the script root tweaks the aggregate key and
// nothing else: the internal key is the untweaked aggregate key, and a
// signature completed under one tweak does not verify under the other key.
func TestMuSig2Tweak(t *testing.T) {
	plain, plainBob := musigPair(t, nil)
	tweaked, tweakedBob := musigPair(t, testRoot)

	require.Equal(t, plain.AggregateKey(), plain.InternalKey())
	require.Equal(t, plain.AggregateKey(), tweaked.InternalKey())
	require.NotEqual(t, tweaked.AggregateKey(), tweaked.InternalKey())

	digest := [32]byte{9}
	sig := signFor(t, tweaked, tweakedBob, 4, digest)

	// The untweaked owner cannot use a partial signature made for the
	// tweaked key.
	require.ErrorIs(
		t, plainBob.VerifyRemote(4, digest, sig), ErrInvalidSignature,
	)

	final, err := tweakedBob.Complete(4, digest, sig)
	require.NoError(t, err)
	s, err := schnorr.ParseSignature(final)
	require.NoError(t, err)
	pub, err := schnorr.ParsePubKey(plain.AggregateKey())
	require.NoError(t, err)
	msg := message(halfECC, 4, digest)
	require.False(t, s.Verify(msg[:], pub))
}

// TestMuSig2Binding checks that a partial signature fails under the wrong
// height, digest, verification nonce or signer key, both when verified and
// when completed.
func TestMuSig2Binding(t *testing.T) {
	alice, bob := musigPair(t, nil)
	const h = 5
	digest := [32]byte{1, 2, 3}
	sig := signFor(t, alice, bob, h, digest)
	require.NoError(t, bob.VerifyRemote(h, digest, sig))

	// Wrong height. The owner's verification nonce changes with the
	// height, and so does the message.
	for _, other := range []uint64{h - 1, h + 1, 0} {
		require.ErrorIs(
			t, bob.VerifyRemote(other, digest, sig),
			ErrInvalidSignature,
		)
	}

	// The wrong height with the right verification nonce: alice signs
	// with bob's nonce for h, but the message for h+1. Only the message
	// binding catches this.
	shifted, err := alice.SignRemote(h+1, digest, bob.VerificationNonce(h))
	require.NoError(t, err)
	require.ErrorIs(
		t, bob.VerifyRemote(h, digest, shifted), ErrInvalidSignature,
	)

	// Wrong digest.
	require.ErrorIs(
		t, bob.VerifyRemote(h, [32]byte{1, 2, 4}, sig),
		ErrInvalidSignature,
	)

	// Wrong verification nonce: alice signs with a nonce that is not
	// bob's for this height, here one from another seed.
	otherBob, err := NewMuSig2(MuSig2Config{
		LocalKey: bobKey, RemoteKey: pubOf(aliceKey),
		NonceSeed: [32]byte{0: 0xee},
	})
	require.NoError(t, err)
	wrongNonce, err := alice.SignRemote(
		h, digest, otherBob.VerificationNonce(h),
	)
	require.NoError(t, err)
	require.ErrorIs(
		t, bob.VerifyRemote(h, digest, wrongNonce),
		ErrInvalidSignature,
	)

	// Wrong signer key: the owner expects carol, not alice, as its peer.
	bobCarol, err := NewMuSig2(MuSig2Config{
		LocalKey: bobKey, RemoteKey: pubOf(carolKey),
		NonceSeed: bobSeed,
	})
	require.NoError(t, err)
	require.ErrorIs(
		t, bobCarol.VerifyRemote(h, digest, sig), ErrInvalidSignature,
	)

	// Wrong signer key within the right key set: bob's own partial
	// signature handed back to him is not the peer's.
	own, err := bob.SignRemote(h, digest, bob.VerificationNonce(h))
	require.NoError(t, err)
	require.ErrorIs(
		t, bob.VerifyRemote(h, digest, own), ErrInvalidSignature,
	)

	// Complete checks the partial signature before it signs.
	_, err = bob.Complete(h, [32]byte{1, 2, 4}, sig)
	require.ErrorIs(t, err, ErrInvalidSignature)
}

// TestMuSig2Malformed checks that a partial signature of the wrong length, an
// overflowing scalar, or a nonce that is not two points is rejected as bytes,
// and that a bad verification nonce is rejected at signing.
func TestMuSig2Malformed(t *testing.T) {
	alice, bob := musigPair(t, nil)
	const h = 2
	digest := [32]byte{7}
	sig := signFor(t, alice, bob, h, digest)

	for _, n := range []int{0, 64, PartialSigWithNonceSize - 1,
		PartialSigWithNonceSize + 1} {

		bad := make([]byte, n)
		copy(bad, sig)
		require.ErrorIs(
			t, bob.VerifyRemote(h, digest, bad), ErrBadPartialSig,
		)
		_, err := bob.Complete(h, digest, bad)
		require.ErrorIs(t, err, ErrBadPartialSig)
	}

	// The scalar is at least the group order.
	overflow := bytes.Clone(sig)
	copy(overflow[:PartialSigSize], bytes.Repeat([]byte{0xff}, 32))
	require.ErrorIs(
		t, bob.VerifyRemote(h, digest, overflow), ErrBadPartialSig,
	)

	// Each half of the signer's nonce made not a point.
	for _, off := range []int{PartialSigSize, PartialSigSize + 33} {
		bad := bytes.Clone(sig)
		bad[off] = 0x05
		require.ErrorIs(
			t, bob.VerifyRemote(h, digest, bad), ErrBadNonce,
		)
	}

	// Each half of the signer's nonce set to 33 zero bytes, which
	// musig2.AggregateNonces would read as the point at infinity.
	for _, off := range []int{PartialSigSize, PartialSigSize + 33} {
		bad := bytes.Clone(sig)
		copy(bad[off:off+33], make([]byte, 33))
		require.ErrorIs(
			t, bob.VerifyRemote(h, digest, bad), ErrBadNonce,
		)
	}

	// A verification nonce that is not two points is rejected at
	// signing, whether a half is zero or has a bad prefix.
	good := bob.VerificationNonce(h)
	for _, off := range []int{0, 33} {
		zero := good
		copy(zero[off:off+33], make([]byte, 33))
		_, err := alice.SignRemote(h, digest, zero)
		require.ErrorIs(t, err, ErrBadNonce)

		prefix := good
		prefix[off] = 0x05
		_, err = alice.SignRemote(h, digest, prefix)
		require.ErrorIs(t, err, ErrBadNonce)
	}
}

// TestMuSig2VerificationNonce checks that the verification nonce for a height
// is the same after a restart, rebuilt from the seed, and that it differs
// across heights and seeds.
func TestMuSig2VerificationNonce(t *testing.T) {
	_, bob := musigPair(t, nil)
	_, restarted := musigPair(t, nil)
	otherSeed, err := NewMuSig2(MuSig2Config{
		LocalKey: bobKey, RemoteKey: pubOf(aliceKey),
		NonceSeed: [32]byte{0: 0xee},
	})
	require.NoError(t, err)

	seen := make(map[[MuSig2NonceSize]byte]uint64)
	for h := uint64(0); h < 64; h++ {
		n := bob.VerificationNonce(h)
		require.Equal(t, n, restarted.VerificationNonce(h))
		require.NotEqual(t, n, otherSeed.VerificationNonce(h))

		prev, dup := seen[n]
		require.False(t, dup, "heights %d and %d share a nonce", prev, h)
		seen[n] = h
	}

	// A partial signature made before the restart verifies and
	// completes after it.
	alice, _ := musigPair(t, nil)
	sig := signFor(t, alice, bob, 3, [32]byte{3})
	final, err := restarted.Complete(3, [32]byte{3}, sig)
	require.NoError(t, err)
	requireFinal(t, restarted, 3, [32]byte{3}, final)
}

// TestMuSig2FreshSigningNonce checks that two signatures by the signer over
// the same height and digest use different signing nonces, and that both
// verify. This is why a retransmission must resend stored bytes rather than
// sign again.
func TestMuSig2FreshSigningNonce(t *testing.T) {
	alice, bob := musigPair(t, nil)
	digest := [32]byte{4, 4}

	a := signFor(t, alice, bob, 6, digest)
	b := signFor(t, alice, bob, 6, digest)
	require.NotEqual(t, a[PartialSigSize:], b[PartialSigSize:])
	require.NotEqual(t, a[:PartialSigSize], b[:PartialSigSize])

	require.NoError(t, bob.VerifyRemote(6, digest, a))
	require.NoError(t, bob.VerifyRemote(6, digest, b))
}

// TestNewMuSig2Errors checks every construction error.
func TestNewMuSig2Errors(t *testing.T) {
	good := MuSig2Config{
		LocalKey: aliceKey, RemoteKey: pubOf(bobKey),
		NonceSeed: aliceSeed,
	}
	_, err := NewMuSig2(good)
	require.NoError(t, err)

	order := btcec.S256().N.Bytes()
	var n [32]byte
	copy(n[:], order)

	badRemote := pubOf(bobKey)
	badRemote[0] = 0x05

	cases := []struct {
		name string
		mod  func(*MuSig2Config)
	}{
		{"zero key", func(c *MuSig2Config) { c.LocalKey = [32]byte{} }},
		{"key at order", func(c *MuSig2Config) { c.LocalKey = n }},
		{"x-only remote", func(c *MuSig2Config) {
			c.RemoteKey = c.RemoteKey[1:]
		}},
		{"nil remote", func(c *MuSig2Config) { c.RemoteKey = nil }},
		{"uncompressed remote", func(c *MuSig2Config) {
			k, _ := btcec.PrivKeyFromBytes(bobKey[:])
			c.RemoteKey = k.PubKey().SerializeUncompressed()
		}},
		{"remote not a point", func(c *MuSig2Config) {
			c.RemoteKey = badRemote
		}},
		{"short root", func(c *MuSig2Config) {
			c.ScriptRoot = make([]byte, 31)
		}},
		{"empty root", func(c *MuSig2Config) {
			c.ScriptRoot = []byte{}
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cfg := good
			tc.mod(&cfg)
			_, err := NewMuSig2(cfg)
			require.ErrorIs(t, err, ErrBadKey)
		})
	}
}

// TestRapidMuSig2 checks the round trip, the height and digest binding, and a
// one-bit flip anywhere in the partial signature with nonce, for random
// heights, digests and tweaks.
func TestRapidMuSig2(t *testing.T) {
	alice, bob := musigPair(t, nil)
	tAlice, tBob := musigPair(t, testRoot)

	rapid.Check(t, func(rt *rapid.T) {
		signer, owner := alice, bob
		if rapid.Bool().Draw(rt, "tweak") {
			signer, owner = tAlice, tBob
		}
		if rapid.Bool().Draw(rt, "swap") {
			signer, owner = owner, signer
		}
		h := rapid.Uint64().Draw(rt, "height")
		var digest [32]byte
		copy(digest[:], rapid.SliceOfN(rapid.Byte(), 32, 32).Draw(
			rt, "digest",
		))

		sig := signFor(rt, signer, owner, h, digest)
		final, err := owner.Complete(h, digest, sig)
		require.NoError(rt, err)
		requireFinal(rt, owner, h, digest, final)

		other := rapid.Uint64().Filter(func(x uint64) bool {
			return x != h
		}).Draw(rt, "other")
		require.Error(rt, owner.VerifyRemote(other, digest, sig))

		bit := rapid.IntRange(0, 255).Draw(rt, "digest bit")
		flipped := digest
		flipped[bit/8] ^= 1 << (bit % 8)
		require.Error(rt, owner.VerifyRemote(h, flipped, sig))

		pos := rapid.IntRange(0, len(sig)*8-1).Draw(rt, "sig bit")
		bad := bytes.Clone(sig)
		bad[pos/8] ^= 1 << (pos % 8)
		require.Error(rt, owner.VerifyRemote(h, digest, bad))
	})
}
