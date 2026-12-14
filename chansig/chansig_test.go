package chansig

import (
	"bytes"
	"crypto/sha256"
	"sync"
	"testing"

	"github.com/btcsuite/btcd/shrincs"
	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/schnorr"
	"github.com/roasbeef/pq-lightning-channels/pqsig"
	"github.com/stretchr/testify/require"
	"pgregory.net/rapid"
)

// testDepth is the SHRINCS tree depth the tests use: 16 leaves, heights 0 to
// 15, which keeps key generation and stateful signing cheap.
const testDepth = 4

// The SHRINCS keys are generated once, since key generation is the slow part.
var (
	keysOnce sync.Once
	pqA, pqB *pqsig.Signer
)

// pqKeys returns the two nodes' pq_funding_keys of depth testDepth from fixed
// seeds.
func pqKeys() (*pqsig.Signer, *pqsig.Signer) {
	keysOnce.Do(func() {
		var err error
		pqA, err = pqsig.GenerateKey(
			bytes.Repeat([]byte{1}, pqsig.SeedSize), testDepth,
		)
		if err != nil {
			panic(err)
		}
		pqB, err = pqsig.GenerateKey(
			bytes.Repeat([]byte{2}, pqsig.SeedSize), testDepth,
		)
		if err != nil {
			panic(err)
		}
	})

	return pqA, pqB
}

// Fixed P-521 funding private keys and nonce seeds of the two nodes.
var (
	keyA  = [PrivateKeySize]byte{65: 1}
	keyB  = [PrivateKeySize]byte{1: 0x42, 65: 7}
	seedA = [NonceSeedSize]byte{0: 0xa}
	seedB = [NonceSeedSize]byte{0: 0xb}
)

// pubOf returns the compressed public key of a private key.
func pubOf(t testing.TB, key [PrivateKeySize]byte) [FundingKeySize]byte {
	t.Helper()

	k, err := p521.ParsePrivateKey(key[:])
	require.NoError(t, err)

	return [FundingKeySize]byte(k.PubKey().SerializeCompressed())
}

// node builds a Node or fails the test. Its peer's SHRINCS key is the other
// test key, whichever pq is.
func node(t testing.TB, key [PrivateKeySize]byte, seed [NonceSeedSize]byte,
	pq *pqsig.Signer, stateless bool, peerKey [PrivateKeySize]byte,
	peerStateless bool) *Node {

	t.Helper()

	pa, pb := pqKeys()
	other := pa
	if pq == pa {
		other = pb
	}
	n, err := New(NodeKeys{
		FundingKey: key, NonceSeed: seed, PQFundingKey: pq,
		AllowStateless: stateless,
	}, PeerKeys{
		FundingKey: pubOf(t, peerKey), PQFundingKey: other.PublicKey(),
		Depth: testDepth, AllowStateless: peerStateless,
	})
	require.NoError(t, err)

	return n
}

// pair returns node A, which signs B's commitments, and node B, which checks
// them, with the given stateless settings: A's for signing, B's for
// accepting.
func pair(t testing.TB, signStateless, verifyStateless bool) (*Node, *Node) {
	t.Helper()

	pa, pb := pqKeys()
	a := node(t, keyA, seedA, pa, signStateless, keyB, false)
	b := node(t, keyB, seedB, pb, false, keyA, verifyStateless)

	return a, b
}

// msgsOf returns two distinct messages derived from s.
func msgsOf(s string) Messages {
	return Messages{
		FundingECC:    sha256.Sum256([]byte("ecc " + s)),
		FundingHybrid: sha256.Sum256([]byte("hybrid " + s)),
	}
}

// signFor has a sign B's commitment height over m, or fails the test.
func signFor(t require.TestingT, a, b *Node, height uint64,
	m Messages) Signature {

	sig, err := a.Sign(height, m, b.VerificationNonces(height))
	require.NoError(t, err)

	return sig
}

// statefulSize is the size of a stateful SHRINCS signature at depth d, the
// formula pqsig's TestSignatureSize checks.
func statefulSize(d int) int {
	return 1 + 16 + (d+7)/8 + 2 + 32*16 + 16*d
}

// TestRoundTrip checks that a signature verifies for its height and
// messages, survives the flat encoding, and has the sizes of the spec.
func TestRoundTrip(t *testing.T) {
	t.Parallel()

	a, b := pair(t, false, false)
	for _, h := range []uint64{0, 1, 7, 1<<testDepth - 1} {
		m := msgsOf("round trip")
		sig := signFor(t, a, b, h, m)
		require.NoError(t, b.Verify(h, m, sig), "height %d", h)

		require.Len(t, sig.ECC, 200)
		require.Len(t, sig.Hybrid, 200)
		require.Len(t, sig.PQ, statefulSize(testDepth))
		require.False(t, pqsig.IsStateless(sig.PQ))

		flat := sig.Bytes()
		require.Len(t, flat, 400+statefulSize(testDepth))
		back, err := ParseSignature(flat)
		require.NoError(t, err)
		require.Equal(t, sig, back)
		require.NoError(t, b.Verify(h, m, back))
	}
}

// TestAggregateKey checks that both nodes compute the same P_agg, and that
// it does not depend on which node is which.
func TestAggregateKey(t *testing.T) {
	t.Parallel()

	a, b := pair(t, false, false)
	require.Equal(t, a.AggregateKey(), b.AggregateKey())
	require.NotEqual(t, a.FundingKey(), b.FundingKey())
	require.Len(t, a.AggregateKey(), 66)
	require.Len(t, a.FundingKey(), 67)
}

// TestComplete checks that the completed signatures verify under P_agg with
// schnorr, each for its own leaf's message only, and that completing again
// gives the same bytes.
func TestComplete(t *testing.T) {
	t.Parallel()

	a, b := pair(t, false, false)
	m := msgsOf("complete")
	sig := signFor(t, a, b, 3, m)

	c, err := b.Complete(3, m, sig)
	require.NoError(t, err)

	again, err := b.Complete(3, m, sig)
	require.NoError(t, err)
	require.Equal(t, c, again)

	agg := b.AggregateKey()
	requireSchnorr(t, agg, m.FundingECC, c.ECC, true)
	requireSchnorr(t, agg, m.FundingHybrid, c.Hybrid, true)
	requireSchnorr(t, agg, m.FundingHybrid, c.ECC, false)
	requireSchnorr(t, agg, m.FundingECC, c.Hybrid, false)
}

// TestDeterministic checks that Sign is a pure function of its inputs, and
// that a different message or peer nonce gives a different signing nonce.
func TestDeterministic(t *testing.T) {
	t.Parallel()

	a, b := pair(t, false, false)
	m := msgsOf("det")
	one := signFor(t, a, b, 5, m)
	two := signFor(t, a, b, 5, m)
	require.Equal(t, one.Bytes(), two.Bytes())

	// A fresh node with the same keys, as after a restart, signs the
	// same bytes and sends the same verification nonces.
	a2, b2 := pair(t, false, false)
	require.Equal(t, one.Bytes(), signFor(t, a2, b2, 5, m).Bytes())
	require.Equal(t, b.VerificationNonces(5), b2.VerificationNonces(5))

	nonceOf := func(p PartialSigWithNonce) []byte {
		return p[PartialSigSize:]
	}

	// Another message for one leaf changes that leaf's signing nonce.
	m2 := m
	m2.FundingECC[0] ^= 1
	other := signFor(t, a, b, 5, m2)
	require.NotEqual(t, nonceOf(one.ECC), nonceOf(other.ECC))
	require.Equal(t, one.Hybrid, other.Hybrid)

	m3 := m
	m3.FundingHybrid[0] ^= 1
	other = signFor(t, a, b, 5, m3)
	require.Equal(t, one.ECC, other.ECC)
	require.NotEqual(t, nonceOf(one.Hybrid), nonceOf(other.Hybrid))

	// Another peer nonce changes the signing nonce.
	peer := b.VerificationNonces(5)
	peer.ECC = b.VerificationNonces(6).ECC
	other, err := a.Sign(5, m, peer)
	require.NoError(t, err)
	require.NotEqual(t, nonceOf(one.ECC), nonceOf(other.ECC))
	require.Equal(t, one.Hybrid, other.Hybrid)

	peer = b.VerificationNonces(5)
	peer.Hybrid = b.VerificationNonces(6).Hybrid
	other, err = a.Sign(5, m, peer)
	require.NoError(t, err)
	require.Equal(t, one.ECC, other.ECC)
	require.NotEqual(t, nonceOf(one.Hybrid), nonceOf(other.Hybrid))
}

// TestVerificationNonces checks that a node's verification nonces differ by
// height, by leaf and by seed.
func TestVerificationNonces(t *testing.T) {
	t.Parallel()

	_, b := pair(t, false, false)
	n5, n6 := b.VerificationNonces(5), b.VerificationNonces(6)
	require.NotEqual(t, n5.ECC, n6.ECC)
	require.NotEqual(t, n5.Hybrid, n6.Hybrid)
	require.NotEqual(t, n5.ECC, n5.Hybrid)

	_, pb := pqKeys()
	other := node(t, keyB, [NonceSeedSize]byte{0: 0xc}, pb, false, keyA,
		false)
	require.NotEqual(t, n5.ECC, other.VerificationNonces(5).ECC)
	require.NotEqual(t, n5.Hybrid, other.VerificationNonces(5).Hybrid)
}

// TestTamper checks that a change to any part of a signature fails Verify.
func TestTamper(t *testing.T) {
	t.Parallel()

	a, b := pair(t, false, false)
	m := msgsOf("tamper")
	sig := signFor(t, a, b, 2, m)

	cases := map[string]func(s *Signature){
		"ecc scalar": func(s *Signature) { s.ECC[65] ^= 1 },
		"ecc nonce": func(s *Signature) {
			s.ECC = withNonce(s.ECC, b.VerificationNonces(9).ECC)
		},
		"hybrid scalar": func(s *Signature) { s.Hybrid[65] ^= 1 },
		"hybrid nonce": func(s *Signature) {
			s.Hybrid = withNonce(
				s.Hybrid, b.VerificationNonces(9).Hybrid,
			)
		},
		"pq":      func(s *Signature) { s.PQ[len(s.PQ)-1] ^= 1 },
		"swapped": func(s *Signature) { s.ECC, s.Hybrid = s.Hybrid, s.ECC },
	}
	for name, mutate := range cases {
		bad := sig
		bad.PQ = bytes.Clone(sig.PQ)
		mutate(&bad)
		require.Error(t, b.Verify(2, m, bad), name)
	}
	require.NoError(t, b.Verify(2, m, sig))
}

// withNonce returns p with its nonce replaced.
func withNonce(p PartialSigWithNonce,
	nonce [NonceSize]byte) PartialSigWithNonce {

	copy(p[PartialSigSize:], nonce[:])
	return p
}

// TestBinding checks that a signature verifies at its own height and with
// its own messages only, and only for the node it was made for.
func TestBinding(t *testing.T) {
	t.Parallel()

	a, b := pair(t, false, false)
	m := msgsOf("binding")
	sig := signFor(t, a, b, 4, m)

	for _, h := range []uint64{3, 5, 0, 15} {
		require.Error(t, b.Verify(h, m, sig), "height %d", h)
	}

	swapped := Messages{FundingECC: m.FundingHybrid,
		FundingHybrid: m.FundingECC}
	require.Error(t, b.Verify(4, swapped, sig))

	eccOnly := m
	eccOnly.FundingECC[31] ^= 1
	require.ErrorIs(t, b.Verify(4, eccOnly, sig), ErrInvalidSignature)

	// Only the hybrid message changed: the SHRINCS check fails first.
	hybOnly := m
	hybOnly.FundingHybrid[31] ^= 1
	require.ErrorIs(t, b.Verify(4, hybOnly, sig), pqsig.ErrInvalidSignature)

	// With the SHRINCS part re-signed, the hybrid partial signature
	// alone still fails.
	pa, _ := pqKeys()
	fixed := sig
	var err error
	fixed.PQ, err = pa.Sign(4, hybOnly.FundingHybrid)
	require.NoError(t, err)
	require.ErrorIs(t, b.Verify(4, hybOnly, fixed), ErrInvalidSignature)

	// A node does not accept its own signature as the peer's.
	require.Error(t, a.Verify(4, m, sig))

	// A signature made with the wrong verification nonces fails.
	wrong, err := a.Sign(4, m, b.VerificationNonces(5))
	require.NoError(t, err)
	require.ErrorIs(t, b.Verify(4, m, wrong), ErrInvalidSignature)
}

// TestHostileNonces checks the nonces a peer can choose: a signer refuses a
// peer nonce that is not two points, and an owner refuses a partial signature
// whose nonce repeats its own verification nonce or cancels it.
func TestHostileNonces(t *testing.T) {
	t.Parallel()

	a, b := pair(t, false, false)
	m := msgsOf("hostile")

	for _, hyb := range []bool{false, true} {
		peer := b.VerificationNonces(1)
		if hyb {
			peer.Hybrid[0] = 0x07
		} else {
			peer.ECC[67] = 0x07
		}
		_, err := a.Sign(1, m, peer)
		require.ErrorIs(t, err, ErrBadNonce)
	}

	sig := signFor(t, a, b, 1, m)
	own := b.VerificationNonces(1)
	negated := own
	negated.ECC[0] ^= 1
	negated.ECC[67] ^= 1
	negated.Hybrid[0] ^= 1
	negated.Hybrid[67] ^= 1

	cases := map[string]Signature{
		"ecc repeats":    {ECC: withNonce(sig.ECC, own.ECC)},
		"ecc cancels":    {ECC: withNonce(sig.ECC, negated.ECC)},
		"hybrid repeats": {Hybrid: withNonce(sig.Hybrid, own.Hybrid)},
		"hybrid cancels": {Hybrid: withNonce(sig.Hybrid, negated.Hybrid)},
	}
	for name, c := range cases {
		bad := sig
		if c.ECC != (PartialSigWithNonce{}) {
			bad.ECC = c.ECC
		}
		if c.Hybrid != (PartialSigWithNonce{}) {
			bad.Hybrid = c.Hybrid
		}
		require.ErrorIs(t, b.Verify(1, m, bad), ErrInvalidSignature, name)
	}
}

// TestParseSignature checks every rejection of the flat encoding's parser,
// and that Verify makes the same checks on a Signature built by hand.
func TestParseSignature(t *testing.T) {
	t.Parallel()

	a, b := pair(t, false, false)
	m := msgsOf("parse")
	sig := signFor(t, a, b, 0, m)
	flat := sig.Bytes()

	for _, n := range []int{0, 199, 200, 399, 400, 400 + 547} {
		_, err := ParseSignature(flat[:min(n, len(flat))])
		require.ErrorIs(t, err, ErrMalformed, "%d bytes", n)
	}

	// Each partial signature's scalar and each half of its nonce.
	for _, off := range []int{0, 200} {
		highScalar := bytes.Clone(flat)
		copy(highScalar[off:off+66], bytes.Repeat([]byte{0xff}, 66))

		badFirst := bytes.Clone(flat)
		badFirst[off+66] = 0x05

		badSecond := bytes.Clone(flat)
		badSecond[off+66+67] = 0x05

		for _, bad := range [][]byte{highScalar, badFirst, badSecond} {
			_, err := ParseSignature(bad)
			require.ErrorIs(t, err, ErrMalformed, "offset %d", off)

			// Verify, given the same parts by hand, rejects them
			// too.
			hand := Signature{
				ECC:    PartialSigWithNonce(bad[:200]),
				Hybrid: PartialSigWithNonce(bad[200:400]),
				PQ:     bad[400:],
			}
			require.ErrorIs(t, b.Verify(0, m, hand), ErrMalformed)
		}
	}

	// The SHRINCS part's length: the bounds of the stateful range and
	// the stateless size are accepted, their neighbours are not.
	head := flat[:400]
	for n, ok := range map[int]bool{
		shrincs.StatefulSignatureSizeMin - 1: false,
		shrincs.StatefulSignatureSizeMin:     true,
		shrincs.StatefulSignatureSizeMax:     true,
		shrincs.StatefulSignatureSizeMax + 1: false,
		shrincs.StatelessSignatureSize - 1:   false,
		shrincs.StatelessSignatureSize:       true,
		shrincs.StatelessSignatureSize + 1:   false,
	} {
		b := append(bytes.Clone(head), make([]byte, n)...)
		_, err := ParseSignature(b)
		if ok {
			require.NoError(t, err, "%d bytes", n)
		} else {
			require.ErrorIs(t, err, ErrMalformed, "%d bytes", n)
		}
	}
	require.Equal(t, 548, shrincs.StatefulSignatureSizeMin)
	require.Equal(t, 4619, shrincs.StatefulSignatureSizeMax)
	require.Equal(t, 5777, shrincs.StatelessSignatureSize)
}

// TestStateless checks the stateless opt-in on both sides past the last
// leaf.
func TestStateless(t *testing.T) {
	t.Parallel()

	const past = 1 << testDepth
	m := msgsOf("stateless")

	// Without the opt-in the signer refuses past the last leaf.
	a, b := pair(t, false, true)
	_, err := a.Sign(past, m, b.VerificationNonces(past))
	require.ErrorIs(t, err, pqsig.ErrHeightOutOfRange)

	// With it, the SHRINCS part is stateless and a verifier that allows
	// it accepts.
	a, b = pair(t, true, true)
	sig := signFor(t, a, b, past, m)
	require.True(t, pqsig.IsStateless(sig.PQ))
	require.Len(t, sig.PQ, shrincs.StatelessSignatureSize)
	require.NoError(t, b.Verify(past, m, sig))
	require.Error(t, b.Verify(past+1, m, sig))
	back, err := ParseSignature(sig.Bytes())
	require.NoError(t, err)
	require.NoError(t, b.Verify(past, m, back))

	// Below the end the signer stays stateful even with the opt-in.
	require.False(t, pqsig.IsStateless(signFor(t, a, b, past-1, m).PQ))

	// A verifier that does not allow it refuses.
	_, strict := pair(t, true, false)
	require.ErrorIs(t, strict.Verify(past, m, sig),
		pqsig.ErrStatelessNotAllowed)
}

// TestNewErrors checks every key New refuses.
func TestNewErrors(t *testing.T) {
	t.Parallel()

	pa, pb := pqKeys()
	peerKey := pubOf(t, keyB)
	good := func() (NodeKeys, PeerKeys) {
		return NodeKeys{
			FundingKey: keyA, NonceSeed: seedA, PQFundingKey: pa,
		}, PeerKeys{
			FundingKey: peerKey, PQFundingKey: pb.PublicKey(),
			Depth: testDepth,
		}
	}
	_, err := New(good())
	require.NoError(t, err)

	// Each case names the error text New gives for it, so that a check
	// removed in New, whose input libp521 would refuse later with another
	// message, fails the test.
	cases := []struct {
		name   string
		want   string
		mutate func(*NodeKeys, *PeerKeys)
	}{
		{"zero funding key", "bad key: funding key",
			func(o *NodeKeys, _ *PeerKeys) {
				o.FundingKey = [PrivateKeySize]byte{}
			}},
		{"funding key out of range", "bad key: funding key",
			func(o *NodeKeys, _ *PeerKeys) {
				for i := range o.FundingKey {
					o.FundingKey[i] = 0xff
				}
			}},
		{"peer key not a point", "bad key: peer funding key",
			func(_ *NodeKeys, p *PeerKeys) {
				p.FundingKey[0] = 0x04
			}},
		{"peer key zero", "bad key: peer funding key",
			func(_ *NodeKeys, p *PeerKeys) {
				p.FundingKey = [FundingKeySize]byte{}
			}},
		{"peer key is own", "bad key: musig2 context",
			func(_ *NodeKeys, p *PeerKeys) {
				p.FundingKey = pubOf(t, keyA)
			}},
		{"zero nonce seed", "bad key: nonce seed is zero",
			func(o *NodeKeys, _ *PeerKeys) {
				o.NonceSeed = [NonceSeedSize]byte{}
			}},
		{"no pq_funding_key", "bad key: no pq_funding_key",
			func(o *NodeKeys, _ *PeerKeys) {
				o.PQFundingKey = nil
			}},
		{"depth zero", "bad key: pqsig: depth",
			func(_ *NodeKeys, p *PeerKeys) {
				p.Depth = 0
			}},
		{"depth too deep", "bad key: pqsig: depth",
			func(_ *NodeKeys, p *PeerKeys) {
				p.Depth = pqsig.MaxDepth + 1
			}},
	}
	for _, c := range cases {
		o, p := good()
		c.mutate(&o, &p)
		n, err := New(o, p)
		require.ErrorIs(t, err, ErrBadKey, c.name)
		require.ErrorContains(t, err, c.want, c.name)
		require.Nil(t, n, c.name)
	}
}

// TestLeafString checks the names the errors use.
func TestLeafString(t *testing.T) {
	t.Parallel()

	require.Equal(t, "funding_ecc", leafECC.String())
	require.Equal(t, "funding_hybrid", leafHybrid.String())
}

// TestRapidRoundTrip checks, for random heights and messages, the round
// trip, the binding to height and messages, and that one flipped bit anywhere
// in the flat encoding fails to parse or to verify. It runs on one
// goroutine, so it is skipped under the race detector, where its hundred
// rounds of P-521 signing take over a minute and the detector has nothing to
// find.
func TestRapidRoundTrip(t *testing.T) {
	t.Parallel()
	if raceEnabled {
		t.Skip("one goroutine; slow under the race detector")
	}

	a, b := pair(t, false, false)
	rapid.Check(t, func(rt *rapid.T) {
		h := rapid.Uint64Range(0, 1<<testDepth-1).Draw(rt, "height")
		var m Messages
		copy(m.FundingECC[:], rapid.SliceOfN(rapid.Byte(), 32, 32).
			Draw(rt, "ecc"))
		copy(m.FundingHybrid[:], rapid.SliceOfN(rapid.Byte(), 32, 32).
			Draw(rt, "hybrid"))

		sig := signFor(rt, a, b, h, m)
		require.NoError(rt, b.Verify(h, m, sig))
		require.Error(rt, b.Verify(h^1, m, sig))

		flat := sig.Bytes()
		bit := rapid.IntRange(0, 8*len(flat)-1).Draw(rt, "bit")
		flat[bit/8] ^= 1 << (bit % 8)
		back, err := ParseSignature(flat)
		if err == nil {
			require.Error(rt, b.Verify(h, m, back), "bit %d", bit)
		}
	})
}

// BenchmarkSign measures Sign at the last leaf of a depth-4 tree.
func BenchmarkSign(b *testing.B) {
	a, peer := pair(b, false, false)
	m := msgsOf("bench")
	h := uint64(1<<testDepth - 1)
	nonces := peer.VerificationNonces(h)

	for b.Loop() {
		if _, err := a.Sign(h, m, nonces); err != nil {
			b.Fatal(err)
		}
	}
}

// BenchmarkVerify measures Verify of a signature at the last leaf of a
// depth-4 tree.
func BenchmarkVerify(b *testing.B) {
	a, peer := pair(b, false, false)
	m := msgsOf("bench")
	h := uint64(1<<testDepth - 1)
	sig := signFor(b, a, peer, h, m)

	for b.Loop() {
		if err := peer.Verify(h, m, sig); err != nil {
			b.Fatal(err)
		}
	}
}

// BenchmarkVerificationNonces measures making a node's two verification
// nonces for one height.
func BenchmarkVerificationNonces(b *testing.B) {
	_, peer := pair(b, false, false)

	for b.Loop() {
		peer.VerificationNonces(15)
	}
}

// requireSchnorr checks whether sig verifies under the x-only key over msg
// with libp521's schnorr package.
func requireSchnorr(t testing.TB, key [AggregateKeySize]byte, msg [32]byte,
	sig [CompletedSigSize]byte, want bool) {

	t.Helper()

	pub, err := schnorr.ParsePubKey(key[:])
	require.NoError(t, err)
	parsed, err := schnorr.ParseSignature(sig[:])
	require.NoError(t, err)
	require.Equal(t, want, parsed.Verify(msg[:], pub))
}
