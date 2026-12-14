package chanfsm

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"testing"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/pq-lightning-channels/chansig"
	"github.com/roasbeef/pq-lightning-channels/ledger"
	"github.com/roasbeef/pq-lightning-channels/pqsig"
	"github.com/stretchr/testify/require"
)

// This file holds the real keys the simulation signs with, the signer wrapper
// that turns a misuse of a leaf into a test failure, and the tests of the
// adapter in sigadapter.go.

// simDepth is the depth of every SHRINCS tree in the simulation: 16 leaves,
// heights 0 to 15. Signing at depth 4 costs about half a millisecond
// (pqsig/README.md), and a run reaches the last leaf after 15 turns, so runs
// can both stay fast and reach the end of the tree.
const simDepth = 4

// simKeys holds both nodes' keys. Node 0 is A, the lesser node id. The keys
// come from fixed seeds, and chansig signs deterministically, so every run
// signs the same bytes for the same height and digest. One simKeys is used by
// one goroutine at a time, as pqsig requires.
type simKeys struct {
	// nodes[i] is node i's chansig.Node: its own secrets and its peer's
	// public keys.
	nodes [2]*chansig.Node

	// signers[i] is node i's Signer through the adapter.
	signers [2]Signer

	// verifiers[i] is node i's Verifier of its peer's signatures.
	verifiers [2]Verifier
}

// newSimKeys builds both nodes' keys. A node's signer takes the peer's
// verification nonces straight from the peer's chansig.Node, since the nonce
// exchange is not in the ledger's messages; a real driver reads them from
// revoke_and_ack, channel_ready and channel_reestablish.
func newSimKeys(t testing.TB) *simKeys {
	t.Helper()

	var (
		k    simKeys
		pqs  [2]*pqsig.Signer
		ecc  [2][chansig.PrivateKeySize]byte
		pubs [2][chansig.FundingKeySize]byte
	)
	for i := range 2 {
		var err error
		pqs[i], err = pqsig.GenerateKey(bytes.Repeat(
			[]byte{byte(0x11 * (i + 1))}, pqsig.SeedSize,
		), simDepth)
		require.NoError(t, err)

		// A 66-byte scalar below the P-521 group order: the top
		// byte is zero.
		h := sha256.Sum256(fmt.Appendf(nil, "chanfsm dst node %d", i))
		copy(ecc[i][chansig.PrivateKeySize-32:], h[:])
		key, err := p521.ParsePrivateKey(ecc[i][:])
		require.NoError(t, err)
		pubs[i] = [chansig.FundingKeySize]byte(
			key.PubKey().SerializeCompressed(),
		)
	}
	for i := range 2 {
		n, err := chansig.New(chansig.NodeKeys{
			FundingKey:   ecc[i],
			NonceSeed:    sha256.Sum256(fmt.Appendf(nil, "seed %d", i)),
			PQFundingKey: pqs[i],
		}, chansig.PeerKeys{
			FundingKey:   pubs[1-i],
			PQFundingKey: pqs[1-i].PublicKey(),
			Depth:        simDepth,
		})
		require.NoError(t, err)
		k.nodes[i] = n
	}
	for i := range 2 {
		k.signers[i] = SignerOf(
			k.nodes[i], k.nodes[1-i].VerificationNonces,
		)
		k.verifiers[i] = VerifierOf(k.nodes[i])
	}

	return &k
}

// simSigner is a node's Signer in the simulation: the real chansig signer
// behind the adapter, wrapped in the checks a stateful key needs. It fails
// the run if the node's disk does not record the commitment it is asked to
// sign (rule S2), or if one height is ever asked for with two digests
// (NoLeafReuse), and it checks that signing a height again returns the bytes
// it returned the first time (ExactReplay). The wrapper lives as long as the
// run, across crashes, because the key and its used leaves do.
type simSigner struct {
	w     *simWorld
	i     int
	inner Signer

	digests map[uint64]ledger.Digest
	sigs    map[uint64][]byte
}

// SignCommitment checks the request, signs with the real key, and checks a
// retransmission against the first signature of its height.
func (s *simSigner) SignCommitment(height uint64,
	digest ledger.Digest) ([]byte, error) {

	w, n := s.w, s.w.nodes[s.i]
	if old, ok := s.digests[height]; ok && old != digest {
		w.fatalf("NoLeafReuse: %s asked to sign height %d over %q "+
			"after %q", n.name, height, digest, old)
	}
	s.digests[height] = digest

	pending, ok := simPending(n.disk)
	if !ok || pending.Commitment.Height != height ||
		pending.Digest != digest {

		w.fatalf("PersistDiscipline: %s signs height %d before its "+
			"disk records it (disk %T)", n.name, height,
			n.disk.Turn())
	}

	sig, err := s.inner.SignCommitment(height, digest)
	if err != nil {
		return nil, err
	}

	if old, ok := s.sigs[height]; ok {
		if !bytes.Equal(old, sig) {
			w.fatalf("ExactReplay: %s re-signed height %d to "+
				"other bytes", n.name, height)
		}
		w.stats.identical++
	} else {
		s.sigs[height] = bytes.Clone(sig)
	}

	return sig, nil
}

// simPending returns the in-flight commitment a persisted state records.
func simPending(r ledger.Restored) (ledger.InFlight, bool) {
	switch p := r.Turn().(type) {
	case ledger.HolderSigned:
		return p.Pending, true
	case ledger.ResponderAnswered:
		return p.Pending, true
	default:
		return ledger.InFlight{}, false
	}
}

// TestSigAdapter checks the adapter: a signature made through SignerOf
// verifies through VerifierOf for its height and digest and for no other, a
// flipped bit fails, a node's own verifier rejects it, the messages are the
// tagged hashes of the digest, and the end of the tree is pqsig's error.
func TestSigAdapter(t *testing.T) {
	t.Parallel()

	d := ledger.Digest("owner=first h=3 {}")
	m := DigestMessages(d)
	require.NotEqual(t, m.FundingECC, m.FundingHybrid)
	require.Equal(t, m, DigestMessages(d))
	require.NotEqual(t, m, DigestMessages(d+"x"))

	k := newSimKeys(t)
	s, v := k.signers[0], k.verifiers[1]

	sig, err := s.SignCommitment(3, d)
	require.NoError(t, err)
	require.True(t, v.VerifyCommitment(3, d, sig))
	require.False(t, v.VerifyCommitment(4, d, sig))
	require.False(t, v.VerifyCommitment(3, d+"x", sig))

	// A flipped bit in each of the three parts.
	for _, i := range []int{65, 265, len(sig) - 1} {
		bad := bytes.Clone(sig)
		bad[i] ^= 1
		require.False(t, v.VerifyCommitment(3, d, bad), "byte %d", i)
	}
	require.False(t, v.VerifyCommitment(3, d, sig[:len(sig)-1]))

	// Node 0's own verifier checks node 1's key.
	require.False(t, k.verifiers[0].VerifyCommitment(3, d, sig))

	_, err = s.SignCommitment(1<<simDepth, d)
	require.ErrorIs(t, err, pqsig.ErrHeightOutOfRange)
}
