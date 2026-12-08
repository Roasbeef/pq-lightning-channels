package chanfsm

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"testing"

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

// simModes are the three signature modes the simulation runs in.
var simModes = []chansig.Mode{
	chansig.ModeECC, chansig.ModePQC, chansig.ModeHybrid,
}

// simKeys holds both nodes' keys for one mode. Node 0 is A, the lesser node
// id. The keys come from fixed seeds, so every run signs the same bytes for
// the same height and digest. One simKeys is used by one goroutine at a
// time, as pqsig requires.
type simKeys struct {
	mode chansig.Mode

	// signers[i] holds node i's own keys.
	signers [2]chansig.Signer

	// verifiers[i] holds node i's verifier of its peer's signatures.
	verifiers [2]chansig.Verifier
}

// newSimKeys builds both nodes' keys for a mode.
func newSimKeys(t testing.TB, mode chansig.Mode) *simKeys {
	t.Helper()

	k := &simKeys{mode: mode}
	for i := range 2 {
		var pq *pqsig.Signer
		if mode != chansig.ModeECC {
			var err error
			pq, err = pqsig.GenerateKey(bytes.Repeat(
				[]byte{byte(0x11 * (i + 1))}, pqsig.SeedSize,
			), simDepth)
			require.NoError(t, err)
		}

		ecc := sha256.Sum256(fmt.Appendf(nil, "chanfsm dst node %d", i))
		s, err := chansig.NewSigner(mode, chansig.SignerKeys{
			ECC: ecc, PQC: pq,
		})
		require.NoError(t, err)
		k.signers[i] = s
	}
	for i := range 2 {
		v, err := chansig.NewVerifier(mode, chansig.VerifierKeys{
			PublicKey: k.signers[1-i].PublicKey(),
			Depth:     simDepth,
		})
		require.NoError(t, err)
		k.verifiers[i] = v
	}

	return k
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

// TestSigAdapter checks the adapter in every mode: a signature made through
// SignerOf verifies through VerifierOf for its height and digest and for no
// other, a flipped bit fails, and the hash is SHA-256 of the digest.
func TestSigAdapter(t *testing.T) {
	t.Parallel()

	d := ledger.Digest("owner=first h=3 {}")
	require.Equal(t, sha256.Sum256([]byte(d)), DigestHash(d))

	for _, mode := range simModes {
		t.Run(mode.String(), func(t *testing.T) {
			t.Parallel()

			k := newSimKeys(t, mode)
			s, v := SignerOf(k.signers[0]), VerifierOf(k.verifiers[1])

			sig, err := s.SignCommitment(3, d)
			require.NoError(t, err)
			require.True(t, v.VerifyCommitment(3, d, sig))
			require.False(t, v.VerifyCommitment(4, d, sig))
			require.False(t, v.VerifyCommitment(3, d+"x", sig))

			bad := bytes.Clone(sig)
			bad[len(bad)-1] ^= 1
			require.False(t, v.VerifyCommitment(3, d, bad))

			// Node 0's own verifier checks node 1's key.
			own := VerifierOf(k.verifiers[0])
			require.False(t, own.VerifyCommitment(3, d, sig))

			if mode == chansig.ModeECC {
				return
			}
			_, err = s.SignCommitment(1<<simDepth, d)
			require.ErrorIs(t, err, pqsig.ErrHeightOutOfRange)
		})
	}
}
