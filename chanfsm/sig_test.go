package chanfsm

import (
	"errors"
	"testing"

	"github.com/roasbeef/pq-lightning-channels/ledger"
	"github.com/stretchr/testify/require"
)

// failingSigner is a Signer that always fails.
type failingSigner struct{}

// SignCommitment fails.
func (failingSigner) SignCommitment(uint64, ledger.Digest) ([]byte, error) {
	return nil, errors.New("no leaf left")
}

// TestSealSignsOnlyCommitments checks that Seal signs each commitment_signed
// with the leaf of its height, clears Verified on the wire, and leaves other
// messages unsigned.
func TestSealSignsOnlyCommitments(t *testing.T) {
	t.Parallel()

	cs := ledger.CommitmentSigned{Height: 3, Digest: "d", Verified: true}
	raa := ledger.RevokeAndAck{Height: 2}
	wire, err := Seal(newFakeKey("A"), Send{
		Msgs: []ledger.Message{raa, cs},
	})
	require.NoError(t, err)
	require.Equal(t, []Wire{
		{Msg: raa},
		{Msg: ledger.CommitmentSigned{Height: 3, Digest: "d"},
			Sig: fakeSig("A", 3, "d")},
	}, wire)

	_, err = Seal(failingSigner{}, Send{Msgs: []ledger.Message{cs}})
	require.Error(t, err)
}

// TestOpenVerifies checks that Open sets Verified from the Verifier and
// nothing else: a sender's claim does not reach the ledger.
func TestOpenVerifies(t *testing.T) {
	t.Parallel()

	cs := ledger.CommitmentSigned{Height: 3, Digest: "d"}
	good := Open(fakeVerifier("A"), Wire{Msg: cs,
		Sig: fakeSig("A", 3, "d")})
	require.True(t, good.(PeerCommitSig).Msg.Verified)

	for _, sig := range [][]byte{nil, fakeSig("B", 3, "d"),
		fakeSig("A", 4, "d"), fakeSig("A", 3, "e")} {

		cs.Verified = true
		ev := Open(fakeVerifier("A"), Wire{Msg: cs, Sig: sig})
		require.False(t, ev.(PeerCommitSig).Msg.Verified, "%s", sig)
	}

	require.Equal(t, PeerNoop{}, Open(fakeVerifier("A"),
		Wire{Msg: ledger.UpdateNoop{}}))
}

// TestFakeKeyRefusesLeafReuse checks the test key itself: it refuses to
// sign one height with two digests, which is how the runs check property
// P4.
func TestFakeKeyRefusesLeafReuse(t *testing.T) {
	t.Parallel()

	k := newFakeKey("A")
	_, err := k.SignCommitment(1, "x")
	require.NoError(t, err)
	_, err = k.SignCommitment(1, "x")
	require.NoError(t, err)
	_, err = k.SignCommitment(1, "y")
	require.Error(t, err)
}
