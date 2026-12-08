package chanfsm

import (
	"errors"
	"testing"

	"github.com/roasbeef/pq-lightning-channels/ledger"
	"github.com/stretchr/testify/require"
)

// requireViolation fails the test unless err is a *ledger.Violation for the
// given reason.
func requireViolation(t *testing.T, err, reason error) {
	t.Helper()

	var v *ledger.Violation
	require.ErrorAs(t, err, &v)
	require.ErrorIs(t, err, reason)
}

// process applies one event to a state without a driver, checks it against
// the table, and returns the next state and the effects.
func process(t *testing.T, s ChanState, ev Event) (ChanState, []Outbox) {
	t.Helper()

	tr, err := s.ProcessEvent(t.Context(), ev, &Env{})
	require.NoError(t, err)
	out := tr.NewEvents.UnwrapOr(chanEmitted{}).Outbox
	checkTransition(t, nil, s, ev, tr.NextState, out)

	return tr.NextState, out
}

// TestRefusalsKeepState checks that a command the ledger refuses comes back
// as a Refused effect carrying the *ledger.Refusal, and that the state and
// its ledger are unchanged.
func TestRefusalsKeepState(t *testing.T) {
	t.Parallel()

	w := newWorld(t, nil)
	w.a.apply(AddHTLC{})
	w.deliver(w.a)

	tests := []struct {
		name   string
		from   ChanState
		ev     Event
		reason error
	}{
		{"empty turn", New(true), SignCommitment{},
			ledger.ErrNothingToSign},
		{"holder asks for the turn", New(true), RequestTurn{},
			ledger.ErrHolder},
		{"fulfill of nothing", New(true), FulfillHTLC{ID: 0},
			ledger.ErrNotRemovable},
		{"add out of turn", New(false), AddHTLC{},
			ledger.ErrNotHolder},
		{"second request", stateOf(func() ledger.Ledger {
			l, _, err := ledger.New(false).RequestTurn()
			require.NoError(t, err)
			return l
		}()), RequestTurn{}, ledger.ErrRequestOutstanding},
		{"request during the peer's turn", w.b.state, RequestTurn{},
			ledger.ErrTurnInProgress},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			next, out := process(t, tc.from, tc.ev)
			require.Len(t, out, 1)
			refused, ok := out[0].(Refused)
			require.True(t, ok)
			var r *ledger.Refusal
			require.ErrorAs(t, refused.Err, &r)
			require.ErrorIs(t, refused.Err, tc.reason)
			require.Equal(t, tc.from, next)
		})
	}
}

// TestViolationsFail checks that a peer message the ledger rejects moves the
// machine to Failed with a FailChannel effect carrying the
// *ledger.Violation, and that a failed channel stays failed.
func TestViolationsFail(t *testing.T) {
	t.Parallel()

	tests := []struct {
		name   string
		from   ChanState
		ev     Event
		reason error
	}{
		{"update to the holder", New(true), PeerUpdate{},
			ledger.ErrOutOfTurn},
		{"empty turn", New(false), PeerCommitSig{},
			ledger.ErrEmptyTurn},
		{"wrong htlc id", New(false), PeerUpdate{Msg: ledger.UpdateMsg{
			Update: ledger.Update{Kind: ledger.Add, ID: 4},
		}}, ledger.ErrBadHtlcID},
		{"unrequested yield", New(false), PeerYield{},
			ledger.ErrUnexpectedYield},
		{"stray revocation", New(false), PeerRevokeAndAck{},
			ledger.ErrUnexpectedRevocation},
		{"reestablish while open", New(true), PeerReestablish{},
			ledger.ErrUnexpectedReestablish},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			next, out := process(t, tc.from, tc.ev)
			require.Len(t, out, 1)
			fc, ok := out[0].(FailChannel)
			require.True(t, ok)
			requireViolation(t, fc.Err, tc.reason)

			failed, ok := next.(*Failed)
			require.True(t, ok)
			require.True(t, failed.IsTerminal())
			require.Equal(t, fc.Err, failed.Err)
		})
	}
}

// TestBadSignatureFails checks that a commitment_signed whose signature does
// not verify fails the channel at the receiver, through the Verifier, with
// nothing persisted and nothing sent.
func TestBadSignatureFails(t *testing.T) {
	t.Parallel()

	w := newWorld(t, nil)
	w.a.apply(AddHTLC{})
	w.a.apply(SignCommitment{})
	w.deliver(w.a)

	w.a.sent[0].Sig = []byte("forged")
	disk := w.b.disk
	out := w.deliver(w.a)
	require.Equal(t, []string{"FailChannel"}, outTypes(out))
	requireViolation(t, w.b.failed, ledger.ErrBadSignature)
	require.True(t, disk.Equal(w.b.disk))
	require.Empty(t, w.b.sent)
}

// TestFailedAbsorbs checks that a failed channel refuses every command with
// ErrChannelFailed wrapping the cause, and drops everything else.
func TestFailedAbsorbs(t *testing.T) {
	t.Parallel()

	cause := errors.New("cause")
	failed := &Failed{Err: cause}
	for _, ev := range commands {
		next, out := process(t, failed, ev)
		require.Same(t, failed, next)
		require.Len(t, out, 1)
		require.ErrorIs(t, out[0].(Refused).Err, ErrChannelFailed)
		require.ErrorIs(t, out[0].(Refused).Err, cause)
	}
	for _, ev := range []Event{PeerUpdate{}, PeerReestablish{},
		Disconnect{}, Connect{}} {

		next, out := process(t, failed, ev)
		require.Same(t, failed, next)
		require.Empty(t, out)
	}
}

// TestOffline checks the states without a ledger: commands are refused with
// ErrNotReestablished, a peer message before channel_reestablish fails the
// channel, and events a correct driver never delivers are errors with no
// transition.
func TestOffline(t *testing.T) {
	t.Parallel()

	disc := Restart(ledger.New(true).Restore())
	reest, out := process(t, disc, Connect{})
	require.Equal(t, []ledger.Message{ledger.ChannelReestablish{
		NextCommitmentNumber: 1,
	}}, sentMsgs(out))

	for _, s := range []ChanState{disc, reest} {
		for _, ev := range commands {
			next, out := process(t, s, ev)
			require.Same(t, s, next)
			require.ErrorIs(t, out[0].(Refused).Err,
				ErrNotReestablished)
		}
	}

	for _, ev := range peerMessages {
		next, out := process(t, reest, ev)
		require.IsType(t, &Failed{}, next)
		require.ErrorIs(t, out[0].(FailChannel).Err,
			ErrReestablishFirst)
	}

	back, out := process(t, reest, Disconnect{})
	require.Empty(t, out)
	require.Equal(t, disc, back)

	bad := []struct {
		from ChanState
		ev   Event
	}{
		{disc, PeerNoop{}},
		{disc, Disconnect{}},
		{reest, Connect{}},
		{New(true), Connect{}},
	}
	for _, b := range bad {
		_, err := b.from.ProcessEvent(t.Context(), b.ev, &Env{})
		require.ErrorIs(t, err, ErrUnexpectedEvent)
	}
}

// TestDisconnectKeepsDisk checks rule E1 at the state machine level: a
// disconnection keeps exactly the persisted state, so a turn that was not
// signed is forgotten and a signed one is kept.
func TestDisconnectKeepsDisk(t *testing.T) {
	t.Parallel()

	w := newWorld(t, nil)
	w.a.apply(AddHTLC{})
	w.disconnect()
	r := w.a.state.(*Disconnected).Restored()
	require.True(t, r.Equal(ledger.New(true).Restore()))

	w = newWorld(t, nil)
	w.a.apply(AddHTLC{})
	w.a.apply(SignCommitment{})
	w.disconnect()
	require.True(t, w.a.state.(*Disconnected).Restored().Equal(w.a.disk))
	require.IsType(t, ledger.HolderSigned{}, w.a.disk.Turn())
}

// TestPeerEvent checks that every ledger message maps to its event.
func TestPeerEvent(t *testing.T) {
	t.Parallel()

	cr := ledger.ChannelReestablish{NextCommitmentNumber: 3}
	require.Equal(t, PeerReestablish{Msg: cr}, PeerEvent(cr))
	require.Equal(t, PeerNoop{}, PeerEvent(ledger.UpdateNoop{}))
	require.Equal(t, PeerYield{}, PeerEvent(ledger.Yield{}))
	raa := ledger.RevokeAndAck{Height: 2}
	require.Equal(t, PeerRevokeAndAck{Msg: raa}, PeerEvent(raa))
	cs := ledger.CommitmentSigned{Height: 1}
	require.Equal(t, PeerCommitSig{Msg: cs}, PeerEvent(cs))
	require.Equal(t, "chanfsm", (&Env{}).Name())
}
