package chanfsm

import (
	"testing"

	"github.com/roasbeef/pq-lightning-channels/ledger"
	"github.com/stretchr/testify/require"
)

// requireState fails the test unless the node is in the named state.
func requireState(t *testing.T, n *node, want string) {
	t.Helper()

	require.Equal(t, want, n.state.String(), n.name)
}

// TestFigure1Turn walks figure 1 of the spec: one turn of A's, with the
// effects of every step, and Persist before Send wherever both appear.
func TestFigure1Turn(t *testing.T) {
	t.Parallel()

	w := newWorld(t, nil)
	a, b := w.a, w.b
	requireState(t, a, "HoldIdle")
	requireState(t, b, "WaitIdle")

	require.Equal(t, []string{"Send"}, outTypes(a.apply(AddHTLC{Amount: testAmount})))
	requireState(t, a, "Building")

	out := a.apply(SignCommitment{})
	require.Equal(t, []string{"Persist", "Send"}, outTypes(out))
	requireState(t, a, "Signed")
	sig := sentMsgs(out)[0].(ledger.CommitmentSigned)
	require.EqualValues(t, 1, sig.Height)
	require.Equal(t, ledger.HolderSigned{
		Updates: []ledger.Update{{Kind: ledger.Add, ID: 0, Amount: testAmount}},
		Pending: a.ledger().Turn().(ledger.Signed).Pending,
	}, a.disk.Turn())

	require.Empty(t, w.deliver(a))
	requireState(t, b, "Following")
	out = w.deliver(a)
	require.Equal(t, []string{"Persist", "Send"}, outTypes(out))
	requireState(t, b, "Answered")
	msgs := sentMsgs(out)
	require.Equal(t, ledger.RevokeAndAck{Height: 0}, msgs[0])
	require.EqualValues(t, 1, msgs[1].(ledger.CommitmentSigned).Height)

	require.Equal(t, []string{"Persist"}, outTypes(w.deliver(b)))
	requireState(t, a, "Revoked")
	out = w.deliver(b)
	require.Equal(t, []string{"Persist", "Send"}, outTypes(out))
	require.Equal(t, []ledger.Message{ledger.RevokeAndAck{Height: 0}},
		sentMsgs(out))
	requireState(t, a, "WaitIdle")

	require.Equal(t, []string{"Persist"}, outTypes(w.deliver(a)))
	requireState(t, b, "HoldIdle")
	require.EqualValues(t, 1, a.ledger().Local().Height)
	require.EqualValues(t, 1, b.ledger().Local().Height)

	// Each node signed exactly leaf 1 of its key.
	require.Len(t, a.key.signed, 1)
	require.Len(t, b.key.signed, 1)
}

// TestFigure2Yield walks figure 2: a request answered with yield, then a
// request that crosses the start of the holder's turn and is ignored.
func TestFigure2Yield(t *testing.T) {
	t.Parallel()

	w := newWorld(t, nil)
	a, b := w.a, w.b

	require.Equal(t, []string{"Send"}, outTypes(b.apply(RequestTurn{})))
	require.Equal(t, []ledger.Message{ledger.Yield{}},
		sentMsgs(w.deliver(b)))
	requireState(t, a, "WaitIdle")
	require.Empty(t, w.deliver(a))
	requireState(t, b, "HoldIdle")

	// A wants the turn back while B starts a turn: the two cross.
	a.apply(RequestTurn{})
	b.apply(AddHTLC{Amount: testAmount})
	require.Empty(t, w.deliver(a))
	requireState(t, b, "Building")
	w.deliver(b)
	requireState(t, a, "Following")
	require.Equal(t, ledger.Following{Updates: []ledger.Update{{
		Kind: ledger.Add, Amount: testAmount,
	}}}, a.ledger().Turn())

	// B's turn ends as usual and hands A the turn.
	b.apply(SignCommitment{})
	w.flush()
	requireState(t, a, "HoldIdle")
	requireState(t, b, "WaitIdle")
}

// TestFigure3LostAnswer walks figure 3: B's answer to A's commitment_signed
// is lost, both reconnect, and B resends both halves of its answer (E4).
func TestFigure3LostAnswer(t *testing.T) {
	t.Parallel()

	w := newWorld(t, nil)
	a, b := w.a, w.b

	a.apply(AddHTLC{Amount: testAmount})
	a.apply(SignCommitment{})
	w.deliver(a)
	w.deliver(a)
	requireState(t, b, "Answered")

	w.disconnect()
	requireState(t, a, "Disconnected")
	requireState(t, b, "Disconnected")
	w.connect()
	require.Equal(t, []Wire{{Msg: ledger.ChannelReestablish{
		NextCommitmentNumber: 1, NextRevocationNumber: 0,
		TurnUnfinished: true,
	}}}, a.sent)
	require.Equal(t, []Wire{{Msg: ledger.ChannelReestablish{
		NextCommitmentNumber: 2, NextRevocationNumber: 0,
	}}}, b.sent)

	require.Empty(t, w.deliver(b))
	requireState(t, a, "Signed")
	out := w.deliver(a)
	requireState(t, b, "Answered")
	msgs := sentMsgs(out)
	require.Len(t, msgs, 2)
	require.Equal(t, ledger.RevokeAndAck{Height: 0}, msgs[0])
	require.Equal(t, b.disk.Turn().(ledger.ResponderAnswered).Pending.
		Digest, msgs[1].(ledger.CommitmentSigned).Digest)

	w.flush()
	requireState(t, a, "WaitIdle")
	requireState(t, b, "HoldIdle")
}

// turnPoints runs one turn of A's and returns each node's disk before the
// turn and after each of its writes: A's H0 to H3 and B's O0, O2 and O5, as
// in the ledger's tests.
func turnPoints(t *testing.T) ([]ledger.Restored, []ledger.Restored) {
	t.Helper()

	w := newWorld(t, nil)
	a, b := w.a, w.b
	as := []ledger.Restored{a.disk}
	bs := []ledger.Restored{b.disk}

	a.apply(AddHTLC{Amount: testAmount})
	a.apply(SignCommitment{})
	as = append(as, a.disk)
	w.deliver(a)
	w.deliver(a)
	bs = append(bs, b.disk)
	w.deliver(b)
	as = append(as, a.disk)
	w.deliver(b)
	as = append(as, a.disk)
	w.deliver(a)
	bs = append(bs, b.disk)

	return as, bs
}

// TestReconnectionTable walks every row of the spec's reconnection table at
// the state machine level: both nodes restart from a pair of persisted
// states, exchange channel_reestablish, and the test checks where each
// resumes and what it sends, then runs the rest of the turn and checks that
// exactly one node holds the turn at the end.
func TestReconnectionTable(t *testing.T) {
	t.Parallel()

	as, bs := turnPoints(t)

	tests := []struct {
		name         string
		a, b         int
		stateA       string
		stateB       string
		sendA, sendB []any
	}{{
		name:   "E3 lacks, E6 peer unfinished",
		a:      1,
		b:      0,
		stateA: "Signed",
		stateB: "WaitIdle",
		sendA: []any{
			ledger.UpdateMsg{Update: ledger.Update{
				Kind: ledger.Add, Amount: testAmount,
			}},
			as[1].Turn().(ledger.HolderSigned).Pending.Commitment.
				Height,
		},
	}, {
		name:   "E3 has, E4 owes and lacks",
		a:      1,
		b:      1,
		stateA: "Signed",
		stateB: "Answered",
		sendB:  []any{ledger.RevokeAndAck{}, nil},
	}, {
		name:   "E3 revoked, E4 lacks",
		a:      2,
		b:      1,
		stateA: "Revoked",
		stateB: "Answered",
		sendB:  []any{nil},
	}, {
		name:   "E5, E4 synced and has",
		a:      3,
		b:      1,
		stateA: "WaitIdle",
		stateB: "Answered",
		sendA:  []any{ledger.RevokeAndAck{Height: 0}},
	}, {
		name:   "E6 at rest after the turn",
		a:      3,
		b:      2,
		stateA: "HoldIdle",
		stateB: "WaitIdle",
	}, {
		name:   "E6 at rest before the turn",
		a:      0,
		b:      0,
		stateA: "HoldIdle",
		stateB: "WaitIdle",
	}}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			w := newWorld(t, nil)
			a, b := w.a, w.b
			a.disk, b.disk = as[tc.a], bs[tc.b]
			a.restart()
			b.restart()
			w.connect()

			outA := w.deliver(b)
			outB := w.deliver(a)
			requireState(t, a, tc.stateA)
			requireState(t, b, tc.stateB)
			requireSends(t, tc.sendA, outA)
			requireSends(t, tc.sendB, outB)

			w.flush()
			require.NotEqual(t, a.ledger().HoldsTurn(),
				b.ledger().HoldsTurn())
			require.Nil(t, a.failed)
			require.Nil(t, b.failed)
		})
	}
}

// requireSends checks the messages of a reestablish answer. A nil in want
// matches any commitment_signed and a uint64 one at that height; anything
// else must be equal. The digests are the ledger's, and its tests check
// them.
func requireSends(t *testing.T, want []any, out []Outbox) {
	t.Helper()

	got := sentMsgs(out)
	require.Len(t, got, len(want))
	for i := range want {
		switch w := want[i].(type) {
		case nil:
			require.IsType(t, ledger.CommitmentSigned{}, got[i])
		case uint64:
			require.Equal(t, w, got[i].(ledger.CommitmentSigned).
				Height)
		default:
			require.Equal(t, w, got[i])
		}
	}
}

// TestReconnectionE7 checks the last row of the reconnection table: a pair
// of persisted states no run produces fails the channel on the side that
// cannot reconcile, here A at rest before the turn and B answered.
func TestReconnectionE7(t *testing.T) {
	t.Parallel()

	as, bs := turnPoints(t)
	w := newWorld(t, nil)
	w.a.disk, w.b.disk = as[0], bs[1]
	w.a.restart()
	w.b.restart()
	w.connect()

	out := w.deliver(w.b)
	require.Equal(t, []string{"FailChannel"}, outTypes(out))
	requireState(t, w.a, "Failed")
	requireViolation(t, w.a.failed, ledger.ErrCannotSync)
}

// TestLockKindCarried checks that the machine carries an add's lock kind
// from the command to the message, into both nodes' tables and through a
// restart from disk. The machine has no state or transition for it.
func TestLockKindCarried(t *testing.T) {
	t.Parallel()

	w := newWorld(t, nil)
	a, b := w.a, w.b

	out := a.apply(AddHTLC{Lock: ledger.PointLock, Amount: testAmount})
	require.Equal(t, []ledger.Message{ledger.UpdateMsg{Update: ledger.Update{
		Kind: ledger.Add, ID: 0, Lock: ledger.PointLock,
		Amount: testAmount,
	}}}, sentMsgs(out))
	a.apply(AddHTLC{Amount: testAmount})
	a.apply(SignCommitment{})
	w.flush()
	requireState(t, a, "WaitIdle")
	requireState(t, b, "HoldIdle")

	check := func() {
		t.Helper()

		for id, want := range []ledger.LockKind{ledger.PointLock,
			ledger.HashLock} {

			ka := ledger.HtlcKey{Offerer: ledger.Local, ID: uint64(id)}
			kb := ledger.HtlcKey{Offerer: ledger.Remote, ID: uint64(id)}
			require.Equal(t, want, a.ledger().Local().Table.Lock(ka))
			require.Equal(t, want, a.ledger().Remote().Table.Lock(ka))
			require.Equal(t, want, b.ledger().Local().Table.Lock(kb))
			require.Equal(t, want, b.ledger().Remote().Table.Lock(kb))
		}
	}
	check()

	w.disconnect()
	w.connect()
	w.flush()
	check()
	require.True(t, a.ledger().Local().Equal(a.ledger().Remote()))
}
