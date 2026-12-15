package ledger

import (
	"errors"
	"testing"

	"github.com/stretchr/testify/require"
)

// newPair returns the ledgers of a fresh channel: A has the lesser node id.
func newPair() (Ledger, Ledger) {
	return newTest(true), newTest(false)
}

// deliver hands every message of a step to the receiver in order, and
// returns the receiver and the concatenation of what it sends in reply.
func deliver(t *testing.T, to Ledger, msgs []Message) (Ledger, []Message) {
	t.Helper()

	var out []Message
	for _, m := range msgs {
		var (
			step Step
			err  error
		)
		to, step, err = to.Receive(m)
		require.NoError(t, err, "receiving %v", m)
		out = append(out, step.Send...)
	}

	return to, out
}

// must returns a function that unwraps a transition that must succeed, used
// as must(t)(l.Add(HashLock, testAmount)).
func must(t *testing.T) func(Ledger, Step, error) (Ledger, Step) {
	t.Helper()

	return func(l Ledger, s Step, err error) (Ledger, Step) {
		t.Helper()
		require.NoError(t, err)

		return l, s
	}
}

// fullTurn runs a whole turn: the holder applies the commands, signs, and
// the two ledgers exchange messages until the turn passes to the other.
func fullTurn(t *testing.T, holder, other Ledger,
	cmds ...func(Ledger) (Ledger, Step, error)) (Ledger, Ledger) {

	t.Helper()

	var msgs []Message
	for _, cmd := range cmds {
		var s Step
		holder, s = must(t)(cmd(holder))
		msgs = append(msgs, s.Send...)
	}
	holder, s := must(t)(holder.Sign())
	msgs = append(msgs, s.Send...)

	other, back := deliver(t, other, msgs)
	require.Len(t, back, 2)
	holder, final := deliver(t, holder, back)
	require.Len(t, final, 1)
	other, none := deliver(t, other, final)
	require.Empty(t, none)

	require.Equal(t, PhaseWaitIdle, holder.Phase())
	require.Equal(t, PhaseHoldIdle, other.Phase())

	return holder, other
}

// add is the Add command as a func value.
func add(l Ledger) (Ledger, Step, error) { return l.Add(HashLock, testAmount) }

// fulfill returns the Fulfill command for an id.
func fulfill(id uint64) func(Ledger) (Ledger, Step, error) {
	return func(l Ledger) (Ledger, Step, error) { return l.Fulfill(id) }
}

// requireViolation checks that err is a *Violation for the given reason.
func requireViolation(t *testing.T, err error, reason error,
	msgAndArgs ...any) {

	t.Helper()

	var v *Violation
	require.ErrorAs(t, err, &v, msgAndArgs...)
	require.ErrorIs(t, err, reason, msgAndArgs...)
}

// requireRefusal checks that err is a *Refusal for the given reason.
func requireRefusal(t *testing.T, err error, reason error,
	msgAndArgs ...any) {

	t.Helper()

	var r *Refusal
	require.ErrorAs(t, err, &r, msgAndArgs...)
	require.ErrorIs(t, err, reason, msgAndArgs...)
}

// TestG1FirstTurnToLesser checks rule G1: at open, the lesser node id holds
// the turn and both commitments are at height zero.
func TestG1FirstTurnToLesser(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	require.True(t, a.HoldsTurn())
	require.Equal(t, PhaseHoldIdle, a.Phase())
	require.False(t, b.HoldsTurn())
	require.Equal(t, PhaseWaitIdle, b.Phase())
	require.True(t, a.Lesser())
	require.False(t, b.Lesser())
	require.EqualValues(t, 0, a.Local().Height)
	require.EqualValues(t, 0, a.Remote().Height)
}

// TestTurnSequence checks rules C1, C2, R1, R2 and R3 together: a turn is
// updates and commitment_signed from the holder, revoke_and_ack and
// commitment_signed from the other, then revoke_and_ack from the holder,
// which passes the turn. Each signature is for the next commitment number,
// and each transition that changes a commitment persists before it sends.
func TestTurnSequence(t *testing.T) {
	t.Parallel()

	a, b := newPair()

	a, s := must(t)(a.Add(HashLock, testAmount))
	require.Nil(t, s.Persist, "an update is not persisted")
	require.Equal(t, []Message{UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}}, s.Send)
	require.Equal(t, PhaseBuilding, a.Phase())

	a, sig := must(t)(a.Sign())
	require.Equal(t, PhaseSigned, a.Phase())
	require.NotNil(t, sig.Persist)
	require.True(t, sig.Persist.Equal(a.Restore()))
	cs := sig.Send[0].(CommitmentSigned)
	require.EqualValues(t, 1, cs.Height)
	require.True(t, cs.Verified)

	b, _ = must(t)(b.Receive(s.Send[0]))
	require.Equal(t, PhaseFollowing, b.Phase())
	b, ans := must(t)(b.Receive(cs))
	require.Equal(t, PhaseAnswered, b.Phase())
	require.NotNil(t, ans.Persist)
	require.Len(t, ans.Send, 2)
	require.Equal(t, RevokeAndAck{Height: 0}, ans.Send[0])
	bcs := ans.Send[1].(CommitmentSigned)
	require.EqualValues(t, 1, bcs.Height)
	require.EqualValues(t, 1, b.Local().Height)
	require.Equal(t, Live, b.Local().Table.Status(HtlcKey{Remote, 0}))

	a, r := must(t)(a.Receive(ans.Send[0]))
	require.Equal(t, PhaseRevoked, a.Phase())
	require.NotNil(t, r.Persist)
	require.Empty(t, r.Send)
	require.EqualValues(t, 1, a.Remote().Height)

	a, fin := must(t)(a.Receive(bcs))
	require.Equal(t, PhaseWaitIdle, a.Phase())
	require.NotNil(t, fin.Persist)
	require.Equal(t, []Message{RevokeAndAck{Height: 0}}, fin.Send)

	b, end := must(t)(b.Receive(fin.Send[0]))
	require.Equal(t, PhaseHoldIdle, b.Phase(), "receiving the last "+
		"revoke_and_ack takes the turn")
	require.NotNil(t, end.Persist)

	// P2: at rest both hold the same commitments.
	require.Equal(t, a.Local().digest(Local, true),
		b.Remote().digest(Remote, false))
	require.Equal(t, b.Local().digest(Local, false),
		a.Remote().digest(Remote, true))
	require.Equal(t, a.Local().canonical(true), b.Local().canonical(false))
}

// TestU1UpdatesOnlyInTurn checks rule U1: a node sends updates only while it
// holds the turn and has not signed, and a refusal leaves the ledger as it
// was.
func TestU1UpdatesOnlyInTurn(t *testing.T) {
	t.Parallel()

	a, b := newPair()

	next, s, err := b.Add(HashLock, testAmount)
	requireRefusal(t, err, ErrNotHolder)
	require.Equal(t, b, next)
	require.Empty(t, s.Send)

	a, _ = must(t)(a.Add(HashLock, testAmount))
	a, _ = must(t)(a.Sign())
	next, _, err = a.Add(HashLock, testAmount)
	requireRefusal(t, err, ErrAlreadySigned)
	require.Equal(t, a, next)

	_, _, err = a.Fulfill(0)
	requireRefusal(t, err, ErrAlreadySigned)
}

// TestU2AddIDs checks rule U2: adds take the sender's ids in order, and an
// HTLC id forgotten with an unsigned turn is used again.
func TestU2AddIDs(t *testing.T) {
	t.Parallel()

	a, _ := newPair()
	a, s1 := must(t)(a.Add(HashLock, testAmount))
	a, s2 := must(t)(a.Add(HashLock, testAmount))
	require.Equal(t, UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}, s1.Send[0])
	require.Equal(t, UpdateMsg{Update{Kind: Add, ID: 1, Amount: testAmount}}, s2.Send[0])

	// The turn was never signed, so restoring forgets it.
	l, _, err := a.Restore().Reestablish(newTest(false).Restore().
		ChannelReestablish())
	require.NoError(t, err)
	_, s3 := must(t)(l.Add(HashLock, testAmount))
	require.Equal(t, UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}, s3.Send[0])
}

// TestU3RemovalRules checks rule U3: the holder removes only an HTLC the
// peer offered that is live in both current commitments, and only once in a
// turn.
func TestU3RemovalRules(t *testing.T) {
	t.Parallel()

	a, b := newPair()

	// No such HTLC.
	_, _, err := a.Fulfill(0)
	requireRefusal(t, err, ErrNotRemovable)

	// A offers HTLC 0; it is A's own, so A cannot remove it.
	a, b = fullTurn(t, a, b, add)
	probe, _ := must(t)(b.Fulfill(0))
	_, _, err = probe.Fail(0)
	requireRefusal(t, err, ErrAlreadyRemoved)

	// A, not holding the turn, cannot remove anything.
	_, _, err = a.Fail(0)
	requireRefusal(t, err, ErrNotHolder)

	// B adds HTLC 0 of its own in the same turn; B cannot remove it.
	probe, _ = must(t)(probe.Add(HashLock, testAmount))
	_, _, err = probe.Fail(0)
	requireRefusal(t, err, ErrAlreadyRemoved, "A's HTLC 0 is already "+
		"removed in this turn")

	b, a = fullTurn(t, b, a, fulfill(0), add)
	require.Equal(t, Fulfilled, a.Local().Table.Status(HtlcKey{Local, 0}))
	require.Equal(t, Live, a.Local().Table.Status(HtlcKey{Remote, 0}))

	// Now A holds the turn and may remove B's HTLC 0, which is
	// irrevocably committed, but not its own fulfilled one.
	a, _ = must(t)(a.Fail(0))
	require.Equal(t, PhaseBuilding, a.Phase())
}

// TestU3NotYetCommitted checks rule U3's commitment condition: an HTLC that
// is live in only one current commitment cannot be removed.
func TestU3NotYetCommitted(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	a, _ = must(t)(a.Add(HashLock, testAmount))
	b, _ = must(t)(b.Receive(UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}))

	// B's local commitment gains the HTLC on accepting A's signature.
	a, s := must(t)(a.Sign())
	b, ans := must(t)(b.Receive(s.Send[0]))
	require.Equal(t, Live, b.Local().Table.Status(HtlcKey{Remote, 0}))
	require.Equal(t, Absent, b.Remote().Table.Status(HtlcKey{Remote, 0}))

	// A has the revocation but not the signature: the HTLC is in B's
	// commitment, which A knows, and not in A's.
	a, _ = must(t)(a.Receive(ans.Send[0]))
	require.Equal(t, Live, a.Remote().Table.Status(HtlcKey{Local, 0}))
	require.Equal(t, Absent, a.Local().Table.Status(HtlcKey{Local, 0}))

	// No reachable phase that removes has the two tables differ, so this
	// ledger is built by hand to exercise the remote-table half of the
	// check directly: B's state in Answered, given the turn.
	half := b
	half.turn = HoldIdle{}
	_, _, err := half.Fulfill(0)
	requireRefusal(t, err, ErrNotRemovable)
}

// TestU4UpdatesFromHolderOnly checks rule U4: an update from the peer is a
// violation unless the receiver is in WaitIdle or Following.
func TestU4UpdatesFromHolderOnly(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	msg := UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}

	next, _, err := a.Receive(msg)
	requireViolation(t, err, ErrOutOfTurn)
	require.Equal(t, a, next)

	// B answered A's turn: a further update is out of turn.
	a, _ = must(t)(a.Add(HashLock, testAmount))
	a, s := must(t)(a.Sign())
	b, _ = deliver(t, b, []Message{UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}, s.Send[0]})
	require.Equal(t, PhaseAnswered, b.Phase())
	_, _, err = b.Receive(UpdateMsg{Update{Kind: Add, ID: 1, Amount: testAmount}})
	requireViolation(t, err, ErrOutOfTurn)

	// An update of no known kind is rejected too.
	_, b2 := newPair()
	_, _, err = b2.Receive(UpdateMsg{Update{Kind: 0, ID: 0}})
	requireViolation(t, err, ErrOutOfTurn)
}

// TestU5AddIDChecked checks rule U5: an add must carry the sender's next id.
func TestU5AddIDChecked(t *testing.T) {
	t.Parallel()

	_, b := newPair()
	_, _, err := b.Receive(UpdateMsg{Update{Kind: Add, ID: 1, Amount: testAmount}})
	requireViolation(t, err, ErrBadHtlcID)

	b, _ = must(t)(b.Receive(UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}))
	_, _, err = b.Receive(UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}})
	requireViolation(t, err, ErrBadHtlcID)
}

// TestU6RemovalChecked checks rule U6: a removal must name an HTLC the
// receiver offered that is live in both its current commitments, once per
// turn.
func TestU6RemovalChecked(t *testing.T) {
	t.Parallel()

	a, b := newPair()

	// Nothing to remove yet.
	_, _, err := b.Receive(UpdateMsg{Update{Kind: Fulfill, ID: 0}})
	requireViolation(t, err, ErrNotRemovable)

	// B offers HTLC 0, after A yields the turn to it.
	b, s := must(t)(b.RequestTurn())
	a, y := deliver(t, a, s.Send)
	b, _ = deliver(t, b, y)
	b, a = fullTurn(t, b, a, add)

	// A removes it; a second removal in the same turn is a violation.
	a, f := must(t)(a.Fulfill(0))
	b, _ = deliver(t, b, f.Send)
	_, _, err = b.Receive(UpdateMsg{Update{Kind: Fail, ID: 0}})
	requireViolation(t, err, ErrAlreadyRemoved)

	// A removal naming an HTLC B never offered.
	_, _, err = b.Receive(UpdateMsg{Update{Kind: Fail, ID: 5}})
	requireViolation(t, err, ErrNotRemovable)
}

// TestC1NoEmptyTurn checks rules C1 and C8: the holder may not sign a turn
// with no updates, and a commitment_signed that opens a turn is a
// violation.
func TestC1NoEmptyTurn(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	next, _, err := a.Sign()
	requireRefusal(t, err, ErrNothingToSign)
	require.Equal(t, a, next)

	_, _, err = b.Sign()
	requireRefusal(t, err, ErrNotHolder)

	a, _ = must(t)(a.Add(HashLock, testAmount))
	a, s := must(t)(a.Sign())
	_, _, err = a.Sign()
	requireRefusal(t, err, ErrAlreadySigned)

	// B receives the signature without the update.
	_, _, err = b.Receive(s.Send[0])
	requireViolation(t, err, ErrEmptyTurn)
}

// TestC6NoSignatureOutOfTurn checks rule C6: a commitment_signed is a
// violation when the receiver holds the turn or has already answered.
func TestC6NoSignatureOutOfTurn(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	sig := CommitmentSigned{Height: 1, Verified: true}

	for _, l := range []Ledger{a} {
		_, _, err := l.Receive(sig)
		requireViolation(t, err, ErrOutOfTurn)
	}

	a, _ = must(t)(a.Add(HashLock, testAmount))
	_, _, err := a.Receive(sig)
	requireViolation(t, err, ErrOutOfTurn, "Building")

	a, s := must(t)(a.Sign())
	_, _, err = a.Receive(sig)
	requireViolation(t, err, ErrOutOfTurn, "Signed")

	b, ans := deliver(t, b, []Message{UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}, s.Send[0]})
	_, _, err = b.Receive(s.Send[0])
	requireViolation(t, err, ErrOutOfTurn, "Answered")

	_ = ans
}

// TestC7SignatureChecked checks rule C7: the commitment_signed must be for
// the next height, over the commitment the receiver computes, with both
// halves valid; otherwise it is a violation and nothing is revoked.
func TestC7SignatureChecked(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	a, s := must(t)(a.Add(HashLock, testAmount))
	a, sig := must(t)(a.Sign())
	b, _ = deliver(t, b, s.Send)
	good := sig.Send[0].(CommitmentSigned)

	cases := []struct {
		name   string
		msg    CommitmentSigned
		reason error
	}{
		{"height", CommitmentSigned{Height: 2, Digest: good.Digest,
			Verified: true}, ErrWrongHeight},
		{"digest", CommitmentSigned{Height: 1, Digest: "other",
			Verified: true}, ErrWrongDigest},
		{"halves", CommitmentSigned{Height: 1, Digest: good.Digest,
			Verified: false}, ErrBadSignature},
	}
	for _, c := range cases {
		next, step, err := b.Receive(c.msg)
		requireViolation(t, err, c.reason)
		require.Equal(t, b, next, c.name)
		require.Empty(t, step.Send, "%s: nothing is revoked", c.name)
	}

	// The holder checks the answer the same way.
	b, ans := must(t)(b.Receive(good))
	a, _ = must(t)(a.Receive(ans.Send[0]))
	bad := ans.Send[1].(CommitmentSigned)
	bad.Verified = false
	_, step, err := a.Receive(bad)
	requireViolation(t, err, ErrBadSignature)
	require.Empty(t, step.Send)
}

// TestC4OneLeafPerNewCommitment checks rule C4: each turn has each node sign
// the peer's next commitment number, and so its next leaf, exactly once, the
// digests differ, and the two nodes agree on each digest.
func TestC4OneLeafPerNewCommitment(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	a, b = fullTurn(t, a, b, add)
	require.EqualValues(t, 1, a.Remote().Height)
	require.EqualValues(t, 1, b.Remote().Height)

	b, a = fullTurn(t, b, a, add)
	require.EqualValues(t, 2, a.Remote().Height)
	require.EqualValues(t, 2, b.Remote().Height)

	// Both compute the same digest for the same commitment.
	require.Equal(t, a.Local().digest(Local, true),
		b.Remote().digest(Remote, false))
	require.NotEqual(t, a.Local().digest(Local, true),
		b.Local().digest(Local, false))
}

// TestR3RevocationChecked checks rule R3: a revoke_and_ack is accepted only
// for the peer's current commitment, while one is awaited.
func TestR3RevocationChecked(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	_, _, err := a.Receive(RevokeAndAck{Height: 0})
	requireViolation(t, err, ErrUnexpectedRevocation)
	_, _, err = b.Receive(RevokeAndAck{Height: 0})
	requireViolation(t, err, ErrUnexpectedRevocation)

	a, _ = must(t)(a.Add(HashLock, testAmount))
	a, _ = must(t)(a.Sign())
	next, _, err := a.Receive(RevokeAndAck{Height: 1})
	requireViolation(t, err, ErrWrongRevocation)
	require.Equal(t, a, next)
}

// TestN1RequestRules checks rule N1: only a node in WaitIdle with no
// request outstanding may send update_noop.
func TestN1RequestRules(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	_, _, err := a.RequestTurn()
	requireRefusal(t, err, ErrHolder)

	b, s := must(t)(b.RequestTurn())
	require.Equal(t, []Message{UpdateNoop{}}, s.Send)
	require.Nil(t, s.Persist, "a request is not persisted")
	next, _, err := b.RequestTurn()
	requireRefusal(t, err, ErrRequestOutstanding)
	require.Equal(t, b, next)

	_, b2 := newPair()
	b2, _ = must(t)(b2.Receive(UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}))
	_, _, err = b2.RequestTurn()
	requireRefusal(t, err, ErrTurnInProgress)
}

// TestN2N5YieldHandsOverTurn checks rules N2 and N5: an idle holder answers
// update_noop with yield and gives up the turn, and the requester takes it.
func TestN2N5YieldHandsOverTurn(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	b, s := must(t)(b.RequestTurn())
	a, y := must(t)(a.Receive(s.Send[0]))
	require.Equal(t, []Message{Yield{}}, y.Send)
	require.Nil(t, y.Persist, "a yield is not persisted")
	require.False(t, a.HoldsTurn())

	b, s2 := must(t)(b.Receive(y.Send[0]))
	require.Nil(t, s2.Persist)
	require.True(t, b.HoldsTurn())
	require.Equal(t, PhaseHoldIdle, b.Phase())
}

// TestN3NoopIgnored checks rule N3: update_noop is ignored by a holder that
// has started its turn and by any node not holding the turn.
func TestN3NoopIgnored(t *testing.T) {
	t.Parallel()

	a, b := newPair()

	// Not holding the turn.
	next, s, err := b.Receive(UpdateNoop{})
	require.NoError(t, err)
	require.Equal(t, b, next)
	require.Empty(t, s.Send)

	// Holding, started.
	a, _ = must(t)(a.Add(HashLock, testAmount))
	next, s, err = a.Receive(UpdateNoop{})
	require.NoError(t, err)
	require.Equal(t, a, next)
	require.Empty(t, s.Send)

	// Holding, signed.
	a, _ = must(t)(a.Sign())
	next, s, err = a.Receive(UpdateNoop{})
	require.NoError(t, err)
	require.Equal(t, a, next)
	require.Empty(t, s.Send)
}

// TestN5UnexpectedYield checks rule N5: a yield is a violation unless the
// receiver is in WaitIdle with a request outstanding.
func TestN5UnexpectedYield(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	_, _, err := a.Receive(Yield{})
	requireViolation(t, err, ErrUnexpectedYield)
	_, _, err = b.Receive(Yield{})
	requireViolation(t, err, ErrUnexpectedYield, "never requested")

	// Requested, but the holder's turn began: the yield cannot follow.
	b, _ = must(t)(b.RequestTurn())
	b, _ = must(t)(b.Receive(UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}}))
	_, _, err = b.Receive(Yield{})
	requireViolation(t, err, ErrUnexpectedYield)
}

// TestG4ReestablishOutsideReconnection checks that channel_reestablish is
// not accepted as a normal message.
func TestG4ReestablishOutsideReconnection(t *testing.T) {
	t.Parallel()

	a, _ := newPair()
	_, _, err := a.Receive(ChannelReestablish{})
	requireViolation(t, err, ErrUnexpectedReestablish)
}

// TestImmutability checks that no method changes its receiver: a ledger
// kept from before a turn is equal to a fresh copy of itself after.
func TestImmutability(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	a, _ = must(t)(a.Add(HashLock, testAmount))
	a, _ = must(t)(a.Add(HashLock, testAmount))
	snapshot := a.Turn().(Building)
	before := a

	a2, _ := must(t)(before.Add(HashLock, testAmount))
	b, _ = deliver(t, b, []Message{UpdateMsg{Update{Kind: Add, ID: 0, Amount: testAmount}},
		UpdateMsg{Update{Kind: Add, ID: 1, Amount: testAmount}}})
	_, _ = fullTurn(t, before, b)
	require.Equal(t, snapshot, before.Turn())
	require.Len(t, a2.Turn().(Building).Updates, 3)

	// The value Turn returns does not alias the ledger.
	got := before.Turn().(Building)
	got.Updates[0] = Update{Kind: Fail, ID: 9}
	require.Equal(t, snapshot, before.Turn())
}

// TestStringers pins the debug names, which the transcripts use.
func TestStringers(t *testing.T) {
	t.Parallel()

	require.Equal(t, "local", Local.String())
	require.Equal(t, "remote", Remote.String())
	require.Equal(t, Local, Remote.Other())
	for s, want := range map[Status]string{Absent: "absent", Live: "live",
		Fulfilled: "fulfilled", Failed: "failed", 9: "Status(9)"} {

		require.Equal(t, want, s.String())
	}
	for k, want := range map[UpdateKind]string{Add: "add",
		Fulfill: "fulfill", Fail: "fail", 9: "UpdateKind(9)"} {

		require.Equal(t, want, k.String())
	}
	for p, want := range map[Phase]string{PhaseHoldIdle: "HoldIdle",
		PhaseBuilding: "Building", PhaseSigned: "Signed",
		PhaseRevoked: "Revoked", PhaseWaitIdle: "WaitIdle",
		PhaseFollowing: "Following", PhaseAnswered: "Answered",
		0: "Phase(0)"} {

		require.Equal(t, want, p.String())
	}
	msgs := map[Message]string{
		UpdateMsg{Update{Kind: Add, ID: 1, Amount: testAmount}}: "update_add(1,hash,1000)",
		UpdateMsg{Update{Kind: Fulfill, ID: 2}}:                 "update_fulfill(2)",
		CommitmentSigned{Height: 1, Verified: true}:             "commitment_signed(h=1 verified=true)",
		RevokeAndAck{Height: 3}:                                 "revoke_and_ack(h=3)",
		UpdateNoop{}:                                            "update_noop",
		Yield{}:                                                 "yield",
		ChannelReestablish{1, 0, true}: "channel_reestablish(next_commitment=1 " +
			"next_revocation=0 turn_unfinished=true)",
	}
	for m, want := range msgs {
		require.Equal(t, want, m.String())
	}

	for k, want := range map[LockKind]string{HashLock: "hash",
		PointLock: "point", 9: "LockKind(9)"} {

		require.Equal(t, want, k.String())
	}

	table := Table{}.with(HtlcKey{Remote, 1}, Live).
		with(HtlcKey{Local, 0}, Failed).
		set(HtlcKey{Remote, 0}, entry{status: Live, lock: PointLock})
	require.Equal(t, "{local/0=failed:hash:0 remote/0=live:point:0 "+
		"remote/1=live:hash:0}", table.String())

	err := refuse("add", ErrNotHolder)
	require.Equal(t, "add refused: the node does not hold the turn",
		err.Error())
	require.True(t, errors.Is(err, ErrNotHolder))
	v := violate(Yield{}, ErrUnexpectedYield)
	require.Equal(t, "protocol violation on yield: unexpected yield",
		v.Error())
}

// testAmount is the amount of every HTLC the tests offer, unless a test
// says otherwise.
const testAmount = 1000

// testFunding and testLimits are the channel the tests open: the same for
// both parties, so that they are their own ForPeer, with room for every
// sequence of adds a test makes.
var (
	testFunding = Funding{InitLocal: 1_000_000_000, InitRemote: 1_000_000_000}

	testLimits = Limits{
		Reserve:     PerParty{Local: 10_000, Remote: 10_000},
		Minimum:     PerParty{Local: 1, Remote: 1},
		MaxAccepted: PerParty{Local: 483, Remote: 483},
		MaxInFlight: PerParty{Local: 1_000_000_000, Remote: 1_000_000_000},
	}
)

// newTest returns a node's ledger of the channel the tests open.
func newTest(lesser bool) Ledger {
	return New(lesser, testFunding, testLimits)
}
