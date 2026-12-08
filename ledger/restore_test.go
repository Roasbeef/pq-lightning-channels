package ledger

import (
	"testing"

	"github.com/stretchr/testify/require"
)

// reconnect restores both nodes from the given persisted states, exchanges
// channel_reestablish, and returns both ledgers and plans.
func reconnect(t *testing.T, ra, rb Restored) (Ledger, SyncPlan, Ledger,
	SyncPlan) {

	t.Helper()

	a, pa, err := ra.Reestablish(rb.ChannelReestablish())
	require.NoError(t, err)
	b, pb, err := rb.Reestablish(ra.ChannelReestablish())
	require.NoError(t, err)

	return a, pa, b, pb
}

// turnPoints runs one turn of A's with one add and returns the persisted
// state of each node after each of its writes, starting with the state
// before the turn: A's H0 to H3 and B's O0, O2 and O5 in the spec's names.
func turnPoints(t *testing.T) ([]Restored, []Restored, []Message) {
	t.Helper()

	a, b := newPair()
	as := []Restored{a.Restore()}
	bs := []Restored{b.Restore()}

	a, s1 := must(t)(a.Add())
	a, s2 := must(t)(a.Sign())
	as = append(as, *s2.Persist)
	sig := s2.Send[0]

	b, _ = must(t)(b.Receive(s1.Send[0]))
	b, s3 := must(t)(b.Receive(sig))
	bs = append(bs, *s3.Persist)

	a, s4 := must(t)(a.Receive(s3.Send[0]))
	as = append(as, *s4.Persist)
	a, s5 := must(t)(a.Receive(s3.Send[1]))
	as = append(as, *s5.Persist)

	_, s6 := must(t)(b.Receive(s5.Send[0]))
	bs = append(bs, *s6.Persist)

	return as, bs, []Message{s1.Send[0], sig, s3.Send[0], s3.Send[1],
		s5.Send[0]}
}

// TestE2ReestablishFields checks rule E2: the two BOLT 2 counters and
// turn_unfinished, which is set exactly in Signed and Revoked.
func TestE2ReestablishFields(t *testing.T) {
	t.Parallel()

	as, bs, _ := turnPoints(t)
	want := []ChannelReestablish{
		{1, 0, false}, {1, 0, true}, {1, 1, true}, {2, 1, false},
	}
	for i, r := range as {
		require.Equal(t, want[i], r.ChannelReestablish(), "A point %d",
			i)
	}
	require.Equal(t, ChannelReestablish{2, 0, false},
		bs[1].ChannelReestablish())
}

// TestE3ReplayUnreceivedTurn checks rule E3, the case (H1, O0): the peer
// never received the holder's commitment_signed, so its reestablish looks
// like rest. Only turn_unfinished tells it the turn is the holder's. The
// holder replays the same updates and the same signature, with the same
// leaf.
func TestE3ReplayUnreceivedTurn(t *testing.T) {
	t.Parallel()

	as, bs, sent := turnPoints(t)

	// B is the greater node id, so without the field it would wait anyway;
	// test the case where it matters too by swapping roles below.
	a, pa, b, pb := reconnect(t, as[1], bs[0])
	require.Equal(t, ReplayTurn{Updates: []Update{{Add, 0}},
		Sig: sent[1].(CommitmentSigned)}, pa)
	require.Equal(t, []Message{sent[0], sent[1]}, pa.Messages())
	require.Equal(t, Await{}, pb)
	require.Nil(t, pb.Messages())
	require.Equal(t, PhaseSigned, a.Phase())
	require.Equal(t, PhaseWaitIdle, b.Phase())
	require.EqualValues(t, 2, a.NextLeaf(), "no new leaf is spent")

	// The replay completes the turn.
	b, back := deliver(t, b, pa.Messages())
	a, fin := deliver(t, a, back)
	b, _ = deliver(t, b, fin)
	require.Equal(t, PhaseWaitIdle, a.Phase())
	require.Equal(t, PhaseHoldIdle, b.Phase())
}

// TestE3GreaterHolder checks that turn_unfinished decides the turn when the
// unfinished turn belongs to the greater node id: without it, the lesser
// node would take the turn by rule E6 while the greater one replays.
func TestE3GreaterHolder(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	a, b = fullTurn(t, a, b, add)

	// B holds the turn, adds and signs; A never receives it.
	b, _ = must(t)(b.Add())
	b, _ = must(t)(b.Sign())

	ra, rb := a.Restore(), b.Restore()
	a2, pa, b2, pb := reconnect(t, ra, rb)
	require.Equal(t, Await{}, pa)
	require.IsType(t, ReplayTurn{}, pb)
	require.False(t, a2.HoldsTurn())
	require.True(t, b2.HoldsTurn())

	// The same exchange with the field cleared gives both nodes the turn,
	// which is the failure the field exists to prevent.
	cr := rb.ChannelReestablish()
	cr.TurnUnfinished = false
	a3, _, err := ra.Reestablish(cr)
	require.NoError(t, err)
	require.True(t, a3.HoldsTurn())
}

// TestE4ResendAnswer checks rule E4: the responder resends whichever of its
// revoke_and_ack and commitment_signed the holder lacks, with the original
// leaf.
func TestE4ResendAnswer(t *testing.T) {
	t.Parallel()

	as, bs, sent := turnPoints(t)
	raa := sent[2].(RevokeAndAck)
	sig := sent[3].(CommitmentSigned)

	// (H1, O2): A has neither.
	_, pa, b, pb := reconnect(t, as[1], bs[1])
	require.Equal(t, Await{}, pa)
	require.Equal(t, ResendAnswer{Revocation: &raa, Sig: &sig}, pb)
	require.Equal(t, []Message{raa, sig}, pb.Messages())
	require.Equal(t, PhaseAnswered, b.Phase())

	// (H2, O2): A has the revocation only.
	a, pa, _, pb := reconnect(t, as[2], bs[1])
	require.Equal(t, Await{}, pa)
	require.Equal(t, ResendAnswer{Sig: &sig}, pb)
	require.Equal(t, PhaseRevoked, a.Phase())
	_, fin := deliver(t, a, pb.Messages())
	require.Len(t, fin, 1)

	// An answer the peer has in full: nothing to resend.
	plan := ResendAnswer{Revocation: &raa}
	require.Equal(t, []Message{raa}, plan.Messages())
}

// TestE5ResendFinalRevocation checks rule E5, the case (H3, O2): the holder
// resends the revoke_and_ack that ends its turn, which hands the peer the
// turn.
func TestE5ResendFinalRevocation(t *testing.T) {
	t.Parallel()

	as, bs, sent := turnPoints(t)
	a, pa, b, pb := reconnect(t, as[3], bs[1])
	require.Equal(t, ResendRevocation{Revocation: sent[4].(RevokeAndAck)},
		pa)
	require.Equal(t, []Message{sent[4]}, pa.Messages())
	require.Equal(t, Await{}, pb)
	require.Equal(t, PhaseWaitIdle, a.Phase(), "A is the lesser node id "+
		"but its turn is ending")
	b, _ = deliver(t, b, pa.Messages())
	require.Equal(t, PhaseHoldIdle, b.Phase())
}

// TestE6RestGoesToLesser checks rule E6: with no turn unfinished, the
// lesser node id holds the turn, even if the greater one held it before.
func TestE6RestGoesToLesser(t *testing.T) {
	t.Parallel()

	as, bs, _ := turnPoints(t)
	a, pa, b, pb := reconnect(t, as[3], bs[2])
	require.Equal(t, Resume{}, pa)
	require.Equal(t, Resume{}, pb)
	require.Nil(t, pa.Messages())
	require.True(t, a.HoldsTurn())
	require.False(t, b.HoldsTurn())
}

// TestE7CannotSync checks rule E7: every combination of persisted states
// that no run of the protocol produces is refused with ErrCannotSync, and
// every combination it does produce is accepted.
func TestE7CannotSync(t *testing.T) {
	t.Parallel()

	as, bs, _ := turnPoints(t)

	// The pairs a run can reach, by index into as and bs.
	reachable := map[[2]int]bool{
		{0, 0}: true, {1, 0}: true, {1, 1}: true, {2, 1}: true,
		{3, 1}: true, {3, 2}: true,
	}
	for i, ra := range as {
		for j, rb := range bs {
			_, _, errA := ra.Reestablish(rb.ChannelReestablish())
			_, _, errB := rb.Reestablish(ra.ChannelReestablish())
			if reachable[[2]int{i, j}] {
				require.NoError(t, errA, "A at %d, B at %d", i, j)
				require.NoError(t, errB, "A at %d, B at %d", i, j)
				continue
			}

			if errA == nil && errB == nil {
				t.Fatalf("A at %d, B at %d: both accepted", i, j)
			}
		}
	}

	// Each refusal branch, by hand: a peer that claims an unfinished turn
	// while we have one of our own.
	cr := as[0].ChannelReestablish()
	cr.TurnUnfinished = true
	for _, r := range as[1:3] {
		_, _, err := r.Reestablish(cr)
		requireViolation(t, err, ErrCannotSync)
	}

	// A holder whose peer expects a revocation from it that does not
	// exist: no honest peer sends this, since the holder could only have
	// taken the turn after the peer had its last revocation.
	_, _, err := as[1].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 1, NextRevocationNumber: 7,
	})
	requireViolation(t, err, ErrCannotSync)

	// A revoked holder whose peer also claims an unfinished turn, or
	// expects a revocation that does not exist.
	_, _, err = as[2].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 2, NextRevocationNumber: 0,
		TurnUnfinished: true,
	})
	requireViolation(t, err, ErrCannotSync)
	_, _, err = as[2].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 2, NextRevocationNumber: 7,
	})
	requireViolation(t, err, ErrCannotSync)

	// A revoked holder whose peer never received its commitment_signed,
	// which cannot be: the peer's revocation answered it.
	_, _, err = as[2].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 1, NextRevocationNumber: 0,
	})
	requireViolation(t, err, ErrCannotSync)

	// An answered responder whose peer expects a commitment number it
	// never signed.
	_, _, err = bs[1].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 5, NextRevocationNumber: 1,
		TurnUnfinished: true,
	})
	requireViolation(t, err, ErrCannotSync)

	// An answered responder whose peer expects a revocation that is
	// neither the last one nor the one before it.
	_, _, err = bs[1].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 1, NextRevocationNumber: 7,
		TurnUnfinished: true,
	})
	requireViolation(t, err, ErrCannotSync)

	// A peer that expects a commitment from us that we never signed.
	_, _, err = as[0].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 2,
	})
	requireViolation(t, err, ErrCannotSync)

	// A peer that claims an unfinished turn while we owe it a revocation.
	_, _, err = as[3].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 2, NextRevocationNumber: 0,
		TurnUnfinished: true,
	})
	requireViolation(t, err, ErrCannotSync)

	// A peer that expects a revocation we never sent.
	_, _, err = as[0].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 1, NextRevocationNumber: 5,
	})
	requireViolation(t, err, ErrCannotSync)

	// An answered responder whose peer claims a finished turn but lacks
	// part of the answer.
	_, _, err = bs[1].Reestablish(ChannelReestablish{
		NextCommitmentNumber: 1, NextRevocationNumber: 1,
	})
	requireViolation(t, err, ErrCannotSync)
}

// TestRestoreDropsUnsigned checks rule E1: updates of a turn that was never
// signed are not persisted, on either side.
func TestRestoreDropsUnsigned(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	a, s := must(t)(a.Add())
	b, _ = deliver(t, b, s.Send)
	require.True(t, a.Restore().Equal(New(true).Restore()))
	require.True(t, b.Restore().Equal(New(false).Restore()))
	require.Equal(t, AtRest{}, a.Restore().Turn())

	// The accessors return what was persisted.
	as, bs, _ := turnPoints(t)
	require.IsType(t, HolderSigned{}, as[1].Turn())
	require.IsType(t, HolderRevoked{}, as[2].Turn())
	require.IsType(t, ResponderAnswered{}, bs[1].Turn())
	require.EqualValues(t, 1, as[3].Local().Height)
	require.EqualValues(t, 1, as[3].Remote().Height)
	require.EqualValues(t, 2, as[3].NextLeaf())
	require.False(t, as[1].Equal(as[2]))
	require.False(t, as[2].Equal(bs[1]))
	require.True(t, bs[1].Equal(bs[1]))
}
