package ledger

import (
	"testing"

	"github.com/stretchr/testify/require"
)

// This file tests the lock kind of an entry: that it is part of what a
// commitment is, that both nodes agree on it, and that it survives every
// path an entry takes. No rule of the turn protocol depends on it, so these
// tests check only that it is carried and compared.

// addWith returns the Add command for a lock kind.
func addWith(lock LockKind) func(Ledger) (Ledger, Step, error) {
	return func(l Ledger) (Ledger, Step, error) { return l.Add(lock, testAmount) }
}

// TestAmountInDigest checks that two commitments that differ only in the
// amount of one entry are different commitments with different digests,
// for either owner and either node, and that the amount outlives the
// entry's removal.
func TestAmountInDigest(t *testing.T) {
	t.Parallel()

	k := HtlcKey{Offerer: Remote, ID: 0}
	one := Commitment{Height: 1, Table: Table{}.set(k,
		entry{status: Live, amount: 1})}
	two := Commitment{Height: 1, Table: Table{}.set(k,
		entry{status: Live, amount: 2})}

	require.False(t, one.Equal(two))
	for _, owner := range []Party{Local, Remote} {
		for _, lesser := range []bool{true, false} {
			require.NotEqual(t, one.digest(owner, lesser),
				two.digest(owner, lesser), "owner %v lesser %v",
				owner, lesser)
		}
	}

	for _, s := range []Status{Fulfilled, Failed} {
		require.Equal(t, uint64(2), two.Table.with(k, s).Amount(k))
		require.NotEqual(t,
			Commitment{Height: 2, Table: one.Table.with(k, s)}.
				digest(Local, true),
			Commitment{Height: 2, Table: two.Table.with(k, s)}.
				digest(Local, true))
	}
}

// TestLockKindInDigest checks that two commitments that differ only in the
// lock kind of one entry are different commitments with different digests,
// for either owner and either node.
func TestLockKindInDigest(t *testing.T) {
	t.Parallel()

	k := HtlcKey{Offerer: Remote, ID: 0}
	hash := Commitment{Height: 1, Table: Table{}.set(k,
		entry{status: Live, lock: HashLock})}
	point := Commitment{Height: 1, Table: Table{}.set(k,
		entry{status: Live, lock: PointLock})}

	require.False(t, hash.Equal(point))
	require.False(t, hash.Table.Equal(point.Table))
	for _, owner := range []Party{Local, Remote} {
		for _, lesser := range []bool{true, false} {
			require.NotEqual(t, hash.digest(owner, lesser),
				point.digest(owner, lesser), "owner %v lesser %v",
				owner, lesser)
		}
	}

	// The lock outlives the entry's removal: a fulfilled HTLC and a
	// fulfilled PTLC are still different commitments.
	require.NotEqual(t,
		Commitment{Height: 2, Table: hash.Table.with(k, Fulfilled)}.
			digest(Local, true),
		Commitment{Height: 2, Table: point.Table.with(k, Fulfilled)}.
			digest(Local, true))
	require.Equal(t, PointLock, point.Table.with(k, Fulfilled).Lock(k))
}

// TestLockKindMixedTable runs turns of both nodes that add both kinds and
// remove one of each, and checks that the two nodes hold the same entries
// with the same lock kinds and compute the same digest for each commitment.
func TestLockKindMixedTable(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	a, b = fullTurn(t, a, b, addWith(HashLock), addWith(PointLock))
	b, a = fullTurn(t, b, a, addWith(PointLock))

	// A holds the turn again and fulfills B's PTLC. B, in its next turn,
	// fulfills A's PTLC and fails A's HTLC.
	a, b = fullTurn(t, a, b, fulfill(0))
	b, a = fullTurn(t, b, a, fulfill(1),
		func(l Ledger) (Ledger, Step, error) { return l.Fail(0) })

	want := map[HtlcKey]entry{
		{Local, 0}:  {Failed, HashLock, testAmount},
		{Local, 1}:  {Fulfilled, PointLock, testAmount},
		{Remote, 0}: {Fulfilled, PointLock, testAmount},
	}
	for k, e := range want {
		require.Equal(t, e.status, a.Local().Table.Status(k), "%v", k)
		require.Equal(t, e.lock, a.Local().Table.Lock(k), "%v", k)
		require.Equal(t, e.amount, a.Local().Table.Amount(k), "%v", k)

		// B names the same entry from the other side.
		kb := HtlcKey{Offerer: k.Offerer.Other(), ID: k.ID}
		require.Equal(t, e.status, b.Local().Table.Status(kb), "%v", k)
		require.Equal(t, e.lock, b.Local().Table.Lock(kb), "%v", k)
		require.Equal(t, e.amount, b.Local().Table.Amount(kb), "%v", k)
	}

	// Each node's view of a commitment has the digest the other node
	// computes for it as its own.
	require.Equal(t, a.Local().digest(Local, true),
		b.Remote().digest(Remote, false))
	require.Equal(t, b.Local().digest(Local, false),
		a.Remote().digest(Remote, true))
	require.Equal(t, Digest("owner=first h=4 {first/0=failed:hash:1000 "+
		"first/1=fulfilled:point:1000 second/0=fulfilled:point:1000}"),
		a.Local().digest(Local, true))
}

// TestLockKindRestoreAndReplay checks that the lock kind survives a write
// and a restart: in the turn's persisted updates, in the commitment_signed
// that a replay retransmits, and in a persisted table.
func TestLockKindRestoreAndReplay(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	a, s1 := must(t)(a.Add(PointLock, testAmount))
	a, s2 := must(t)(a.Sign())
	require.Equal(t, UpdateMsg{Update{Kind: Add, ID: 0, Lock: PointLock, Amount: testAmount}},
		s1.Send[0])

	// B never received the turn. On reconnection A replays it as it was.
	ra, rb := *s2.Persist, b.Restore()
	a, pa, b, _ := reconnect(t, ra, rb)
	replay, ok := pa.(ReplayTurn)
	require.True(t, ok)
	require.Equal(t, []Update{{Kind: Add, ID: 0, Lock: PointLock, Amount: testAmount}},
		replay.Updates)
	require.Equal(t, s2.Send[0], replay.Sig)
	require.Equal(t, append(s1.Send, s2.Send...), pa.Messages())

	// The replayed turn completes, and the PTLC is on both disks.
	b, back := deliver(t, b, pa.Messages())
	a, final := deliver(t, a, back)
	b, _ = deliver(t, b, final)
	k := HtlcKey{Offerer: Local, ID: 0}
	require.Equal(t, PointLock, a.Restore().Local().Table.Lock(k))
	require.Equal(t, PointLock, a.Restore().Remote().Table.Lock(k))
	kb := HtlcKey{Offerer: Remote, ID: 0}
	require.Equal(t, PointLock, b.Restore().Local().Table.Lock(kb))

	// A restart from those disks keeps it.
	a2, _, b2, _ := reconnect(t, a.Restore(), b.Restore())
	require.Equal(t, PointLock, a2.Local().Table.Lock(k))
	require.Equal(t, PointLock, b2.Local().Table.Lock(kb))
	require.True(t, a2.Local().Equal(a.Local()))
}
