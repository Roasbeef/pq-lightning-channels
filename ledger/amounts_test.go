package ledger

import (
	"errors"
	"math"
	"testing"

	"github.com/stretchr/testify/require"
)

// looseLimits bound nothing in the cases below: no reserve, no minimum, and
// room for any count and value. They are Limits.loose in Bounds.lean.
var looseLimits = Limits{
	MaxAccepted: PerParty{Local: 100, Remote: 100},
	MaxInFlight: PerParty{Local: 1000, Remote: 1000},
}

// requireCannotAfford checks that err is the bound's refusal, if local, or
// its violation, if not.
func requireCannotAfford(t *testing.T, err error, local bool) {
	t.Helper()

	require.ErrorIs(t, err, ErrCannotAfford)
	if local {
		var r *Refusal
		require.True(t, errors.As(err, &r), "%v", err)
	} else {
		var v *Violation
		require.True(t, errors.As(err, &v), "%v", err)
	}
}

// TestOfferBound checks each test of the bound on an offer, on a local add
// and on a received one. Each case is one of the refuses_* theorems of
// Bounds.lean: one test of offerOK refuses it and every other test accepts
// it, so each case fails when its test is removed.
func TestOfferBound(t *testing.T) {
	t.Parallel()

	with := func(f func(*Limits)) Limits {
		lim := looseLimits
		f(&lim)

		return lim
	}
	cases := []struct {
		name   string
		init   uint64
		lim    Limits
		amount uint64
		ok     bool
	}{
		// accepts_add.
		{"affordable", 1, looseLimits, 1, true},

		// refuses_negative: an opening balance of 0 cannot pay 1,
		// even with no reserve.
		{"negative", 0, looseLimits, 1, false},

		// refuses_zero.
		{"zero", 1, looseLimits, 0, false},

		// refuses_below_minimum.
		{"below minimum", 5, with(func(l *Limits) {
			l.Minimum = PerParty{2, 2}
		}), 1, false},

		// The minimum itself is allowed.
		{"at minimum", 5, with(func(l *Limits) {
			l.Minimum = PerParty{2, 2}
		}), 2, true},

		// refuses_reserve.
		{"reserve", 1, with(func(l *Limits) {
			l.Reserve = PerParty{1, 1}
		}), 1, false},

		// The reserve may be met exactly.
		{"at reserve", 2, with(func(l *Limits) {
			l.Reserve = PerParty{1, 1}
		}), 1, true},

		// refuses_count.
		{"count", 5, with(func(l *Limits) {
			l.MaxAccepted = PerParty{0, 0}
		}), 1, false},

		// refuses_in_flight.
		{"in flight", 5, with(func(l *Limits) {
			l.MaxInFlight = PerParty{0, 0}
		}), 1, false},

		// The value in flight may be met exactly.
		{"at in flight", 5, with(func(l *Limits) {
			l.MaxInFlight = PerParty{3, 3}
		}), 3, true},

		// An amount whose sum with the balance would wrap a uint64.
		{"wraps", 5, with(func(l *Limits) {
			l.MaxInFlight = PerParty{math.MaxUint64, math.MaxUint64}
		}), math.MaxUint64, false},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()

			// The lesser node offers, from an opening balance of
			// c.init.
			f := Funding{InitLocal: c.init}
			a := New(true, f, c.lim)
			_, s, err := a.Add(HashLock, c.amount)
			if c.ok {
				require.NoError(t, err)
				require.Equal(t, []Message{UpdateMsg{Update{
					Kind: Add, Amount: c.amount}}}, s.Send)
			} else {
				requireCannotAfford(t, err, true)
				require.Empty(t, s.Send)
			}

			// The other node receives the same add, with the
			// same channel from its side
			// (refuses_negative_received).
			b := New(false, f.ForPeer(), c.lim.ForPeer())
			next, _, err := b.Receive(UpdateMsg{Update{Kind: Add,
				Amount: c.amount}})
			if c.ok {
				require.NoError(t, err)
				require.Equal(t, PhaseFollowing, next.Phase())
			} else {
				requireCannotAfford(t, err, false)
				require.Equal(t, b, next)
			}
		})
	}
}

// TestOfferBoundPerParty checks that each limit is read for the party that
// offers: the node's own value bounds its adds, and the peer's value bounds
// the peer's.
func TestOfferBoundPerParty(t *testing.T) {
	t.Parallel()

	// Each limit, set to refuse an add of 1 from a balance of 10 for
	// the local party only.
	strict := []Limits{
		{Reserve: PerParty{Local: 10}},
		{Minimum: PerParty{Local: 2}},
		{MaxAccepted: PerParty{Local: 0, Remote: 100}},
		{MaxInFlight: PerParty{Local: 0, Remote: 1000}},
	}
	f := Funding{InitLocal: 10, InitRemote: 10}
	for i, s := range strict {
		lim := looseLimits
		lim.Reserve, lim.Minimum = s.Reserve, s.Minimum
		if s.MaxAccepted != (PerParty{}) {
			lim.MaxAccepted = s.MaxAccepted
		}
		if s.MaxInFlight != (PerParty{}) {
			lim.MaxInFlight = s.MaxInFlight
		}

		// The node's own add meets the strict value; the peer's
		// meets the loose one.
		_, _, err := New(true, f, lim).Add(HashLock, 1)
		requireCannotAfford(t, err, true)
		_, _, err = New(false, f, lim).Receive(UpdateMsg{Update{
			Kind: Add, Amount: 1}})
		require.NoError(t, err, "limit %d", i)

		// With the parties exchanged, the other way round.
		_, _, err = New(true, f, lim.ForPeer()).Add(HashLock, 1)
		require.NoError(t, err, "limit %d", i)
		_, _, err = New(false, f, lim.ForPeer()).Receive(UpdateMsg{
			Update{Kind: Add, Amount: 1}})
		requireCannotAfford(t, err, false)
	}
}

// addAmount returns the Add command for an HTLC of the given amount.
func addAmount(amount uint64) func(Ledger) (Ledger, Step, error) {
	return func(l Ledger) (Ledger, Step, error) {
		return l.Add(HashLock, amount)
	}
}

// TestOfferBoundOverTurn checks that the bound counts the turn's earlier
// updates: adds already in the turn count toward the reserve, the count and
// the value in flight, and a fulfill earlier in the turn pays the sender
// before its add.
func TestOfferBoundOverTurn(t *testing.T) {
	t.Parallel()

	// Two adds of 3 from a balance of 5: the second leaves -1.
	a := New(true, Funding{InitLocal: 5}, looseLimits)
	a, _ = must(t)(a.Add(HashLock, 3))
	_, _, err := a.Add(HashLock, 3)
	requireCannotAfford(t, err, true)

	// A count of 1, then a second add.
	lim := looseLimits
	lim.MaxAccepted = PerParty{1, 1}
	a = New(true, Funding{InitLocal: 5}, lim)
	a, _ = must(t)(a.Add(HashLock, 1))
	_, _, err = a.Add(HashLock, 1)
	requireCannotAfford(t, err, true)

	// A value in flight of 3, then 2 and 2.
	lim = looseLimits
	lim.MaxInFlight = PerParty{3, 3}
	a = New(true, Funding{InitLocal: 5}, lim)
	a, _ = must(t)(a.Add(HashLock, 2))
	_, _, err = a.Add(HashLock, 2)
	requireCannotAfford(t, err, true)

	// The same on the receiving side: B accepts A's first add of 3 and
	// fails the channel on the second.
	b := New(false, Funding{InitRemote: 5}, looseLimits)
	b, _ = must(t)(b.Receive(UpdateMsg{Update{Kind: Add, Amount: 3}}))
	_, _, err = b.Receive(UpdateMsg{Update{Kind: Add, ID: 1, Amount: 3}})
	requireCannotAfford(t, err, false)

	// A opens with 4 and B with nothing. A pays B 4 by an HTLC that B
	// fulfills, and in the same turn B offers 4 of its own, which only
	// the fulfill pays for. A accepts the turn.
	f := Funding{InitLocal: 4}
	a = New(true, f, looseLimits)
	b = New(false, f.ForPeer(), looseLimits)
	a, b = fullTurn(t, a, b, addAmount(4))
	_, _, err = b.Add(HashLock, 4)
	requireCannotAfford(t, err, true)
	b, a = fullTurn(t, b, a, fulfill(0), addAmount(4))
	require.Equal(t, uint64(0), b.Funding().Balance(b.Local().Table, Local))
	require.Equal(t, uint64(0), a.Funding().Balance(a.Local().Table, Local))
	require.Equal(t, uint64(4), a.Local().Table.locked(Remote))
}

// TestOfferBoundWrappedSums checks that the reserve test reads the sender's
// balance and not the sums it is made of. A table keeps every fulfilled
// HTLC, so after 2^64 millisatoshis of settlement what the peer has paid
// the node wraps while what the node has sent need not. Here the node opened
// with nothing, the peer has paid it 2^64 + 10 and it has sent 2^64 - 1, so
// its balance is 11, and an add of 5 with a reserve of 6 is affordable. A
// test that adds the opening balance to the wrapped payments sees 10 against
// 2^64 - 1 sent, and refuses it.
func TestOfferBoundWrappedSums(t *testing.T) {
	t.Parallel()

	const half = uint64(1) << 63
	var tbl Table
	for i, e := range []struct {
		offerer Party
		amount  uint64
	}{
		{Remote, half}, {Remote, half}, {Remote, 10},
		{Local, half}, {Local, half - 1},
	} {
		tbl = tbl.set(HtlcKey{Offerer: e.offerer, ID: uint64(i)},
			entry{status: Fulfilled, amount: e.amount})
	}
	require.Equal(t, uint64(10), tbl.paid(Remote))
	require.Equal(t, uint64(math.MaxUint64), tbl.out(Local))

	lim := looseLimits
	lim.Reserve = PerParty{Local: 6, Remote: 6}
	l := New(true, Funding{}, lim)
	l.local.Table = tbl
	require.Equal(t, uint64(11), l.funding.Balance(tbl, Local))

	require.True(t, l.offerOK(Local, nil, Update{Kind: Add, Amount: 5}))
	require.False(t, l.offerOK(Local, nil, Update{Kind: Add, Amount: 6}))
}

// TestOfferBoundAfterProtocolChecks checks that the bound is applied after
// the protocol's own checks, as execA applies it after the ledger's step: an
// add that breaks both reports the protocol's reason.
func TestOfferBoundAfterProtocolChecks(t *testing.T) {
	t.Parallel()

	a, b := newPair()
	_, _, err := b.Add(HashLock, 0)
	requireRefusal(t, err, ErrNotHolder, "add")
	_, _, err = b.Receive(UpdateMsg{Update{Kind: Add, ID: 1}})
	requireViolation(t, err, ErrBadHtlcID, "update_add(1,hash,0)")
	_, _, err = a.Receive(UpdateMsg{Update{Kind: Add}})
	requireViolation(t, err, ErrOutOfTurn, "update_add(0,hash,0)")
}

// TestCovers checks the overflow-free comparison the bound is stated with,
// including the cases no reachable state reaches: a balance already short
// of what was offered, and sums past a uint64.
func TestCovers(t *testing.T) {
	t.Parallel()

	const top = math.MaxUint64
	for _, c := range []struct {
		have, used, amt, keep uint64
		want                  bool
	}{
		{10, 3, 4, 3, true},
		{10, 3, 4, 4, false},
		{10, 3, 8, 0, false},
		{10, 11, 0, 0, false},
		{top, 0, top, 0, true},
		{top, 1, top, 0, false},
		{top, 0, top, 1, false},
		{top - 1, 1, 1, top, false},
		{0, 0, 0, 0, true},
	} {
		require.Equal(t, c.want, covers(c.have, c.used, c.amt, c.keep),
			"%+v", c)
	}
}

// TestAmountsRestore checks that the funding and the limits survive a write
// and a restart, and that two persisted states that differ only in them are
// different states.
func TestAmountsRestore(t *testing.T) {
	t.Parallel()

	f := Funding{InitLocal: 7, InitRemote: 3}
	lim := looseLimits
	lim.Reserve = PerParty{Local: 2, Remote: 1}
	a := New(true, f, lim)
	b := New(false, f.ForPeer(), lim.ForPeer())

	l, _, err := a.Restore().Reestablish(b.Restore().ChannelReestablish())
	require.NoError(t, err)
	require.Equal(t, f, l.Funding())
	require.Equal(t, lim, l.Limits())

	// The restarted node still applies its reserve: 5 leaves 2, and 6
	// would leave 1.
	_, _, err = l.Add(HashLock, 6)
	requireCannotAfford(t, err, true)
	_, _, err = l.Add(HashLock, 5)
	require.NoError(t, err)

	require.False(t, a.Restore().Equal(New(true, f.ForPeer(), lim).Restore()))
	require.False(t, a.Restore().Equal(New(true, f, lim.ForPeer()).Restore()))
}
