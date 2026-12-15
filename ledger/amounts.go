package ledger

// This file holds the amounts of a channel and BOLT 2's bound on what a node
// offers. The turn protocol's rules never read an amount; the bound is a
// separate test that an add must also pass, which is why it lives apart from
// the rules in ledger.go. It is the Go form of the layer in
// docs/formal/lean/PqChannels/Ledger/Bounds.lean, under the same names:
// Funding, Limits, the balance and offerOK. Every amount is in
// millisatoshis.

// Funding is what each party had in the channel when it opened, before any
// HTLC. It is Funding in the Lean model, less the amount of each HTLC, which
// the ledger keeps in the table entry the add created.
//
// The two balances add up to the channel's capacity, which must fit in a
// uint64. The largest capacity Bitcoin allows, 21 million bitcoin, is about
// 2.1e18 millisatoshis, below the 1.8e19 a uint64 holds. The bound on offers
// keeps every balance not negative, so a balance and what is locked in live
// HTLCs are each at most the capacity. The sums of fulfilled HTLCs are not:
// a table keeps every fulfilled entry, so paid and out grow with everything
// the channel has ever settled, and they wrap once that total passes 2^64
// millisatoshis. Only Balance reads them, and offerOK reads only Balance.
// Balance is exact modulo 2^64, so it is exact whenever the true balance is
// in [0, 2^64), however far paid and out have wrapped.
type Funding struct {
	// InitLocal is the node's opening balance.
	InitLocal uint64

	// InitRemote is the peer's opening balance.
	InitRemote uint64
}

// Init returns a party's opening balance.
func (f Funding) Init(p Party) uint64 {
	if p == Local {
		return f.InitLocal
	}

	return f.InitRemote
}

// ForPeer returns the same funding as the peer's ledger holds it, with the
// parties exchanged.
func (f Funding) ForPeer() Funding {
	return Funding{InitLocal: f.InitRemote, InitRemote: f.InitLocal}
}

// Balance returns a party's balance in a commitment with the given table:
// its opening balance, plus what the other party's fulfilled HTLCs paid it,
// less what it offered and has not had failed back. It is Funding.balance
// in the Lean model. The sum is formed in uint64, so it is the Lean
// balance modulo 2^64: exact when the true balance is in [0, 2^64), even
// when paid and out have wrapped. The bound on offers keeps it not negative
// in every table of a reachable state, which is the theorem
// ainv_reachableA, and it is at most the capacity, which fits. For a
// table whose true balance is negative, which no reachable state holds, the
// result wraps to a large value and is not meaningful.
func (f Funding) Balance(t Table, p Party) uint64 {
	return f.Init(p) + t.paid(p.Other()) - t.out(p)
}

// PerParty is one value for each party, relative to the node the ledger
// belongs to.
type PerParty struct {
	// Local is the node's value.
	Local uint64

	// Remote is the peer's value.
	Remote uint64
}

// Of returns a party's value.
func (v PerParty) Of(p Party) uint64 {
	if p == Local {
		return v.Local
	}

	return v.Remote
}

// swap returns the values with the parties exchanged.
func (v PerParty) swap() PerParty {
	return PerParty{Local: v.Remote, Remote: v.Local}
}

// Limits are the values BOLT 2 bounds an offer by, each announced when the
// channel opens by the node that receives the offers, and each indexed by
// the party that makes them. It is Limits in the Lean model, field for
// field. The spec of this channel type leaves amounts out (document 1,
// section 11, and appendix B), so the ledger takes every value as given and
// chooses none.
type Limits struct {
	// Reserve is what a party must keep in its balance after an offer:
	// channel_reserve_satoshis, in millisatoshis.
	Reserve PerParty

	// Minimum is the least amount a party may offer: htlc_minimum_msat.
	Minimum PerParty

	// MaxAccepted is the most live HTLCs a party may have offered:
	// max_accepted_htlcs.
	MaxAccepted PerParty

	// MaxInFlight is the most a party's live HTLCs may add up to:
	// max_htlc_value_in_flight_msat.
	MaxInFlight PerParty
}

// ForPeer returns the same limits as the peer's ledger holds them, with the
// parties exchanged.
func (l Limits) ForPeer() Limits {
	return Limits{
		Reserve:     l.Reserve.swap(),
		Minimum:     l.Minimum.swap(),
		MaxAccepted: l.MaxAccepted.swap(),
		MaxInFlight: l.MaxInFlight.swap(),
	}
}

// sum returns the sum of the amounts of the party's entries that are live,
// if live is set, or fulfilled, if fulfilled is set.
func (t Table) sum(p Party, live, fulfilled bool) uint64 {
	var n uint64
	for k, e := range t.m {
		if k.Offerer != p {
			continue
		}
		if live && e.status == Live || fulfilled && e.status == Fulfilled {
			n += e.amount
		}
	}

	return n
}

// out returns what has left a party's balance: its live and fulfilled
// entries. It is Funding.out in the Lean model.
func (t Table) out(p Party) uint64 {
	return t.sum(p, true, true)
}

// locked returns what is locked in a party's live entries. It is
// Funding.locked in the Lean model.
func (t Table) locked(p Party) uint64 {
	return t.sum(p, true, false)
}

// paid returns what a party's fulfilled entries paid the other party. It is
// Funding.paid in the Lean model.
func (t Table) paid(p Party) uint64 {
	return t.sum(p, false, true)
}

// liveCount returns the number of a party's live entries. It is
// Table.liveCount in the Lean model.
func (t Table) liveCount(p Party) uint64 {
	var n uint64
	for k, e := range t.m {
		if k.Offerer == p && e.status == Live {
			n++
		}
	}

	return n
}

// covers reports whether have is at least used + amt + keep, without
// forming the sum, which could overflow when amt comes from the peer.
func covers(have, used, amt, keep uint64) bool {
	return used <= have && amt <= have-used && keep <= have-used-amt
}

// offerOK is the bound on an offer, offerOk in the Lean model: an update u
// that the sender appends to the given updates of a turn passes when it is
// not an add, or when its amount is positive and at least the sender's
// minimum, the sender's balance after it is at least the sender's reserve,
// and the sender's live HTLCs after it are within the count and the value in
// flight. The table is the node's own commitment with the turn's updates so
// far, which is the table both commitments hold when the turn ends.
//
// The Lean model states each test on the table after u. An add by the
// sender changes only the sender's own column: it adds one live entry of
// u's amount, so its balance falls by the amount, its live count rises by
// one and its value in flight rises by the amount, and the other party's
// payments to it are unchanged. The tests below are the Lean model's,
// stated on the table before u in those terms.
//
// The reserve test reads the sender's balance, not the sums it is made of,
// since those wrap after 2^64 millisatoshis of settlement while the balance
// does not. It agrees with the Lean model whenever the sender's balance
// before u is not negative, which ainv_reachableA proves of every
// reachable state's tables. From a table with a negative balance, which no
// reachable state holds, Balance wraps to a large value and the test would
// pass an add the Lean model refuses.
func (l Ledger) offerOK(sender Party, updates []Update, u Update) bool {
	if u.Kind != Add {
		return true
	}

	t := l.local.Table.apply(sender, updates)
	switch {
	case u.Amount == 0:
		return false

	case u.Amount < l.limits.Minimum.Of(sender):
		return false

	case !covers(l.funding.Balance(t, sender), 0, u.Amount,
		l.limits.Reserve.Of(sender)):

		return false

	case t.liveCount(sender) >= l.limits.MaxAccepted.Of(sender):
		return false

	case !covers(l.limits.MaxInFlight.Of(sender), t.locked(sender),
		u.Amount, 0):

		return false
	}

	return true
}
