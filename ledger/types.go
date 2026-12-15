package ledger

import (
	"fmt"
	"maps"
	"slices"
	"strings"
)

// Party names one side of the channel relative to the node a ledger
// belongs to. The ledger is always written from one node's point of view, as
// in lnd's chanfsm, so Local is that node and Remote is its peer.
type Party uint8

const (
	// Local is the node the ledger belongs to.
	Local Party = iota

	// Remote is the peer.
	Remote
)

// Other returns the other party.
func (p Party) Other() Party {
	if p == Local {
		return Remote
	}

	return Local
}

// String returns the party's name.
func (p Party) String() string {
	if p == Local {
		return "local"
	}

	return "remote"
}

// HtlcKey names an HTLC or a PTLC: the party that offered it and its id in
// that party's sequence of adds. Both kinds share one sequence of ids; the
// entry's LockKind says which one it is.
type HtlcKey struct {
	// Offerer is the party that sent the update_add_htlc.
	Offerer Party

	// ID is the HTLC's id, which the offerer allocates in order from zero.
	ID uint64
}

// LockKind is how an entry's output is locked: by a payment hash, which
// makes the entry an HTLC, or by a point, which makes it a PTLC. The ledger
// records the kind of each entry for as long as it records the entry, and
// the digest includes it, so two commitments that differ only in an entry's
// lock are different commitments. No rule of the turn protocol depends on
// it: a fulfill is checked against the lock as little as against a preimage,
// which is not at all.
//
// HashLock is the zero value, so an Update or a command that leaves the
// field unset offers an HTLC, which is what every caller meant before PTLCs.
// That is safe because the kind travels in update_add_htlc and both nodes
// take it from the same Update: an unset field cannot make the two nodes
// write different digests, it can only choose the hash lock.
//
// A value past PointLock is not checked here, as no rule reads the kind: a
// node given one by its caller or its peer writes it into the digest as
// LockKind(n), and both nodes still agree. Rejecting it is the job of
// whatever decodes update_add_htlc from the wire, which this repository
// does not have.
type LockKind uint8

const (
	// HashLock is a lock on a payment hash: the entry is an HTLC.
	HashLock LockKind = iota

	// PointLock is a lock on a point: the entry is a PTLC.
	PointLock
)

// String returns the kind's name.
func (k LockKind) String() string {
	switch k {
	case HashLock:
		return "hash"
	case PointLock:
		return "point"
	default:
		return fmt.Sprintf("LockKind(%d)", uint8(k))
	}
}

// Status is the state of an HTLC in a commitment. The zero value means the
// commitment does not hold the HTLC at all.
type Status uint8

const (
	// Absent means the HTLC was never added in this commitment.
	Absent Status = iota

	// Live means the HTLC is an output of the commitment.
	Live

	// Fulfilled means the HTLC was removed by update_fulfill_htlc.
	Fulfilled

	// Failed means the HTLC was removed by update_fail_htlc or
	// update_fail_malformed_htlc, which the model does not distinguish.
	Failed
)

// String returns the status's name.
func (s Status) String() string {
	switch s {
	case Absent:
		return "absent"
	case Live:
		return "live"
	case Fulfilled:
		return "fulfilled"
	case Failed:
		return "failed"
	default:
		return fmt.Sprintf("Status(%d)", uint8(s))
	}
}

// entry is what a table holds for one HTLC or PTLC.
type entry struct {
	status Status
	lock   LockKind
	amount uint64
}

// Table is the set of HTLCs and PTLCs a commitment holds, with their
// statuses, lock kinds and amounts. A removed entry keeps its terminal
// status, Fulfilled or Failed, its lock kind and its amount, so that two
// commitments that differ only in how an entry was removed, how it was
// locked or what it was worth have different digests, as their
// transactions would. A Table is immutable:
// every method that changes it returns a copy.
type Table struct {
	m map[HtlcKey]entry
}

// Status returns the status of the HTLC or PTLC with the given key.
func (t Table) Status(k HtlcKey) Status {
	return t.m[k].status
}

// Lock returns the lock kind of the entry with the given key, or HashLock if
// the table does not hold it.
func (t Table) Lock(k HtlcKey) LockKind {
	return t.m[k].lock
}

// Amount returns the amount in millisatoshis of the entry with the given
// key, or 0 if the table does not hold it.
func (t Table) Amount(k HtlcKey) uint64 {
	return t.m[k].amount
}

// Len returns the number of HTLCs the table has ever held.
func (t Table) Len() int {
	return len(t.m)
}

// Keys returns the keys of the table in a fixed order: the local party's
// HTLCs first, each party's by id.
func (t Table) Keys() []HtlcKey {
	keys := slices.Collect(maps.Keys(t.m))
	slices.SortFunc(keys, func(a, b HtlcKey) int {
		if a.Offerer != b.Offerer {
			return int(a.Offerer) - int(b.Offerer)
		}

		switch {
		case a.ID < b.ID:
			return -1
		case a.ID > b.ID:
			return 1
		default:
			return 0
		}
	})

	return keys
}

// Equal reports whether two tables hold the same entries with the same
// statuses, lock kinds and amounts.
func (t Table) Equal(o Table) bool {
	return maps.Equal(t.m, o.m)
}

// NextID returns the id the given party's next add must take. Ids are
// allocated in order, so it is the number of HTLCs the party has offered.
func (t Table) NextID(p Party) uint64 {
	var n uint64
	for k := range t.m {
		if k.Offerer == p {
			n++
		}
	}

	return n
}

// with returns a copy of the table with one entry's status set and its lock
// kind and amount kept.
func (t Table) with(k HtlcKey, s Status) Table {
	e := t.m[k]
	e.status = s

	return t.set(k, e)
}

// set returns a copy of the table with one entry replaced.
func (t Table) set(k HtlcKey, e entry) Table {
	m := maps.Clone(t.m)
	if m == nil {
		m = make(map[HtlcKey]entry, 1)
	}
	m[k] = e

	return Table{m: m}
}

// apply returns the table after the given updates, all sent by the given
// party, are applied in order. An add creates the sender's entry with the
// add's lock kind and amount. A removal ends an entry the other party
// offered and keeps its lock kind and amount.
func (t Table) apply(sender Party, updates []Update) Table {
	for _, u := range updates {
		switch u.Kind {
		case Add:
			t = t.set(HtlcKey{Offerer: sender, ID: u.ID},
				entry{status: Live, lock: u.Lock,
					amount: u.Amount})

		case Fulfill:
			t = t.with(HtlcKey{Offerer: sender.Other(), ID: u.ID},
				Fulfilled)

		case Fail:
			t = t.with(HtlcKey{Offerer: sender.Other(), ID: u.ID},
				Failed)
		}
	}

	return t
}

// String returns the table in the canonical form the digest uses, with the
// parties relative to this node.
func (t Table) String() string {
	parts := make([]string, 0, len(t.m))
	for _, k := range t.Keys() {
		parts = append(parts, fmt.Sprintf("%v/%d=%v:%v:%d", k.Offerer,
			k.ID, t.m[k].status, t.m[k].lock, t.m[k].amount))
	}

	return "{" + strings.Join(parts, " ") + "}"
}

// UpdateKind is the kind of an update message.
type UpdateKind uint8

const (
	// Add is update_add_htlc.
	Add UpdateKind = iota + 1

	// Fulfill is update_fulfill_htlc.
	Fulfill

	// Fail is update_fail_htlc, and also stands for
	// update_fail_malformed_htlc, which has the same effect on the
	// protocol state.
	Fail
)

// String returns the kind's name.
func (k UpdateKind) String() string {
	switch k {
	case Add:
		return "add"
	case Fulfill:
		return "fulfill"
	case Fail:
		return "fail"
	default:
		return fmt.Sprintf("UpdateKind(%d)", uint8(k))
	}
}

// Update is one update of a turn. The sender is always the turn holder, so
// it is not recorded. For an add, ID is the sender's new id, Lock the new
// entry's lock kind and Amount its amount_msat. For a removal, ID is the id
// of an entry the receiver offered, and Lock and Amount are not used: the
// entry keeps the lock and the amount it was added with.
type Update struct {
	// Kind is the kind of update.
	Kind UpdateKind

	// ID is the HTLC or PTLC id the update names.
	ID uint64

	// Lock is the lock kind of the entry an add creates. A removal leaves
	// it at its zero value, and nothing reads it.
	Lock LockKind

	// Amount is the amount in millisatoshis of the entry an add creates,
	// update_add_htlc's amount_msat. A removal leaves it at zero, and
	// nothing reads it.
	Amount uint64
}

// String returns the update in a short form. An add shows its lock kind and
// its amount.
func (u Update) String() string {
	if u.Kind == Add {
		return fmt.Sprintf("%v(%d,%v,%d)", u.Kind, u.ID, u.Lock,
			u.Amount)
	}

	return fmt.Sprintf("%v(%d)", u.Kind, u.ID)
}

// Commitment is one commitment transaction, reduced to its commitment number
// and the HTLCs and PTLCs it holds.
type Commitment struct {
	// Height is the commitment number.
	Height uint64

	// Table is the set of HTLCs the commitment holds.
	Table Table
}

// Equal reports whether two commitments are the same.
func (c Commitment) Equal(o Commitment) bool {
	return c.Height == o.Height && c.Table.Equal(o.Table)
}

// Digest is an opaque identifier of what a commitment_signed signs: the
// commitment's owner, its height and its entries, each with its status,
// lock kind and amount. It stands for the message a
// leaf of the signer's pq_funding_key signs. Both nodes compute the same
// digest for the same commitment, because it names the nodes by node id
// order and not as local and remote.
type Digest string

// nodeName returns the node-id-order name of a party as seen by a node that
// is or is not the lesser node id.
func nodeName(p Party, lesser bool) string {
	if (p == Local) == lesser {
		return "first"
	}

	return "second"
}

// digest returns the digest of the commitment as the commitment of the given
// owner, computed by a node that is or is not the lesser node id.
func (c Commitment) digest(owner Party, lesser bool) Digest {
	return Digest(fmt.Sprintf("owner=%s %s", nodeName(owner, lesser),
		c.canonical(lesser)))
}

// canonical returns the commitment's height and entries with the parties
// named in node id order, so that both nodes write the same commitment the
// same way. Each entry is written as offerer/id=status:lock:amount. The
// balances are not written: they follow from the entries and the opening
// balances, which both nodes fixed when the channel opened.
func (c Commitment) canonical(lesser bool) string {
	parts := make([]string, 0, c.Table.Len())
	keys := c.Table.Keys()
	slices.SortFunc(keys, func(a, b HtlcKey) int {
		na, nb := nodeName(a.Offerer, lesser), nodeName(b.Offerer, lesser)
		if na != nb {
			return strings.Compare(na, nb)
		}

		switch {
		case a.ID < b.ID:
			return -1
		case a.ID > b.ID:
			return 1
		default:
			return 0
		}
	})
	for _, k := range keys {
		parts = append(parts, fmt.Sprintf("%s/%d=%v:%v:%d",
			nodeName(k.Offerer, lesser), k.ID, c.Table.Status(k),
			c.Table.Lock(k), c.Table.Amount(k)))
	}

	return fmt.Sprintf("h=%d {%s}", c.Height, strings.Join(parts, " "))
}

// InFlight is a commitment this node signed for its peer and holds no
// revocation for yet: the commitment and the digest that was signed. The
// leaf of pq_funding_key that signed it is the commitment's height. A
// retransmission of the commitment reuses both.
type InFlight struct {
	// Commitment is the peer's commitment that was signed.
	Commitment Commitment

	// Digest is what the leaf signed.
	Digest Digest
}

// Equal reports whether two in-flight records are the same.
func (f InFlight) Equal(o InFlight) bool {
	return f.Commitment.Equal(o.Commitment) && f.Digest == o.Digest
}

// sig returns the commitment_signed that carries this commitment.
func (f InFlight) sig() CommitmentSigned {
	return CommitmentSigned{
		Height:   f.Commitment.Height,
		Digest:   f.Digest,
		Verified: true,
	}
}
