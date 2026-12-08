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

// HtlcKey names an HTLC: the party that offered it and its id in that
// party's sequence of adds.
type HtlcKey struct {
	// Offerer is the party that sent the update_add_htlc.
	Offerer Party

	// ID is the HTLC's id, which the offerer allocates in order from zero.
	ID uint64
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

// Table is the set of HTLCs a commitment holds, with their statuses. A
// removed HTLC keeps its terminal status, Fulfilled or Failed, so that two
// commitments that differ only in how an HTLC was removed have different
// digests, as their balances would. A Table is immutable: every method that
// changes it returns a copy.
type Table struct {
	m map[HtlcKey]Status
}

// Status returns the status of the HTLC with the given key.
func (t Table) Status(k HtlcKey) Status {
	return t.m[k]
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

// Equal reports whether two tables hold the same HTLCs with the same
// statuses.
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

// with returns a copy of the table with one HTLC's status set.
func (t Table) with(k HtlcKey, s Status) Table {
	m := maps.Clone(t.m)
	if m == nil {
		m = make(map[HtlcKey]Status, 1)
	}
	m[k] = s

	return Table{m: m}
}

// apply returns the table after the given updates, all sent by the given
// party, are applied in order. An add creates the sender's HTLC. A removal
// ends an HTLC the other party offered.
func (t Table) apply(sender Party, updates []Update) Table {
	for _, u := range updates {
		switch u.Kind {
		case Add:
			t = t.with(HtlcKey{Offerer: sender, ID: u.ID}, Live)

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
		parts = append(parts, fmt.Sprintf("%v/%d=%v", k.Offerer, k.ID,
			t.m[k]))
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
// it is not recorded. For an add, ID is the sender's new HTLC id. For a
// removal, ID is the id of an HTLC the receiver offered.
type Update struct {
	// Kind is the kind of update.
	Kind UpdateKind

	// ID is the HTLC id the update names.
	ID uint64
}

// String returns the update in a short form.
func (u Update) String() string {
	return fmt.Sprintf("%v(%d)", u.Kind, u.ID)
}

// Commitment is one commitment transaction, reduced to its commitment number
// and the HTLCs it holds.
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
// commitment's owner, its height and its HTLCs. It stands for the message a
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

// canonical returns the commitment's height and HTLCs with the parties named
// in node id order, so that both nodes write the same commitment the same
// way.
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
		parts = append(parts, fmt.Sprintf("%s/%d=%v",
			nodeName(k.Offerer, lesser), k.ID, c.Table.Status(k)))
	}

	return fmt.Sprintf("h=%d {%s}", c.Height, strings.Join(parts, " "))
}

// InFlight is a commitment this node signed for its peer and holds no
// revocation for yet: the commitment, the leaf of pq_funding_key that signed
// it, and the digest the leaf signed. A retransmission of the commitment
// reuses all three.
type InFlight struct {
	// Commitment is the peer's commitment that was signed.
	Commitment Commitment

	// Leaf is the leaf index that signed it.
	Leaf uint64

	// Digest is what the leaf signed.
	Digest Digest
}

// Equal reports whether two in-flight records are the same.
func (f InFlight) Equal(o InFlight) bool {
	return f.Commitment.Equal(o.Commitment) && f.Leaf == o.Leaf &&
		f.Digest == o.Digest
}

// sig returns the commitment_signed that carries this commitment.
func (f InFlight) sig() CommitmentSigned {
	return CommitmentSigned{
		Height:   f.Commitment.Height,
		Digest:   f.Digest,
		Leaf:     f.Leaf,
		Verified: true,
	}
}
