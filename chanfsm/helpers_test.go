package chanfsm

import (
	"bytes"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/lightningnetwork/lnd/protofsm"
	"github.com/roasbeef/pq-lightning-channels/ledger"
	"github.com/stretchr/testify/require"
)

// fakeKey stands in for a node's funding keys. Its signature over a
// commitment is a plain string of the key's name, the height and the digest,
// and it remembers the digest it signed at each height, so that signing one
// height with two digests (property P4) is an error.
type fakeKey struct {
	name   string
	signed map[uint64]ledger.Digest
}

// newFakeKey returns a key with the given name that has signed nothing.
func newFakeKey(name string) *fakeKey {
	return &fakeKey{name: name, signed: make(map[uint64]ledger.Digest)}
}

// fakeSig returns the signature the key with the given name makes.
func fakeSig(name string, height uint64, digest ledger.Digest) []byte {
	return fmt.Appendf(nil, "%s|%d|%s", name, height, digest)
}

// SignCommitment signs with leaf height, and refuses a second digest at a
// height it has already signed.
func (k *fakeKey) SignCommitment(height uint64,
	digest ledger.Digest) ([]byte, error) {

	if old, ok := k.signed[height]; ok && old != digest {
		return nil, fmt.Errorf("%s: leaf %d signs a second digest",
			k.name, height)
	}
	k.signed[height] = digest

	return fakeSig(k.name, height, digest), nil
}

// fakeVerifier checks signatures made by the fake key with the given name.
type fakeVerifier string

// VerifyCommitment reports whether sig is the named key's signature.
func (v fakeVerifier) VerifyCommitment(height uint64, digest ledger.Digest,
	sig []byte) bool {

	return bytes.Equal(sig, fakeSig(string(v), height, digest))
}

// coverage counts how often each transition of the table was taken.
type coverage map[string]int

// typeKey names a transition by the types the table matches on.
func typeKey(from ChanState, ev Event, to ChanState, out []Outbox) string {
	names := make([]string, 0, len(out))
	for _, o := range out {
		names = append(names, reflect.TypeOf(o).Name())
	}

	return fmt.Sprintf("%v --%v--> %v [%s]", reflect.TypeOf(from).Elem().
		Name(), reflect.TypeOf(ev).Name(), reflect.TypeOf(to).Elem().
		Name(), strings.Join(names, " "))
}

// tableKeys returns the key of every entry in the table.
func tableKeys() []string {
	var keys []string
	for _, st := range Transitions.States {
		for _, e := range st.Transitions {
			keys = append(keys, typeKey(st.FromState, e.Event,
				e.ToState, e.EmitsOutbox))
		}
	}

	return keys
}

// checkTransition fails the test if the table does not list the transition
// or its effects break rule S2's order, and counts it in cov if cov is set.
func checkTransition(t testing.TB, cov coverage, from ChanState, ev Event,
	to ChanState, out []Outbox) {

	t.Helper()

	err := Transitions.CheckTransition(from, ev, to, out)
	if err != nil {
		t.Fatalf("%v", err)
	}
	requirePersistFirst(t, out)
	if cov != nil {
		cov[typeKey(from, ev, to, out)]++
	}
}

// requirePersistFirst fails the test unless every Persist effect comes before
// every Send effect.
func requirePersistFirst(t testing.TB, out []Outbox) {
	t.Helper()

	sent := false
	for _, o := range out {
		switch o.(type) {
		case Send:
			sent = true
		case Persist:
			require.False(t, sent, "Persist after Send in %v", out)
		}
	}
}

// node is a test driver of one machine: it applies events with protofsm,
// checks each transition against the table, and carries out the effects in
// order. Its disk holds the last Persist, and its signer checks, at the
// moment of signing, that the disk already records the signed commitment
// (rule S2).
type node struct {
	t     testing.TB
	name  string
	state ChanState
	disk  ledger.Restored
	key   *fakeKey
	peer  fakeVerifier
	cov   coverage

	// sent holds the messages sent and not yet delivered.
	sent []Wire

	// refused and failed record the last Refused and FailChannel.
	refused error
	failed  error
}

// testAmount is the amount of every HTLC the tests offer, unless a test
// says otherwise.
const testAmount = 1000

// testFunding and testLimits are the channel the tests open: the same for
// both parties, so that they are their own ForPeer, with room for every
// sequence of adds a run makes.
var (
	testFunding = ledger.Funding{
		InitLocal:  1_000_000_000_000,
		InitRemote: 1_000_000_000_000,
	}

	testLimits = ledger.Limits{
		Reserve:     ledger.PerParty{Local: 10_000, Remote: 10_000},
		Minimum:     ledger.PerParty{Local: 1, Remote: 1},
		MaxAccepted: ledger.PerParty{Local: 483, Remote: 483},
		MaxInFlight: ledger.PerParty{
			Local:  1_000_000_000_000,
			Remote: 1_000_000_000_000,
		},
	}
)

// newTest returns the first state of a node of the channel the tests open.
func newTest(lesser bool) ChanState {
	return New(lesser, testFunding, testLimits)
}

// newLedger returns the ledger of a node of the channel the tests open.
func newLedger(lesser bool) ledger.Ledger {
	return ledger.New(lesser, testFunding, testLimits)
}

// newNode returns the driver of a fresh channel's node.
func newNode(t testing.TB, lesser bool, cov coverage) *node {
	name, peer := "A", "B"
	if !lesser {
		name, peer = peer, name
	}

	return &node{
		t:     t,
		name:  name,
		state: newTest(lesser),
		disk:  newLedger(lesser).Restore(),
		key:   newFakeKey(name),
		peer:  fakeVerifier(peer),
		cov:   cov,
	}
}

// checkingSigner is the node's Signer: it checks rule S2 against the disk
// before it signs.
type checkingSigner struct {
	n *node
}

// SignCommitment signs if the disk records the commitment being signed.
func (s checkingSigner) SignCommitment(height uint64,
	digest ledger.Digest) ([]byte, error) {

	var pending ledger.InFlight
	switch p := s.n.disk.Turn().(type) {
	case ledger.HolderSigned:
		pending = p.Pending
	case ledger.ResponderAnswered:
		pending = p.Pending
	default:
		return nil, fmt.Errorf("%s signs height %d with nothing on "+
			"disk", s.n.name, height)
	}
	if pending.Commitment.Height != height || pending.Digest != digest {
		return nil, fmt.Errorf("%s signs height %d, disk has %d",
			s.n.name, height, pending.Commitment.Height)
	}

	return s.n.key.SignCommitment(height, digest)
}

// apply applies one event and carries out its effects, which it returns.
func (n *node) apply(ev Event) []Outbox {
	n.t.Helper()

	observe := func(ev Event, from, to ChanState, out []Outbox) {
		checkTransition(n.t, n.cov, from, ev, to, out)
	}
	next, out, err := protofsm.ApplyEventsObserved(
		n.t.Context(), n.state, ev, &Env{}, observe,
	)
	require.NoError(n.t, err, "%s: %v in %v", n.name, ev, n.state)
	n.state = next

	for _, o := range out {
		switch o := o.(type) {
		case Persist:
			n.disk = o.State

		case Send:
			wire, err := Seal(checkingSigner{n}, o)
			require.NoError(n.t, err)
			n.sent = append(n.sent, wire...)

		case Refused:
			n.refused = o.Err

		case FailChannel:
			n.failed = o.Err
		}
	}

	return out
}

// ledger returns the node's ledger, which it must have.
func (n *node) ledger() ledger.Ledger {
	n.t.Helper()

	l, ok := n.state.(interface{ Ledger() ledger.Ledger })
	require.True(n.t, ok, "%s in %v has no ledger", n.name, n.state)

	return l.Ledger()
}

// world is two nodes and the connection between them. A has the lesser node
// id.
type world struct {
	t    testing.TB
	a, b *node
}

// newWorld returns a fresh channel.
func newWorld(t testing.TB, cov coverage) *world {
	return &world{t: t, a: newNode(t, true, cov), b: newNode(t, false, cov)}
}

// peerOf returns the other node.
func (w *world) peerOf(n *node) *node {
	if n == w.a {
		return w.b
	}

	return w.a
}

// deliver hands the oldest message n sent to its peer, and returns the
// peer's effects.
func (w *world) deliver(n *node) []Outbox {
	w.t.Helper()

	require.NotEmpty(w.t, n.sent, "%s has nothing in flight", n.name)
	msg := n.sent[0]
	n.sent = n.sent[1:]
	to := w.peerOf(n)

	return to.apply(Open(to.peer, msg))
}

// flush delivers messages both ways until none is in flight.
func (w *world) flush() {
	w.t.Helper()

	for len(w.a.sent)+len(w.b.sent) > 0 {
		if len(w.a.sent) > 0 {
			w.deliver(w.a)
		}
		if len(w.b.sent) > 0 {
			w.deliver(w.b)
		}
	}
}

// disconnect drops the connection: both nodes discard their machines and
// what was in flight, and continue from disk, as after a crash (rule E1).
func (w *world) disconnect() {
	w.t.Helper()

	w.a.restart()
	w.b.restart()
}

// connect connects two disconnected nodes, which send channel_reestablish.
func (w *world) connect() {
	w.t.Helper()

	w.a.apply(Connect{})
	w.b.apply(Connect{})
}

// restart replaces the node with one restarted from its disk.
func (n *node) restart() {
	n.state = Restart(n.disk)
	n.sent = nil
}

// outTypes returns the type names of effects, for comparison in tests.
func outTypes(out []Outbox) []string {
	names := make([]string, 0, len(out))
	for _, o := range out {
		names = append(names, reflect.TypeOf(o).Name())
	}

	return names
}

// sentMsgs returns the messages of the Send effects in out.
func sentMsgs(out []Outbox) []ledger.Message {
	var msgs []ledger.Message
	for _, o := range out {
		if s, ok := o.(Send); ok {
			msgs = append(msgs, s.Msgs...)
		}
	}

	return msgs
}
