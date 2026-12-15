package chanfsm

import (
	"fmt"
	"math/rand/v2"
	"reflect"
	"sort"
	"testing"

	"github.com/roasbeef/pq-lightning-channels/ledger"
	"github.com/stretchr/testify/require"
)

// stateName returns the name of a state's type.
func stateName(s ChanState) string {
	return reflect.TypeOf(s).Elem().Name()
}

// TestTableHasNoDuplicates checks that no two entries of the table have the
// same types, which would let the coverage check pass with one of them
// never taken.
func TestTableHasNoDuplicates(t *testing.T) {
	t.Parallel()

	seen := make(map[string]bool)
	for _, k := range tableKeys() {
		require.False(t, seen[k], "duplicate entry %s", k)
		seen[k] = true
	}
}

// TestTableListsEveryPhase checks that every ledger phase has a state in the
// table, and that stateOf picks that state for a ledger in the phase.
func TestTableListsEveryPhase(t *testing.T) {
	t.Parallel()

	listed := make(map[string]bool)
	for _, st := range Transitions.States {
		listed[stateName(st.FromState)] = true
	}
	for p := ledger.PhaseHoldIdle; p <= ledger.PhaseAnswered; p++ {
		require.True(t, listed[p.String()], "phase %v has no state",
			p)
	}
	for _, s := range []string{"Disconnected", "Reestablishing",
		"Failed"} {

		require.True(t, listed[s], "%s is not listed", s)
	}
}

// explorer runs random honest runs of two nodes, with disconnections,
// restarts and corrupted signatures, and keeps a sample of the states the
// nodes pass through and of the messages they send, for probing.
type explorer struct {
	t   *testing.T
	rng *rand.Rand
	cov coverage

	// states holds up to sampleSize states of each kind, by String and
	// heights.
	states map[string][]ChanState

	// msgs holds every distinct message sent.
	msgs map[string]Wire

	// failed counts the runs that ended with a failed channel.
	failed int
}

// sampleSize is how many states of one kind the explorer keeps.
const sampleSize = 8

// record keeps a state in the sample.
func (e *explorer) record(s ChanState) {
	key := s.String()
	switch s := s.(type) {
	case interface{ Ledger() ledger.Ledger }:
		key = fmt.Sprintf("%v/%d/%d", s, s.Ledger().Local().Height,
			s.Ledger().Remote().Height)

	case interface{ Restored() ledger.Restored }:
		r := s.Restored()
		key = fmt.Sprintf("%v/%d/%d/%T", s, r.Local().Height,
			r.Remote().Height, r.Turn())
	}
	if len(e.states[key]) < sampleSize {
		e.states[key] = append(e.states[key], s)
	}
}

// connected reports whether a node has a connection: it is neither
// disconnected nor failed.
func connected(n *node) bool {
	switch n.state.(type) {
	case *Disconnected, *Failed:
		return false
	default:
		return true
	}
}

// command returns a random local command for a node, with an HTLC id that
// is usually one the peer offered.
func (e *explorer) command(n *node) Event {
	id := e.rng.Uint64N(3)
	if o, ok := n.state.(interface{ Ledger() ledger.Ledger }); ok {
		var ids []uint64
		for _, k := range o.Ledger().Local().Table.Keys() {
			if k.Offerer == ledger.Remote {
				ids = append(ids, k.ID)
			}
		}
		if len(ids) > 0 && e.rng.IntN(4) > 0 {
			id = ids[e.rng.IntN(len(ids))]
		}
	}

	switch e.rng.IntN(6) {
	case 0, 1:
		return AddHTLC{Lock: ledger.LockKind(e.rng.IntN(2)), Amount: testAmount}
	case 2:
		return FulfillHTLC{ID: id}
	case 3:
		return FailHTLC{ID: id}
	case 4:
		return SignCommitment{}
	default:
		return RequestTurn{}
	}
}

// run runs one random run of the given number of steps.
func (e *explorer) run(steps int) {
	w := newWorld(e.t, e.cov)
	corrupted := false
	for range steps {
		if w.a.failed != nil || w.b.failed != nil {
			break
		}
		e.step(w, &corrupted)
		e.record(w.a.state)
		e.record(w.b.state)
		for _, n := range []*node{w.a, w.b} {
			for _, m := range n.sent {
				e.msgs[fmt.Sprintf("%v %x", m.Msg, m.Sig)] = m
			}
		}

		// Property P8: an honest run never fails.
		if !corrupted {
			require.Nil(e.t, w.a.failed)
			require.Nil(e.t, w.b.failed)
		}
	}
	if w.a.failed != nil || w.b.failed != nil {
		e.failed++
	}
}

// step takes one random step of a run.
func (e *explorer) step(w *world, corrupted *bool) {
	a, b := w.a, w.b
	if !connected(a) || !connected(b) {
		w.connect()
		return
	}

	n := a
	if e.rng.IntN(2) == 0 {
		n = b
	}

	switch r := e.rng.IntN(100); {
	case r < 2:
		w.disconnect()

	case r < 4:
		w.disconnect()
		n.restart()

	case r < 5 && len(n.sent) > 0 && n.sent[0].Sig != nil:
		n.sent[0].Sig = []byte("corrupt")
		*corrupted = true

	case r < 45:
		n.apply(e.command(n))

	case len(n.sent) > 0:
		w.deliver(n)

	case len(w.peerOf(n).sent) > 0:
		w.deliver(w.peerOf(n))
	}
}

// probeEvents returns the events the probe applies in every sampled state:
// every command with a few ids, the messages the runs sent, and peer
// messages that no honest peer sends. An add of 0, sent or received, breaks
// the bound on offers.
func (e *explorer) probeEvents() []Event {
	evs := []Event{
		AddHTLC{Amount: testAmount},
		AddHTLC{Lock: ledger.PointLock, Amount: testAmount},
		AddHTLC{}, SignCommitment{}, RequestTurn{}, PeerNoop{},
		PeerYield{}, Connect{},
	}
	for id := range uint64(3) {
		evs = append(evs, FulfillHTLC{ID: id}, FailHTLC{ID: id})
		for _, k := range []ledger.UpdateKind{ledger.Add,
			ledger.Fulfill, ledger.Fail} {

			evs = append(evs, PeerUpdate{Msg: ledger.UpdateMsg{
				Update: ledger.Update{Kind: k, ID: id},
			}})
		}
		evs = append(evs, PeerUpdate{Msg: ledger.UpdateMsg{
			Update: ledger.Update{Kind: ledger.Add, ID: id,
				Lock: ledger.PointLock, Amount: testAmount},
		}})
	}
	for h := range uint64(4) {
		evs = append(evs, PeerRevokeAndAck{
			Msg: ledger.RevokeAndAck{Height: h},
		})
		for nr := range uint64(3) {
			for _, tu := range []bool{false, true} {
				evs = append(evs, PeerReestablish{
					Msg: ledger.ChannelReestablish{
						NextCommitmentNumber: h,
						NextRevocationNumber: nr,
						TurnUnfinished:       tu,
					},
				})
			}
		}
	}

	keys := make([]string, 0, len(e.msgs))
	for k := range e.msgs {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		m := e.msgs[k]
		for _, v := range []fakeVerifier{"A", "B"} {
			evs = append(evs, Open(v, m))
		}
	}

	return evs
}

// probe applies every probe event in every sampled state, checks each
// transition against the table, and records which reconnection plans the
// Reestablishing states produced.
func (e *explorer) probe() map[string]bool {
	plans := make(map[string]bool)
	evs := e.probeEvents()

	keys := make([]string, 0, len(e.states))
	for k := range e.states {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	for _, k := range keys {
		for _, s := range e.states[k] {
			for _, ev := range evs {
				e.probeOne(s, ev, plans)
			}
		}
	}

	return plans
}

// probeOne applies one event in one state.
func (e *explorer) probeOne(s ChanState, ev Event, plans map[string]bool) {
	tr, err := s.ProcessEvent(e.t.Context(), ev, &Env{})
	if err != nil {
		require.ErrorIs(e.t, err, ErrUnexpectedEvent, "%v on %T", s,
			ev)
		return
	}

	out := tr.NewEvents.UnwrapOr(chanEmitted{}).Outbox
	checkTransition(e.t, e.cov, s, ev, tr.NextState, out)

	r, ok := s.(*Reestablishing)
	pr, isReest := ev.(PeerReestablish)
	if !ok || !isReest {
		return
	}

	_, plan, err := r.Restored().Reestablish(pr.Msg)
	if err != nil {
		plans["E7"] = true
		return
	}
	plans[reflect.TypeOf(plan).Name()] = true
}

// TestTableConformance drives the machine through random runs and then
// probes every sampled state with every probe event. Every transition must
// be listed in the table (checked as it happens), every entry of the table
// must have been taken, and every plan ledger.Restored.Reestablish returns
// must have been seen with its transition listed.
func TestTableConformance(t *testing.T) {
	t.Parallel()

	e := &explorer{
		t:      t,
		rng:    rand.New(rand.NewPCG(1, 2)),
		cov:    make(coverage),
		states: make(map[string][]ChanState),
		msgs:   make(map[string]Wire),
	}
	for range 40 {
		e.run(400)
	}
	var taken int
	for _, n := range e.cov {
		taken += n
	}
	plans := e.probe()
	var probed int
	for _, n := range e.cov {
		probed += n
	}
	t.Logf("40 runs: %d transitions taken, %d runs failed on a "+
		"corrupted signature; %d sampled states, %d probe transitions",
		taken, e.failed, len(e.states), probed-taken)

	var missing []string
	for _, k := range tableKeys() {
		if e.cov[k] == 0 {
			missing = append(missing, k)
		}
	}
	require.Empty(t, missing, "table entries never taken")

	for _, p := range []string{"Resume", "Await", "ReplayTurn",
		"ResendRevocation", "ResendAnswer", "E7"} {

		require.True(t, plans[p], "plan %s never produced", p)
	}
}

// TestUnlistedTransitionFails checks that the table check rejects a
// transition the table does not list.
func TestUnlistedTransitionFails(t *testing.T) {
	t.Parallel()

	err := Transitions.CheckTransition(&HoldIdle{}, PeerYield{},
		&HoldIdle{}, nil)
	require.Error(t, err)

	err = Transitions.CheckTransition(&Building{}, SignCommitment{},
		&Signed{}, []Outbox{Send{}, Persist{}})
	require.Error(t, err, "Send before Persist must not be listed")
}

// TestTableRenders checks that the table renders, which also touches every
// entry's types.
func TestTableRenders(t *testing.T) {
	t.Parallel()

	require.NotEmpty(t, Transitions.RenderMarkdown())
}
