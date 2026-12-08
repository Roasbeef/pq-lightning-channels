package ledger

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"reflect"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
	"pgregory.net/rapid"
)

// This file is the two-node harness: two ledgers joined by in-order queues,
// driven by a random workload of commands, deliveries, turn requests,
// disconnections, crashes and corrupted signatures. After every step it
// checks the invariants the TLA+ model checks (tla/TurnProtocol.tla), under
// the same names. Node 0 is A, the lesser node id; node 1 is B.

// tb is the part of testing.TB and *rapid.T the harness uses.
type tb interface {
	Helper()
	Fatalf(format string, args ...any)
}

// sigRec is a released signature, as the ghost state records it.
type sigRec struct {
	digest Digest
	leaf   uint64
}

// hnode is one node: its live ledger and what is on its disk.
type hnode struct {
	l    Ledger
	disk Restored
}

// world is the harness state.
type world struct {
	t tb

	nodes [2]hnode

	// queue[i] holds the messages in flight to node i, in order.
	queue [2][]Message

	// bad[i][j] is set if queue[i][j] was corrupted.
	bad [2][]bool

	failed   bool
	corrupts int
	faults   int

	// Ghost state. leafUse maps (signer, leaf) to the digest the leaf
	// signed: NoLeafReuse. byHeight maps (owner, height) to the
	// signature for it: ExactReplay. revokedBelow[n] is one more than
	// the highest height n revoked. accepted[n] holds the heights n
	// accepted with both halves valid: BothHalves.
	leafUse      map[[2]uint64]Digest
	byHeight     map[[2]uint64]sigRec
	revokedBelow [2]uint64
	accepted     [2]map[uint64]bool

	transcript []string
}

// name returns a node's name.
func name(i int) string {
	return [2]string{"A", "B"}[i]
}

// newWorld returns a fresh channel.
func newWorld(t tb) *world {
	w := &world{
		t:        t,
		leafUse:  make(map[[2]uint64]Digest),
		byHeight: make(map[[2]uint64]sigRec),
	}
	for i := range 2 {
		l := New(i == 0)
		w.nodes[i] = hnode{l: l, disk: l.Restore()}
		w.accepted[i] = map[uint64]bool{0: true}

		// Leaf 0 of each node signed the other's commitment 0 at
		// funding.
		d := l.Remote().digest(Remote, i == 0)
		w.leafUse[[2]uint64{uint64(i), 0}] = d
		w.byHeight[[2]uint64{uint64(1 - i), 0}] = sigRec{d, 0}
	}

	return w
}

// logf appends a line to the transcript.
func (w *world) logf(format string, args ...any) {
	w.transcript = append(w.transcript, fmt.Sprintf(format, args...))
}

// send records what node i sends and queues it for its peer.
func (w *world) send(i int, msgs []Message) {
	for _, m := range msgs {
		switch m := m.(type) {
		case CommitmentSigned:
			w.recordSig(i, m)
		case RevokeAndAck:
			if m.Height+1 < w.revokedBelow[i] {
				w.t.Fatalf("%s revoked height %d after %d",
					name(i), m.Height, w.revokedBelow[i])
			}
			w.revokedBelow[i] = m.Height + 1
		}
		w.queue[1-i] = append(w.queue[1-i], m)
		w.bad[1-i] = append(w.bad[1-i], false)
	}
}

// recordSig records a released signature and checks P4 and P5 at once.
func (w *world) recordSig(signer int, m CommitmentSigned) {
	key := [2]uint64{uint64(signer), m.Leaf}
	if d, ok := w.leafUse[key]; ok && d != m.Digest {
		w.t.Fatalf("NoLeafReuse: %s leaf %d signed %q and %q",
			name(signer), m.Leaf, d, m.Digest)
	}
	w.leafUse[key] = m.Digest

	hk := [2]uint64{uint64(1 - signer), m.Height}
	rec := sigRec{m.Digest, m.Leaf}
	if old, ok := w.byHeight[hk]; ok && old != rec {
		w.t.Fatalf("ExactReplay: %s height %d signed as %v and %v",
			name(1-signer), m.Height, old, rec)
	}
	w.byHeight[hk] = rec
}

// apply installs a transition of node i, checking the persistence
// discipline: a step persists exactly when the persisted state changes,
// and what it persists is that state.
func (w *world) apply(i int, next Ledger, s Step) {
	n := &w.nodes[i]
	before, after := n.l.Restore(), next.Restore()
	switch {
	case s.Persist == nil && !before.Equal(after):
		w.t.Fatalf("PersistDiscipline: %s changed its persisted state "+
			"without a write", name(i))

	case s.Persist != nil && !s.Persist.Equal(after):
		w.t.Fatalf("PersistDiscipline: %s wrote a state other than "+
			"its own", name(i))
	}
	if s.Persist != nil {
		n.disk = *s.Persist
	}
	n.l = next
	w.send(i, s.Send)
}

// command runs a local command on node i and checks refusals leave the
// ledger alone.
func (w *world) command(i int, cmd string, f func(Ledger) (Ledger, Step,
	error)) {

	prev := w.nodes[i].l
	next, s, err := f(prev)
	if err != nil {
		var r *Refusal
		if !errors.As(err, &r) {
			w.t.Fatalf("%s %s: %v is not a refusal", name(i), cmd, err)
		}
		if !reflect.DeepEqual(prev, next) || len(s.Send) > 0 ||
			s.Persist != nil {

			w.t.Fatalf("%s %s: refusal changed the ledger", name(i),
				cmd)
		}
		w.logf("%s %s refused: %v", name(i), cmd, r.Err)

		return
	}

	w.logf("%s %s -> %v", name(i), cmd, s.Send)
	w.apply(i, next, s)
}

// deliver hands node i the next message in flight to it.
func (w *world) deliver(i int) {
	m, bad := w.queue[i][0], w.bad[i][0]
	w.queue[i], w.bad[i] = w.queue[i][1:], w.bad[i][1:]

	prev := w.nodes[i].l
	next, s, err := prev.Receive(m)
	if err != nil {
		var v *Violation
		if !errors.As(err, &v) {
			w.t.Fatalf("%s receiving %v: %v is not a violation",
				name(i), m, err)
		}
		if !bad {
			w.t.Fatalf("HonestNeverFails: %s receiving %v: %v",
				name(i), m, err)
		}
		w.logf("%s fails the channel on %v: %v", name(i), m, v.Err)
		w.failed = true

		return
	}
	if bad {
		w.t.Fatalf("BothHalves: %s accepted a corrupted %v", name(i), m)
	}
	if cs, ok := m.(CommitmentSigned); ok && cs.Verified {
		w.accepted[i][cs.Height] = true
	}

	w.logf("%s <- %v -> %v", name(i), m, s.Send)
	w.apply(i, next, s)
}

// corrupt clears the Verified bit of a commitment_signed in flight.
func (w *world) corrupt(pick func(int) int) {
	var spots [][2]int
	for i := range 2 {
		for j, m := range w.queue[i] {
			if cs, ok := m.(CommitmentSigned); ok && cs.Verified {
				spots = append(spots, [2]int{i, j})
			}
		}
	}
	if len(spots) == 0 {
		return
	}

	s := spots[pick(len(spots))]
	cs := w.queue[s[0]][s[1]].(CommitmentSigned)
	cs.Verified = false
	w.queue[s[0]][s[1]] = cs
	w.bad[s[0]][s[1]] = true
	w.corrupts++
	w.logf("corrupt %v to %s", cs, name(s[0]))
}

// reconnect drops everything in flight and restarts both nodes from disk,
// which is what a cut connection and a crash both come to, since a node
// continues from its persisted state after either (rule E1).
func (w *world) reconnect(what string) {
	w.faults++
	w.queue, w.bad = [2][]Message{}, [2][]bool{}

	var (
		ls    [2]Ledger
		plans [2]SyncPlan
	)
	for i := range 2 {
		peer := w.nodes[1-i].disk.ChannelReestablish()
		l, p, err := w.nodes[i].disk.Reestablish(peer)
		if err != nil {
			w.t.Fatalf("HonestNeverFails: %s reestablish: %v",
				name(i), err)
		}
		ls[i], plans[i] = l, p
	}
	w.logf("%s: A plan %T %v, B plan %T %v", what, plans[0],
		plans[0].Messages(), plans[1], plans[1].Messages())
	for i := range 2 {
		w.nodes[i].l = ls[i]
		if !ls[i].Restore().Equal(w.nodes[i].disk) {
			w.t.Fatalf("PersistDiscipline: %s reestablished to a "+
				"state other than its disk", name(i))
		}
		w.send(i, plans[i].Messages())
	}
}

// resting reports whether node i is in a resting phase.
func (w *world) resting(i int) bool {
	p := w.nodes[i].l.Phase()
	return p == PhaseHoldIdle || p == PhaseWaitIdle
}

// check asserts the invariants that are not checked as events happen.
func (w *world) check() {
	a, b := w.nodes[0].l, w.nodes[1].l

	// TurnExclusive.
	if a.HoldsTurn() && b.HoldsTurn() {
		w.t.Fatalf("TurnExclusive: both hold the turn")
	}

	// Agreement.
	if w.resting(0) && w.resting(1) {
		if a.Local().canonical(true) != b.Local().canonical(false) ||
			a.Remote().canonical(true) != b.Local().canonical(false) ||
			b.Remote().canonical(false) != a.Local().canonical(true) {

			w.t.Fatalf("Agreement: A %v/%v, B %v/%v",
				a.Local(), a.Remote(), b.Local(), b.Remote())
		}
	}

	// OneInFlight.
	var unrevoked [2]int
	for k := range w.byHeight {
		if k[1] >= w.revokedBelow[k[0]] {
			unrevoked[k[0]]++
		}
	}
	if unrevoked[0] > 2 || unrevoked[1] > 2 ||
		unrevoked[0]+unrevoked[1] > 3 {

		w.t.Fatalf("OneInFlight: unrevoked %v", unrevoked)
	}

	// BothHalves.
	for n := range 2 {
		for k := uint64(0); k < w.revokedBelow[n]; k++ {
			if !w.accepted[n][k+1] {
				w.t.Fatalf("BothHalves: %s revoked %d without "+
					"accepting %d", name(n), k, k+1)
			}
		}
	}

	// CounterPersisted and PersistDiscipline.
	for k := range w.leafUse {
		if k[1] > 0 && k[1] >= w.nodes[k[0]].disk.NextLeaf() {
			w.t.Fatalf("CounterPersisted: %s leaf %d released, disk "+
				"counter %d", name(int(k[0])), k[1],
				w.nodes[k[0]].disk.NextLeaf())
		}
	}
	for i := range 2 {
		if !w.nodes[i].l.Restore().Equal(w.nodes[i].disk) {
			w.t.Fatalf("PersistDiscipline: %s differs from its disk",
				name(i))
		}
	}
}

// step takes one random action. pick(n) returns a choice in [0, n).
func (w *world) step(pick func(int) int) {
	i := pick(2)
	switch pick(12) {
	case 0, 1:
		w.command(i, "add", Ledger.Add)
	case 2:
		id := uint64(pick(4))
		w.command(i, fmt.Sprintf("fulfill(%d)", id),
			func(l Ledger) (Ledger, Step, error) { return l.Fulfill(id) })
	case 3:
		id := uint64(pick(4))
		w.command(i, fmt.Sprintf("fail(%d)", id),
			func(l Ledger) (Ledger, Step, error) { return l.Fail(id) })
	case 4:
		w.command(i, "sign", Ledger.Sign)
	case 5:
		w.command(i, "request", Ledger.RequestTurn)
	case 6:
		// Faults are rarer than everything else.
		switch pick(4) {
		case 0:
			w.reconnect("cut")
		case 1:
			w.reconnect("crash " + name(i))
		case 2:
			if w.corrupts == 0 && pick(40) == 0 {
				w.corrupt(pick)
			}
		}
	default:
		if len(w.queue[i]) > 0 {
			w.deliver(i)
		} else if len(w.queue[1-i]) > 0 {
			w.deliver(1 - i)
		}
	}
}

// settle runs the honest protocol with no faults until nothing is in
// flight: a holder with updates signs, and every message is delivered.
func (w *world) settle() {
	for range 1000 {
		if w.failed {
			return
		}
		switch {
		case w.nodes[0].l.Phase() == PhaseBuilding:
			w.command(0, "sign", Ledger.Sign)
		case w.nodes[1].l.Phase() == PhaseBuilding:
			w.command(1, "sign", Ledger.Sign)
		case len(w.queue[0]) > 0:
			w.deliver(0)
		case len(w.queue[1]) > 0:
			w.deliver(1)
		default:
			return
		}
		w.check()
	}
	w.t.Fatalf("the channel did not settle")
}

// liveness checks TurnLiveness at the end of a run: once faults stop, a
// node that asks for the turn gets it.
func (w *world) liveness() {
	w.settle()
	if w.failed {
		return
	}

	asker := 0
	if w.nodes[0].l.HoldsTurn() {
		asker = 1
	}
	if t, ok := w.nodes[asker].l.Turn().(WaitIdle); !ok || !t.Requested {
		w.command(asker, "request", Ledger.RequestTurn)
	}
	w.settle()
	if !w.nodes[asker].l.HoldsTurn() {
		w.t.Fatalf("TurnLiveness: %s asked and does not hold the turn",
			name(asker))
	}
}

// run drives a world for the given number of steps.
func run(t tb, steps int, pick func(int) int) *world {
	w := newWorld(t)
	for range steps {
		if w.failed {
			break
		}
		w.step(pick)
		w.check()
	}
	w.liveness()

	return w
}

// TestHarnessProperties drives random workloads through two ledgers and
// checks every invariant of the TLA+ model after every step.
func TestHarnessProperties(t *testing.T) {
	t.Parallel()

	rapid.Check(t, func(rt *rapid.T) {
		steps := rapid.IntRange(1, 300).Draw(rt, "steps")
		pick := func(n int) int {
			return rapid.IntRange(0, n-1).Draw(rt, "pick")
		}
		run(rt, steps, pick)
	})
}

// seeded returns a picker driven by a seeded PRNG.
func seeded(seed uint64) func(int) int {
	r := rand.New(rand.NewPCG(seed, seed^0x5eed))
	return func(n int) int { return r.IntN(n) }
}

// TestHarnessDeterminism checks that the same seed gives the same
// transcript, and that the transcript depends on the seed.
func TestHarnessDeterminism(t *testing.T) {
	t.Parallel()

	one := run(t, 2000, seeded(7)).transcript
	two := run(t, 2000, seeded(7)).transcript
	require.Equal(t, strings.Join(one, "\n"), strings.Join(two, "\n"))
	require.NotEmpty(t, one)

	other := run(t, 2000, seeded(8)).transcript
	require.NotEqual(t, strings.Join(one, "\n"), strings.Join(other, "\n"))
}

// TestHarnessLongRuns drives longer seeded runs than rapid's, to reach deep
// histories with many turns and faults.
func TestHarnessLongRuns(t *testing.T) {
	t.Parallel()

	var turns, faults, fails int
	for seed := range uint64(60) {
		w := run(t, 3000, seeded(seed))
		turns += int(w.nodes[0].l.Local().Height)
		faults += w.faults
		if w.failed {
			fails++
		}
	}
	t.Logf("60 runs: %d turns, %d reconnections, %d failed on a "+
		"corrupted signature", turns, faults, fails)
	require.Positive(t, turns)
	require.Positive(t, faults)
	require.Positive(t, fails)
}
