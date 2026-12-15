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

	// unaffordable counts the adds the bound on offers refused.
	unaffordable int

	// tight is set for the small channels of TestHarnessAmounts, whose
	// adds draw amounts on the scale of the channel.
	tight bool

	// Ghost state. byHeight maps (owner, height) to the digest signed
	// for that commitment by the other node, whose leaf index is the
	// height: NoLeafReuse and ExactReplay. revokedBelow[n] is one more
	// than the highest height n revoked. accepted[n] holds the heights
	// n accepted with both halves valid: BothHalves.
	byHeight     map[[2]uint64]Digest
	revokedBelow [2]uint64
	accepted     [2]map[uint64]bool

	transcript []string
}

// name returns a node's name.
func name(i int) string {
	return [2]string{"A", "B"}[i]
}

// newWorld returns a fresh channel with the tests' funding and limits.
func newWorld(t tb) *world {
	return newWorldWith(t, testFunding, testLimits)
}

// newWorldWith returns a fresh channel with the given funding and limits, as
// A sees them; B holds them with the parties exchanged.
func newWorldWith(t tb, f Funding, lim Limits) *world {
	w := &world{
		t:        t,
		byHeight: make(map[[2]uint64]Digest),
		tight:    f != testFunding || lim != testLimits,
	}
	for i := range 2 {
		l := New(true, f, lim)
		if i == 1 {
			l = New(false, f.ForPeer(), lim.ForPeer())
		}
		w.nodes[i] = hnode{l: l, disk: l.Restore()}
		w.accepted[i] = map[uint64]bool{0: true}

		// Leaf 0 of each node signed the other's commitment 0 at
		// funding.
		d := l.Remote().digest(Remote, i == 0)
		w.byHeight[[2]uint64{uint64(1 - i), 0}] = d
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

// recordSig records a released signature and checks P4 and P5 at once. The
// signer's leaf is the commitment number, so a second digest for the same
// owner and height is both a reused leaf and a retransmission that is not
// the original.
func (w *world) recordSig(signer int, m CommitmentSigned) {
	hk := [2]uint64{uint64(1 - signer), m.Height}
	if d, ok := w.byHeight[hk]; ok && d != m.Digest {
		w.t.Fatalf("NoLeafReuse, ExactReplay: %s signed %s's "+
			"commitment %d as %q and %q", name(signer),
			name(1-signer), m.Height, d, m.Digest)
	}
	w.byHeight[hk] = m.Digest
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
		if errors.Is(err, ErrCannotAfford) {
			w.unaffordable++
		}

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

// checkAmounts asserts, for every commitment a node holds, the two
// theorems of the Lean model's bound on offers: no balance is negative
// (nonneg_reachableA) and the balances and the locked value add up to the
// opening balances (conserved_reachableA). The sums are taken here in
// int64, apart from the ledger's own arithmetic, so that a balance that the
// ledger's uint64 arithmetic would wrap shows as negative.
func (w *world) checkAmounts(i int) {
	l := w.nodes[i].l
	tables := []Table{l.Local().Table, l.Remote().Table}
	if p, ok := l.InFlight(); ok {
		tables = append(tables, p.Commitment.Table)
	}

	f := l.Funding()
	total := int64(f.InitLocal) + int64(f.InitRemote)
	for _, t := range tables {
		var (
			out, paid, locked [2]int64
		)
		for _, k := range t.Keys() {
			a := int64(t.Amount(k))
			switch t.Status(k) {
			case Live:
				out[k.Offerer] += a
				locked[k.Offerer] += a
			case Fulfilled:
				out[k.Offerer] += a
				paid[k.Offerer] += a
			}
		}

		var sum int64
		for _, p := range []Party{Local, Remote} {
			bal := int64(f.Init(p)) + paid[p.Other()] - out[p]
			if bal < 0 {
				w.t.Fatalf("NonNegative: %s's balance of %v is %d "+
					"in %v", name(i), p, bal, t)
			}
			if uint64(bal) != f.Balance(t, p) {
				w.t.Fatalf("Balance: %s's balance of %v is %d, "+
					"the ledger says %d", name(i), p, bal,
					f.Balance(t, p))
			}
			sum += bal + locked[p]
		}
		if sum != total {
			w.t.Fatalf("Conserved: %s holds %d in %v, opened with %d",
				name(i), sum, t, total)
		}
	}
}

// check asserts the invariants that are not checked as events happen.
func (w *world) check() {
	a, b := w.nodes[0].l, w.nodes[1].l

	// NonNegative and Conserved.
	w.checkAmounts(0)
	w.checkAmounts(1)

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

	// PersistDiscipline.
	for i := range 2 {
		if !w.nodes[i].l.Restore().Equal(w.nodes[i].disk) {
			w.t.Fatalf("PersistDiscipline: %s differs from its disk",
				name(i))
		}
	}
}

// amount draws the amount of an add. In a channel with the tests' funding
// every add is affordable. In a tight channel the amounts are on the scale
// of the channel, so that zero and amounts past the sender's balance are
// both drawn; which test of the bound refuses an add is not recorded, and
// TestOfferBound is what pins each test.
func (w *world) amount(pick func(int) int) uint64 {
	if !w.tight {
		return testAmount * uint64(1+pick(4))
	}

	f := w.nodes[0].l.Funding()

	return uint64(pick(int(f.InitLocal+f.InitRemote)/2 + 2))
}

// step takes one random action. pick(n) returns a choice in [0, n).
func (w *world) step(pick func(int) int) {
	i := pick(2)
	switch pick(12) {
	case 0, 1:
		// Adds draw both lock kinds, so that tables mix HTLCs and
		// PTLCs and the digests the nodes compare cover both.
		lock, amt := LockKind(pick(2)), w.amount(pick)
		w.command(i, fmt.Sprintf("add %v %d", lock, amt),
			func(l Ledger) (Ledger, Step, error) {
				return l.Add(lock, amt)
			})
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

// TestHarnessAmounts drives random workloads through two ledgers of a small
// channel, with random opening balances and limits and amounts on the
// scale of the channel, so that the bound on offers refuses adds. After every step it checks every
// invariant of TestHarnessProperties and, in checkAmounts, that no balance
// is negative and the total is conserved in every commitment either node
// holds. An honest node refuses its own add that breaks the bound, so the
// HonestNeverFails check of deliver also shows that the receiver accepts
// every add the sender sent.
func TestHarnessAmounts(t *testing.T) {
	t.Parallel()

	rapid.Check(t, func(rt *rapid.T) {
		capacity := uint64(rapid.IntRange(0, 40).Draw(rt, "capacity"))
		local := uint64(rapid.IntRange(0, int(capacity)).Draw(rt, "local"))
		f := Funding{InitLocal: local, InitRemote: capacity - local}

		limit := func(label string, hi int) PerParty {
			return PerParty{
				Local: uint64(rapid.IntRange(0, hi).Draw(rt,
					label+" local")),
				Remote: uint64(rapid.IntRange(0, hi).Draw(rt,
					label+" remote")),
			}
		}
		lim := Limits{
			Reserve:     limit("reserve", 10),
			Minimum:     limit("minimum", 5),
			MaxAccepted: limit("max accepted", 4),
			MaxInFlight: limit("max in flight", 40),
		}

		w := newWorldWith(rt, f, lim)
		steps := rapid.IntRange(1, 300).Draw(rt, "steps")
		pick := func(n int) int {
			return rapid.IntRange(0, n-1).Draw(rt, "pick")
		}
		for range steps {
			if w.failed {
				break
			}
			w.step(pick)
			w.check()
		}
		w.liveness()
	})
}

// TestHarnessAmountsReach checks that the draws of TestHarnessAmounts are
// not vacuous: over seeded runs of small channels, the bound refuses adds,
// and adds that pass it are fulfilled, so that balances move. It does not
// check which test of the bound refused; TestOfferBound covers each.
func TestHarnessAmountsReach(t *testing.T) {
	t.Parallel()

	var refused, paid int
	for seed := range uint64(40) {
		pick := seeded(seed)
		f := Funding{InitLocal: uint64(pick(30)),
			InitRemote: uint64(pick(30))}
		lim := Limits{
			Reserve:     PerParty{uint64(pick(4)), uint64(pick(4))},
			Minimum:     PerParty{uint64(pick(3)), uint64(pick(3))},
			MaxAccepted: PerParty{uint64(1 + pick(4)), uint64(1 + pick(4))},
			MaxInFlight: PerParty{uint64(pick(40)), uint64(pick(40))},
		}
		w := newWorldWith(t, f, lim)
		for range 2000 {
			if w.failed {
				break
			}
			w.step(pick)
			w.check()
		}
		w.liveness()

		refused += w.unaffordable
		for _, k := range w.nodes[0].l.Local().Table.Keys() {
			if w.nodes[0].l.Local().Table.Status(k) == Fulfilled {
				paid++
			}
		}
	}
	t.Logf("40 runs: %d adds refused by the bound, %d HTLCs fulfilled",
		refused, paid)
	require.Positive(t, refused)
	require.Positive(t, paid)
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
