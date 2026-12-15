package chanfsm

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/lightningnetwork/lnd/protofsm"
	"github.com/roasbeef/pq-lightning-channels/ledger"
	"github.com/roasbeef/pq-lightning-channels/pqsig"
	"github.com/stretchr/testify/require"
)

// This file is the deterministic simulation test of the state machine. Two
// machines, one per node, run under one seeded scheduler on one goroutine
// with no clock. Each node has a disk, a real chansig signer and verifier
// behind the adapter of sigadapter.go, and a driver that carries out the
// effects of each event one at a time: a Persist writes the disk, a Send is
// sealed (which signs) and its wire messages are released one by one. A step
// of the scheduler is one of: a local command, the delivery of the next
// message in one direction, one effect of a node, a failed write, a cut of
// the connection, a crash, a restart, a reconnection, and two byzantine
// events, a flipped bit in a signature in flight and a validly signed
// commitment_signed out of turn. Since effects are carried out one per step,
// a crash lands before a Persist is written, between a Persist and the Send
// after it, and between two messages of one Send. A crashed node keeps only
// its disk and comes back through Restart and channel_reestablish. A cut and
// a failed write take the same path: the driver discards the machine and
// continues from Restart with its disk.
//
// After every step the simulation checks the invariants of the ledger
// harness (ledger/harness_test.go) under the same names, and after the run,
// with faults off, turn liveness. A run that fails prints its seed and its
// transcript; CHANFSM_DST_SEED replays one run.

// simTaint says what is wrong with a message in flight: nothing, a flipped
// bit in its signature, or that it was injected out of turn.
type simTaint uint8

const (
	simHonest simTaint = iota
	simCorrupted
	simInjected
)

// simMsg is a wire message in flight.
type simMsg struct {
	wire  Wire
	taint simTaint
}

// simTodoKind is the kind of one effect a node's driver still has to carry
// out.
type simTodoKind uint8

const (
	todoPersist simTodoKind = iota
	todoSeal
	todoRelease
)

// simTodo is one effect still to carry out: write a state, seal a Send, or
// release one sealed wire message.
type simTodo struct {
	kind  simTodoKind
	state ledger.Restored
	send  Send
	wire  Wire
}

// simNode is one node: its machine, its disk, and the effects of its last
// event it has not carried out yet.
type simNode struct {
	name     string
	lesser   bool
	state    ChanState
	disk     ledger.Restored
	down     bool
	todo     []simTodo
	wrote    bool
	signer   *simSigner
	verifier Verifier
}

// quiet reports whether the node is up and has carried out every effect.
func (n *simNode) quiet() bool {
	return !n.down && len(n.todo) == 0
}

// simStats counts what runs exercised.
type simStats struct {
	runs, steps, turns            int
	crashIdle, crashBeforeWrite   int
	crashBeforeSend, crashMidSend int
	crashAfterWrite               int
	cuts, reconnects              int
	failedWrites                  int
	resent, identical             int
	corruptFails, injectFails     int
	exhausted, live               int
}

// add adds o to s.
func (s *simStats) add(o *simStats) {
	s.runs += o.runs
	s.steps += o.steps
	s.turns += o.turns
	s.crashIdle += o.crashIdle
	s.crashBeforeWrite += o.crashBeforeWrite
	s.crashBeforeSend += o.crashBeforeSend
	s.crashAfterWrite += o.crashAfterWrite
	s.crashMidSend += o.crashMidSend
	s.cuts += o.cuts
	s.failedWrites += o.failedWrites
	s.reconnects += o.reconnects
	s.resent += o.resent
	s.identical += o.identical
	s.corruptFails += o.corruptFails
	s.injectFails += o.injectFails
	s.exhausted += o.exhausted
	s.live += o.live
}

// String formats the counts for the test log.
func (s *simStats) String() string {
	return fmt.Sprintf("%d runs, %d steps, %d turns; crashes: %d idle, "+
		"%d before a write, %d between a write and its send, %d "+
		"before a send, %d mid-send; %d failed writes; %d cuts, %d "+
		"reconnections; %d commitment_signed resent, %d re-signed "+
		"byte-identical; failed on %d corrupted and %d injected "+
		"messages; %d reached the last leaf; %d liveness checks "+
		"passed", s.runs, s.steps, s.turns, s.crashIdle,
		s.crashBeforeWrite, s.crashAfterWrite, s.crashBeforeSend,
		s.crashMidSend, s.failedWrites, s.cuts, s.reconnects, s.resent,
		s.identical, s.corruptFails, s.injectFails, s.exhausted, s.live)
}

// simWorld is one simulated channel.
type simWorld struct {
	t    testing.TB
	seed uint64
	keys *simKeys
	rng  *rand.Rand
	cov  coverage

	nodes [2]*simNode
	up    bool

	// queue[i] holds the messages in flight to node i, in order.
	queue [2][]simMsg

	// Fault weights of this run, drawn from the seed.
	crashW, cutW, failW int
	byzantine           simTaint
	byzAt               int
	byzDone             bool

	failed    bool
	exhausted bool

	// Ghost state, as in the ledger harness. byHeight maps (owner,
	// height) to the digest released for that commitment, and sigs to
	// the signature bytes. revokedBelow[n] is one more than the highest
	// height n revoked; accepted[n] holds the heights n accepted with
	// both halves valid.
	byHeight     map[[2]uint64]ledger.Digest
	sigs         map[[2]uint64][]byte
	revokedBelow [2]uint64
	accepted     [2]map[uint64]bool

	step       int
	transcript []string
	stats      simStats
}

// newSimWorld returns a fresh channel for a seed.
func newSimWorld(t testing.TB, keys *simKeys, seed uint64,
	cov coverage) *simWorld {

	w := &simWorld{
		t:        t,
		seed:     seed,
		keys:     keys,
		rng:      rand.New(rand.NewPCG(seed, seed^0xd57)),
		cov:      cov,
		up:       true,
		byHeight: make(map[[2]uint64]ledger.Digest),
		sigs:     make(map[[2]uint64][]byte),
	}
	w.crashW = w.rng.IntN(4)
	w.cutW = w.rng.IntN(3)
	w.byzantine = simTaint(w.rng.IntN(4))
	if w.byzantine > simInjected {
		w.byzantine = simHonest
	}
	w.failW = w.rng.IntN(3)

	for i := range 2 {
		lesser := i == 0
		l := newLedger(lesser)
		n := &simNode{
			name:     [2]string{"A", "B"}[i],
			lesser:   lesser,
			state:    newTest(lesser),
			disk:     l.Restore(),
			verifier: keys.verifiers[i],
		}
		n.signer = &simSigner{
			w: w, i: i, inner: keys.signers[i],
			digests: make(map[uint64]ledger.Digest),
			sigs:    make(map[uint64][]byte),
		}
		w.nodes[i] = n
		w.accepted[i] = map[uint64]bool{0: true}

		// Leaf 0 of each node signed the other's commitment 0 at
		// funding.
		hk := [2]uint64{uint64(1 - i), 0}
		w.byHeight[hk] = simDigest(l.Remote(), ledger.Remote, lesser)
	}
	w.logf("seed %d crash %d cut %d fail %d byzantine %d", seed,
		w.crashW, w.cutW, w.failW, w.byzantine)

	return w
}

// logf appends a line to the transcript.
func (w *simWorld) logf(format string, args ...any) {
	w.transcript = append(w.transcript, fmt.Sprintf("%d ", w.step)+
		fmt.Sprintf(format, args...))
}

// fatalf fails the run.
func (w *simWorld) fatalf(format string, args ...any) {
	w.t.Helper()
	w.logf("FAIL: "+format, args...)
	w.t.Fatalf(format, args...)
}

// report logs the seed and the transcript of a failed run.
func (w *simWorld) report() {
	if !w.t.Failed() {
		return
	}
	w.t.Logf("simulation failed: seed %d; replay with "+
		"CHANFSM_DST_SEED=%d go test ./chanfsm "+
		"-run TestSimulation -v\n%s", w.seed, w.seed,
		strings.Join(w.transcript, "\n"))
}

// simNodeName mirrors the ledger's node-id-order name of a party.
func simNodeName(p ledger.Party, lesser bool) string {
	if (p == ledger.Local) == lesser {
		return "first"
	}

	return "second"
}

// simCanonical mirrors the ledger's canonical form of a commitment, with the
// parties in node id order, so that two nodes' views can be compared. The
// simulation checks the mirror against every digest the ledger produces.
func simCanonical(c ledger.Commitment, lesser bool) string {
	keys := c.Table.Keys()
	slices.SortStableFunc(keys, func(a, b ledger.HtlcKey) int {
		return strings.Compare(simNodeName(a.Offerer, lesser),
			simNodeName(b.Offerer, lesser))
	})
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		parts = append(parts, fmt.Sprintf("%s/%d=%v:%v:%d",
			simNodeName(k.Offerer, lesser), k.ID, c.Table.Status(k),
			c.Table.Lock(k), c.Table.Amount(k)))
	}

	return fmt.Sprintf("h=%d {%s}", c.Height, strings.Join(parts, " "))
}

// simDigest mirrors the ledger's digest of a commitment of the given owner.
func simDigest(c ledger.Commitment, owner ledger.Party,
	lesser bool) ledger.Digest {

	return ledger.Digest(fmt.Sprintf("owner=%s %s",
		simNodeName(owner, lesser), simCanonical(c, lesser)))
}

// simShort returns the first bytes of a hash of b, for the transcript.
func simShort(b []byte) string {
	h := sha256.Sum256(b)
	return fmt.Sprintf("%x", h[:4])
}

// simEvent names an event for the transcript.
func simEvent(ev Event) string {
	switch e := ev.(type) {
	case PeerUpdate:
		return e.Msg.String()
	case PeerCommitSig:
		return fmt.Sprintf("%v %s", e.Msg, simShort([]byte(e.Msg.Digest)))
	case PeerRevokeAndAck:
		return e.Msg.String()
	case PeerReestablish:
		return e.Msg.String()
	default:
		return strings.TrimPrefix(fmt.Sprintf("%T%+v", ev, ev),
			"chanfsm.")
	}
}

// simLedger returns the ledger of a state that has one.
func simLedger(s ChanState) (ledger.Ledger, bool) {
	l, ok := s.(interface{ Ledger() ledger.Ledger })
	if !ok {
		return ledger.Ledger{}, false
	}

	return l.Ledger(), true
}

// simRestored returns what a state would have on disk: the persisted part of
// its ledger, or the persisted state it holds while offline.
func simRestored(s ChanState) (ledger.Restored, bool) {
	if l, ok := simLedger(s); ok {
		return l.Restore(), true
	}
	if o, ok := s.(interface{ Restored() ledger.Restored }); ok {
		return o.Restored(), true
	}

	return ledger.Restored{}, false
}

// simConnected reports whether a state has a connection: it is working or
// reestablishing.
func simConnected(s ChanState) bool {
	switch s.(type) {
	case *Disconnected, *Failed:
		return false
	default:
		return true
	}
}

// apply applies one event to node i, checks the transition against the
// table and the ledger's persistence discipline, and queues its effects.
func (w *simWorld) apply(i int, ev Event, taint simTaint) {
	w.t.Helper()

	n := w.nodes[i]
	from := n.state
	observe := func(ev Event, from, to ChanState, out []Outbox) {
		checkTransition(w.t, w.cov, from, ev, to, out)
	}
	next, out, err := protofsm.ApplyEventsObserved(
		w.t.Context(), from, ev, &Env{}, observe,
	)
	if err != nil {
		w.fatalf("%s: %v in %v: %v", n.name, simEvent(ev), from, err)
	}
	n.state = next

	var effects []string
	failed := false
	for _, o := range out {
		switch o := o.(type) {
		case Persist:
			n.todo = append(n.todo, simTodo{
				kind: todoPersist, state: o.State,
			})
			effects = append(effects, "persist")

		case Send:
			n.todo = append(n.todo, simTodo{kind: todoSeal, send: o})
			effects = append(effects, fmt.Sprintf("send%v", o.Msgs))

		case Refused:
			effects = append(effects, fmt.Sprintf("refused(%v)",
				o.Err))

		case FailChannel:
			failed = true
			effects = append(effects, fmt.Sprintf("fail(%v)", o.Err))
		}
	}
	w.logf("%s %s: %v -> %v %s", n.name, simEvent(ev), from, next,
		strings.Join(effects, " "))

	w.checkPersisted(n, from, next, out)

	switch {
	case failed && taint == simHonest:
		w.fatalf("HonestNeverFails: %s failed the channel on %v",
			n.name, simEvent(ev))

	case failed:
		w.failed = true
		if taint == simCorrupted {
			w.stats.corruptFails++
		} else {
			w.stats.injectFails++
		}

	case taint == simCorrupted:
		w.fatalf("BothHalves: %s accepted a commitment_signed with "+
			"a corrupted signature", n.name)

	case taint == simInjected:
		w.fatalf("OutOfTurn (rules C1, C6): %s accepted a "+
			"commitment_signed sent out of turn", n.name)
	}

	if cs, ok := ev.(PeerCommitSig); ok && cs.Msg.Verified && !failed {
		w.accepted[i][cs.Msg.Height] = true
	}
}

// checkPersisted checks the ledger harness's persistence discipline on one
// transition: between two states with a ledger, a transition persists
// exactly when the persisted state changes, and writes that state; leaving
// or entering a working state keeps the persisted state.
func (w *simWorld) checkPersisted(n *simNode, from, to ChanState,
	out []Outbox) {

	before, okFrom := simRestored(from)
	after, okTo := simRestored(to)
	if !okFrom || !okTo {
		return
	}

	var write *ledger.Restored
	for _, o := range out {
		if p, ok := o.(Persist); ok {
			write = &p.State
		}
	}
	switch {
	case write == nil && !before.Equal(after):
		w.fatalf("PersistDiscipline: %s changed its persisted state "+
			"from %v to %v without a write", n.name, from, to)

	case write != nil && !write.Equal(after):
		w.fatalf("PersistDiscipline: %s wrote a state other than its "+
			"own", n.name)
	}
}

// effect carries out node i's next effect.
func (w *simWorld) effect(i int) {
	n := w.nodes[i]
	td := n.todo[0]
	n.todo = n.todo[1:]

	switch td.kind {
	case todoPersist:
		n.disk = td.state
		n.wrote = true
		w.logf("%s write %T local=%d remote=%d", n.name,
			td.state.Turn(), td.state.Local().Height,
			td.state.Remote().Height)
		if p, ok := simPending(n.disk); ok {
			want := simDigest(p.Commitment, ledger.Remote, n.lesser)
			if p.Digest != want {
				w.fatalf("digest mirror: %q, ledger %q", want,
					p.Digest)
			}
		}

	case todoSeal:
		wire, err := Seal(n.signer, td.send)
		if err != nil {
			w.sealFailed(i, td.send, err)
			return
		}
		rel := make([]simTodo, 0, len(wire))
		for _, m := range wire {
			rel = append(rel, simTodo{kind: todoRelease, wire: m})
			if m.Sig != nil {
				w.logf("%s sign %v sig %s (%d bytes)", n.name,
					m.Msg, simShort(m.Sig), len(m.Sig))
			}
		}
		n.todo = append(rel, n.todo...)

	case todoRelease:
		w.release(i, td.wire)
	}

	if len(n.todo) == 0 {
		n.wrote = false
		if !w.up && simConnected(n.state) {
			w.fromDisk(i, "lost the connection")
		}
	}
}

// fromDisk discards node i's machine and continues the node from Restart
// with its disk. A driver does this on a lost connection and on a failed
// write, as it does after a crash (rule E1), so no reconnection state is
// ever built from a machine's memory.
func (w *simWorld) fromDisk(i int, why string) {
	n := w.nodes[i]
	n.state = Restart(n.disk)
	w.logf("%s %s: restart from %T", n.name, why, n.disk.Turn())
}

// failWrite makes node i's next effect, a write, fail. The driver carries out
// no later effect of the event, discards the machine and continues from
// Restart with its unchanged disk. The connection drops with it, because a
// machine in Disconnected must send channel_reestablish before anything else.
func (w *simWorld) failWrite(i int) {
	n := w.nodes[i]
	w.stats.failedWrites++
	w.logf("%s write fails; %d effects dropped", n.name, len(n.todo))

	n.todo, n.wrote = nil, false
	w.fromDisk(i, "failed a write")
	if w.up {
		w.dropConn()
	}
}

// sealFailed handles a Send whose signer failed. The only failure an honest
// run may see is the end of the SHRINCS tree; then nothing of the Send goes
// out, and the run stops.
func (w *simWorld) sealFailed(i int, send Send, err error) {
	n := w.nodes[i]
	if !errors.Is(err, pqsig.ErrHeightOutOfRange) {

		w.fatalf("%s: seal: %v", n.name, err)
	}

	var cs ledger.CommitmentSigned
	for _, m := range send.Msgs {
		if c, ok := m.(ledger.CommitmentSigned); ok {
			cs = c
		}
	}
	if cs.Height != 1<<simDepth {
		w.fatalf("%s: seal failed at height %d: %v", n.name, cs.Height,
			err)
	}
	if p, ok := simPending(n.disk); !ok || p.Commitment.Height != cs.Height {
		w.fatalf("%s: the last leaf was passed with %T on disk",
			n.name, n.disk.Turn())
	}

	n.todo = nil
	w.exhausted = true
	w.stats.exhausted++
	w.logf("%s cannot sign height %d, past the last leaf: %v; nothing "+
		"of %v is sent", n.name, cs.Height, err, send.Msgs)
}

// release puts one sealed message of node i on the wire, and records it in
// the ghost state, which checks NoLeafReuse and ExactReplay.
func (w *simWorld) release(i int, m Wire) {
	n := w.nodes[i]
	persist := func(td simTodo) bool { return td.kind == todoPersist }
	if slices.ContainsFunc(n.todo, persist) {
		w.fatalf("PersistDiscipline: %s sends %v before a write of "+
			"the same event", n.name, m.Msg)
	}
	switch msg := m.Msg.(type) {
	case ledger.CommitmentSigned:
		hk := [2]uint64{uint64(1 - i), msg.Height}
		if d, ok := w.byHeight[hk]; ok && d != msg.Digest {
			w.fatalf("NoLeafReuse, ExactReplay: %s signed %s's "+
				"commitment %d as %q and %q", n.name,
				w.nodes[1-i].name, msg.Height, d, msg.Digest)
		}
		if s, ok := w.sigs[hk]; ok {
			if !bytes.Equal(s, m.Sig) {
				w.fatalf("ExactReplay: %s resent commitment %d "+
					"with other signature bytes", n.name,
					msg.Height)
			}
			w.stats.resent++
		}
		w.byHeight[hk] = msg.Digest
		w.sigs[hk] = bytes.Clone(m.Sig)

	case ledger.RevokeAndAck:
		if msg.Height+1 < w.revokedBelow[i] {
			w.fatalf("%s revoked height %d after %d", n.name,
				msg.Height, w.revokedBelow[i])
		}
		w.revokedBelow[i] = msg.Height + 1
	}

	if !w.up {
		w.logf("%s -> %v (dropped)", n.name, m.Msg)
		return
	}
	w.queue[1-i] = append(w.queue[1-i], simMsg{wire: m})
	w.logf("%s -> %v", n.name, m.Msg)
}

// deliver hands node i the next message in flight to it.
func (w *simWorld) deliver(i int) {
	m := w.queue[i][0]
	w.queue[i] = w.queue[i][1:]
	w.apply(i, Open(w.nodes[i].verifier, m.wire), m.taint)
}

// dropConn cuts the connection: everything in flight is lost, and each node
// that is up, connected and between events learns of it and continues from
// its disk. A node that is in the middle of an event learns of it when it
// has carried out the event's effects; what it sends until then is lost.
func (w *simWorld) dropConn() {
	w.up = false
	w.queue = [2][]simMsg{}
	for i, n := range w.nodes {
		if n.quiet() && simConnected(n.state) {
			w.fromDisk(i, "lost the connection")
		}
	}
}

// crash kills node i: it loses its machine and every effect it has not
// carried out, and keeps its disk.
func (w *simWorld) crash(i int) {
	n := w.nodes[i]
	site := "idle"
	switch {
	case len(n.todo) == 0:
		w.stats.crashIdle++
	case n.todo[0].kind == todoPersist:
		site = "before a write"
		w.stats.crashBeforeWrite++
	case n.todo[0].kind == todoSeal && n.wrote:
		site = "between a write and its send"
		w.stats.crashAfterWrite++
	case n.todo[0].kind == todoSeal:
		site = "before a send"
		w.stats.crashBeforeSend++
	default:
		site = "mid-send"
		w.stats.crashMidSend++
	}
	w.logf("crash %s %s", n.name, site)

	n.down, n.todo, n.state, n.wrote = true, nil, nil, false
	if w.up {
		w.dropConn()
	}
}

// restart brings node i back from its disk.
func (w *simWorld) restart(i int) {
	n := w.nodes[i]
	n.down = false
	n.state = Restart(n.disk)
	w.logf("restart %s from %T", n.name, n.disk.Turn())
}

// connect brings the connection up; both nodes send channel_reestablish.
func (w *simWorld) connect() {
	w.up = true
	w.stats.reconnects++
	w.logf("connect")
	w.apply(0, Connect{}, simHonest)
	w.apply(1, Connect{}, simHonest)
}

// corrupt flips one bit of the signature of a commitment_signed in flight.
func (w *simWorld) corrupt() {
	var spots [][2]int
	for i := range 2 {
		for j, m := range w.queue[i] {
			if m.wire.Sig != nil {
				spots = append(spots, [2]int{i, j})
			}
		}
	}
	s := spots[w.rng.IntN(len(spots))]
	m := &w.queue[s[0]][s[1]]
	sig := bytes.Clone(m.wire.Sig)
	bit := w.rng.IntN(len(sig) * 8)
	sig[bit/8] ^= 1 << (bit % 8)
	m.wire.Sig, m.taint = sig, simCorrupted
	w.byzDone = true
	w.logf("corrupt bit %d of %v to %s", bit, m.wire.Msg,
		w.nodes[s[0]].name)
}

// inject queues for node i a commitment_signed out of turn: its peer signs,
// with its real key, node i's next commitment with no updates, which the
// receiver must reject in every phase (rules C6 and C7, and C1's no empty
// turns). The peer's signer is used directly, outside the checks of
// simSigner, because a peer that does this is not honest.
func (w *simWorld) inject(i int) {
	n := w.nodes[i]
	l, _ := simLedger(n.state)
	c := ledger.Commitment{
		Height: l.Local().Height + 1, Table: l.Local().Table,
	}
	d := simDigest(c, ledger.Local, n.lesser)
	sig, err := w.keys.signers[1-i].SignCommitment(c.Height, d)
	if err != nil {
		w.logf("inject to %s: %v", n.name, err)
		return
	}

	w.byzDone = true
	w.queue[i] = append(w.queue[i], simMsg{
		wire: Wire{Msg: ledger.CommitmentSigned{
			Height: c.Height, Digest: d,
		}, Sig: sig},
		taint: simInjected,
	})
	w.logf("inject commitment_signed(h=%d) to %s in %v", c.Height,
		n.name, n.state)
}

// simAction is one thing the scheduler may do next.
type simAction struct {
	weight int
	do     func()
}

// command returns a local command for node i. Mostly it is one the node's
// phase allows, with an HTLC id the peer offered and is live, so that runs
// make turns; one time in eight it is any command, which the machine may
// refuse. An add draws its lock kind, so tables mix HTLCs and PTLCs.
func (w *simWorld) command(i int) Event {
	l, ok := simLedger(w.nodes[i].state)
	var live []uint64
	if ok {
		for _, k := range l.Local().Table.Keys() {
			if k.Offerer == ledger.Remote &&
				l.Local().Table.Status(k) == ledger.Live {

				live = append(live, k.ID)
			}
		}
	}
	id := uint64(len(live))
	if len(live) > 0 && w.rng.IntN(4) > 0 {
		id = live[w.rng.IntN(len(live))]
	}

	phase := ledger.Phase(0)
	if ok && w.rng.IntN(8) > 0 {
		phase = l.Phase()
	}
	switch phase {
	case ledger.PhaseHoldIdle, ledger.PhaseBuilding:
		switch w.rng.IntN(6) {
		case 0, 1:
			return AddHTLC{Lock: w.lock(), Amount: w.amount()}
		case 2:
			return FulfillHTLC{ID: id}
		case 3:
			return FailHTLC{ID: id}
		default:
			return SignCommitment{}
		}

	case ledger.PhaseWaitIdle:
		return RequestTurn{}
	}

	switch w.rng.IntN(5) {
	case 0:
		return AddHTLC{Lock: w.lock(), Amount: w.amount()}
	case 1:
		return FulfillHTLC{ID: id}
	case 2:
		return FailHTLC{ID: id}
	case 3:
		return SignCommitment{}
	default:
		return RequestTurn{}
	}
}

// lock draws the lock kind of an add: a hash lock or a point lock, evenly.
func (w *simWorld) lock() ledger.LockKind {
	return ledger.LockKind(w.rng.IntN(2))
}

// amount draws the amount of an add: one to four times testAmount, which
// the tests' funding and limits always allow.
func (w *simWorld) amount() uint64 {
	return testAmount * uint64(1+w.rng.IntN(4))
}

// actions lists what may happen next, with weights.
func (w *simWorld) actions() []simAction {
	var acts []simAction
	add := func(weight int, do func()) {
		if weight > 0 {
			acts = append(acts, simAction{weight: weight, do: do})
		}
	}

	quiet := true
	for i, n := range w.nodes {
		if n.down {
			quiet = false
			add(60, func() { w.restart(i) })
			continue
		}
		if len(n.todo) > 0 {
			// A crash in the middle of an event is what the
			// simulation is for, so it is likelier there.
			quiet = false
			add(4*w.crashW, func() { w.crash(i) })
			if n.todo[0].kind == todoPersist {
				add(4*w.failW, func() { w.failWrite(i) })
			}
			add(120, func() { w.effect(i) })
			continue
		}
		add(w.crashW, func() { w.crash(i) })

		if len(w.queue[i]) > 0 {
			add(120, func() { w.deliver(i) })
		}
		// Commands come mostly where the phase allows one.
		weight := 6
		if l, ok := simLedger(n.state); ok {
			switch t := l.Turn().(type) {
			case ledger.HoldIdle, ledger.Building:
				weight = 90
			case ledger.WaitIdle:
				if !t.Requested {
					weight = 30
				}
			}
		}
		add(weight, func() { w.apply(i, w.command(i), simHonest) })

		_, working := simLedger(n.state)
		if w.byzantine == simInjected && w.byzReady() && w.up && working &&
			len(w.queue[i]) == 0 {

			add(10, func() { w.inject(i) })
		}
	}

	if !quiet {
		return acts
	}
	if !w.up {
		add(60, w.connect)
	} else {
		add(w.cutW, func() {
			w.stats.cuts++
			w.logf("cut")
			w.dropConn()
		})
	}
	signed := func(m simMsg) bool { return m.wire.Sig != nil }
	if w.byzantine == simCorrupted && w.byzReady() &&
		(slices.ContainsFunc(w.queue[0], signed) ||
			slices.ContainsFunc(w.queue[1], signed)) {

		add(30, w.corrupt)
	}

	return acts
}

// byzReady reports whether the run's byzantine event may happen now: once
// per run, from a step drawn from the seed, so that it does not always end
// the run early.
func (w *simWorld) byzReady() bool {
	return !w.byzDone && w.step >= w.byzAt
}

// once takes one step of the scheduler and checks the invariants.
func (w *simWorld) once() {
	acts := w.actions()
	total := 0
	for _, a := range acts {
		total += a.weight
	}
	pick := w.rng.IntN(total)
	for _, a := range acts {
		if pick < a.weight {
			a.do()
			break
		}
		pick -= a.weight
	}
	w.step++
	w.check()
}

// check asserts the invariants that are not checked as events happen.
func (w *simWorld) check() {
	w.t.Helper()

	// PersistDiscipline: the disk of a node between events is what its
	// machine persisted last.
	for _, n := range w.nodes {
		if !n.quiet() {
			continue
		}
		r, ok := simRestored(n.state)
		if ok && !r.Equal(n.disk) {
			w.fatalf("PersistDiscipline: %s in %v differs from its "+
				"disk", n.name, n.state)
		}
	}

	a, okA := simLedger(w.nodes[0].state)
	b, okB := simLedger(w.nodes[1].state)
	if okA && okB {
		if a.HoldsTurn() && b.HoldsTurn() {
			w.fatalf("TurnExclusive: both hold the turn")
		}

		resting := func(l ledger.Ledger) bool {
			p := l.Phase()
			return p == ledger.PhaseHoldIdle ||
				p == ledger.PhaseWaitIdle
		}
		if resting(a) && resting(b) {
			al := simCanonical(a.Local(), true)
			ar := simCanonical(a.Remote(), true)
			bl := simCanonical(b.Local(), false)
			br := simCanonical(b.Remote(), false)
			if al != bl || ar != bl || br != al {
				w.fatalf("Agreement: A %s/%s, B %s/%s", al, ar,
					bl, br)
			}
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

		w.fatalf("OneInFlight: unrevoked %v", unrevoked)
	}

	// BothHalves.
	for n := range 2 {
		for k := uint64(0); k < w.revokedBelow[n]; k++ {
			if !w.accepted[n][k+1] {
				w.fatalf("BothHalves: %s revoked %d without "+
					"accepting %d", w.nodes[n].name, k, k+1)
			}
		}
	}
}

// settle runs the channel with no faults until nothing is left to do: down
// nodes restart, the connection comes back, every effect is carried out, a
// holder with updates signs, and every message is delivered.
func (w *simWorld) settle() {
	for range 2000 {
		if w.failed || w.exhausted {
			return
		}

		var next func()
		for i, n := range w.nodes {
			switch {
			case next != nil:
			case n.down:
				next = func() { w.restart(i) }
			case len(n.todo) > 0:
				next = func() { w.effect(i) }
			}
		}
		for i, n := range w.nodes {
			if next != nil {
				break
			}
			l, ok := simLedger(n.state)
			switch {
			case len(w.queue[i]) > 0:
				next = func() { w.deliver(i) }
			case ok && l.Phase() == ledger.PhaseBuilding:
				next = func() {
					w.apply(i, SignCommitment{}, simHonest)
				}
			}
		}
		if next == nil && !w.up {
			next = w.connect
		}
		if next == nil {
			return
		}

		next()
		w.step++
		w.check()
	}
	w.fatalf("the channel did not settle")
}

// liveness checks TurnLiveness at the end of a run: once faults stop, a
// node that asks for the turn gets it.
func (w *simWorld) liveness() {
	w.logf("faults off")
	w.settle()
	if w.failed || w.exhausted {
		return
	}

	asker := 0
	if a, ok := simLedger(w.nodes[0].state); ok && a.HoldsTurn() {
		asker = 1
	}
	l, ok := simLedger(w.nodes[asker].state)
	if !ok {
		w.fatalf("TurnLiveness: %s settled in %v",
			w.nodes[asker].name, w.nodes[asker].state)
	}
	if t, ok := l.Turn().(ledger.WaitIdle); !ok || !t.Requested {
		w.apply(asker, RequestTurn{}, simHonest)
	}
	w.settle()
	if w.exhausted {
		return
	}

	l, ok = simLedger(w.nodes[asker].state)
	if !ok || !l.HoldsTurn() {
		w.fatalf("TurnLiveness: %s asked and is in %v",
			w.nodes[asker].name, w.nodes[asker].state)
	}
	w.stats.live++
}

// simRun runs one seeded simulation of the given number of steps, then the
// liveness phase.
func simRun(t testing.TB, keys *simKeys, seed uint64, steps int,
	cov coverage) *simWorld {

	t.Helper()

	w := newSimWorld(t, keys, seed, cov)
	w.byzAt = w.rng.IntN(steps)
	defer w.report()

	for w.step < steps && !w.failed && !w.exhausted {
		w.once()
	}
	w.liveness()

	w.stats.runs = 1
	w.stats.steps = w.step
	w.stats.turns = int(w.nodes[0].disk.Local().Height)

	return w
}

// simSteps returns the length of the run of a seed: 200 to 800 steps, so
// that some runs end with leaves to spare in the tree and some reach its
// last leaf.
func simSteps(seed uint64) int {
	return 200 + int(seed%4)*200
}

// simEnvInt returns an integer from the environment, or def.
func simEnvInt(t testing.TB, name string, def int) int {
	v := os.Getenv(name)
	if v == "" {
		return def
	}
	n, err := strconv.Atoi(v)
	require.NoError(t, err, name)

	return n
}

// simShards is the number of parallel subtests TestSimulation spreads its
// seeds over. Each has its own keys, since a key must not be used from two
// goroutines at once, and runs every simShards-th seed, so the set of seeds
// run is the same as with one shard.
const simShards = 16

// TestSimulation runs the simulation: by default simDefaultRuns seeds of 200
// to 800 steps, spread over simShards parallel subtests. CHANFSM_DST_RUNS
// sets the number of seeds for a longer soak, and CHANFSM_DST_SEED replays
// one run and logs its transcript.
func TestSimulation(t *testing.T) {
	t.Parallel()

	runs := simEnvInt(t, "CHANFSM_DST_RUNS", simDefaultRuns)
	if seed, replay := os.LookupEnv("CHANFSM_DST_SEED"); replay {
		s, err := strconv.ParseUint(seed, 10, 64)
		require.NoError(t, err)
		w := simRun(t, newSimKeys(t), s, simSteps(s), nil)
		t.Logf("%s", strings.Join(w.transcript, "\n"))

		return
	}

	var (
		mu    sync.Mutex
		cov   = make(coverage)
		total simStats
	)
	t.Run("seeds", func(t *testing.T) {
		for shard := range simShards {
			t.Run(strconv.Itoa(shard), func(t *testing.T) {
				t.Parallel()

				keys := newSimKeys(t)
				local := make(coverage)
				var sub simStats
				for r := shard; r < runs; r += simShards {
					w := simRun(t, keys, uint64(r),
						simSteps(uint64(r)), local)
					sub.add(&w.stats)
				}

				mu.Lock()
				defer mu.Unlock()
				total.add(&sub)
				for k, n := range local {
					cov[k] += n
				}
			})
		}
	})
	if t.Failed() {
		return
	}
	t.Logf("%v; %d of %d table entries taken", &total, len(cov),
		len(tableKeys()))

	// The runs must reach what they are meant to test.
	require.Positive(t, total.crashBeforeWrite)
	require.Positive(t, total.crashAfterWrite)
	require.Positive(t, total.crashMidSend)
	require.Positive(t, total.failedWrites)
	require.Positive(t, total.resent)
	require.Positive(t, total.identical)
	require.Positive(t, total.corruptFails)
	require.Positive(t, total.injectFails)
	require.Positive(t, total.live)
	require.Positive(t, total.exhausted)
}

// TestSimulationDeterminism checks that a seed gives the same transcript,
// byte for byte, every time it runs, and that the transcript depends on the
// seed.
func TestSimulationDeterminism(t *testing.T) {
	t.Parallel()

	keys := newSimKeys(t)
	text := func(seed uint64) string {
		w := simRun(t, keys, seed, simSteps(seed), nil)
		return strings.Join(w.transcript, "\n")
	}
	for _, seed := range []uint64{3, 1000} {
		one, two := text(seed), text(seed)
		require.Equal(t, one, two, "seed %d", seed)
		require.NotEqual(t, one, text(seed+1))
	}
}

// TestSimulationLastLeaf runs honest turns until the holder must sign past
// the last leaf of its tree. Leaf 15 signs; at height 16 Seal returns the
// signer's error and nothing of that Send goes out. The machine has already
// persisted the turn, so it stays in Signed, and after a reconnection it
// replays the turn and fails to sign again: the channel neither moves nor
// fails. What should happen instead is open (issue 3 of the repository); the
// test records what the code does.
func TestSimulationLastLeaf(t *testing.T) {
	t.Parallel()

	w := newSimWorld(t, newSimKeys(t), 0, nil)
	defer w.report()

	var holder int
	for turn := 1; !w.exhausted; turn++ {
		require.LessOrEqual(t, turn, 1<<simDepth)
		holder = 1
		a, ok := simLedger(w.nodes[0].state)
		require.True(t, ok)
		if a.HoldsTurn() {
			holder = 0
		}
		w.apply(holder, AddHTLC{Amount: testAmount}, simHonest)
		w.settle()
	}

	h := w.nodes[holder]
	require.IsType(t, &Signed{}, h.state)
	p, ok := simPending(h.disk)
	require.True(t, ok)
	require.EqualValues(t, 1<<simDepth, p.Commitment.Height)
	require.Contains(t, h.signer.sigs, uint64(1<<simDepth-1))
	require.NotContains(t, h.signer.sigs, uint64(1<<simDepth))
	require.Empty(t, w.queue[1-holder])
	peer := w.nodes[1-holder]
	require.IsType(t, &Following{}, peer.state)

	// A reconnection replays the turn, and the signer fails again
	// before anything is sent.
	w.exhausted = false
	w.dropConn()
	w.settle()
	require.True(t, w.exhausted)
	require.IsType(t, &Signed{}, h.state)
	require.IsType(t, &WaitIdle{}, peer.state)
	require.Empty(t, w.queue[1-holder])
	require.Equal(t, 2, w.stats.exhausted)
}
