// Command gen writes the data of the differential check between package
// ledger and the Lean model in docs/formal/lean: it runs two ledgers against
// each other from a fixed seed, records every call on either of them as the
// ledger before, the input and what the Go method returned, and prints the
// records as a Lean module. The Lean build then runs the model with the
// bound on offers, Ledger.execA, on each record's ledger and input and
// compares.
//
// The Lean model takes an HTLC's amount as a function of its key, fixed for
// the whole run, and not as a field of the add. So each channel draws an
// amount for every id each node may offer, and every add of that id, sent
// or received, carries it; an add a node replays or offers again after a
// restart takes the same amount. The generator checks this on every ledger
// it records.
//
// The program lives here, and not in a test, so that the data is a file the
// Lean build reads and `make lean` can tell when it is stale.
package main

import (
	"bufio"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"regexp"
	"strconv"
	"strings"

	"github.com/roasbeef/pq-lightning-channels/ledger"
)

const (
	// worlds is the number of channels run from the seed.
	worlds = 36

	// actions is the number of actions taken on each channel.
	actions = 60
)

// reasons maps each error value of package ledger to the name of its
// constructor in the Lean type Reason.
var reasons = []struct {
	err  error
	name string
}{
	{ledger.ErrNotHolder, "notHolder"},
	{ledger.ErrAlreadySigned, "alreadySigned"},
	{ledger.ErrNothingToSign, "nothingToSign"},
	{ledger.ErrHolder, "holder"},
	{ledger.ErrTurnInProgress, "turnInProgress"},
	{ledger.ErrRequestOutstanding, "requestOutstanding"},
	{ledger.ErrOutOfTurn, "outOfTurn"},
	{ledger.ErrEmptyTurn, "emptyTurn"},
	{ledger.ErrBadHtlcID, "badHtlcId"},
	{ledger.ErrNotRemovable, "notRemovable"},
	{ledger.ErrAlreadyRemoved, "alreadyRemoved"},
	{ledger.ErrWrongHeight, "wrongHeight"},
	{ledger.ErrWrongDigest, "wrongDigest"},
	{ledger.ErrBadSignature, "badSignature"},
	{ledger.ErrUnexpectedRevocation, "unexpectedRevocation"},
	{ledger.ErrWrongRevocation, "wrongRevocation"},
	{ledger.ErrUnexpectedYield, "unexpectedYield"},
	{ledger.ErrUnexpectedReestablish, "unexpectedReestablish"},
	{ledger.ErrCannotSync, "cannotSync"},
}

// leanErr returns the Lean term for an error a ledger method returned: an
// AmtErr. The bound's refusal is AmtErr.cannotAfford, which does not say
// whether the add was local or received, so it panics unless a local add was
// refused and a received one was a violation.
func leanErr(err error, local bool) string {
	kind := "violate"
	var refusal *ledger.Refusal
	if errors.As(err, &refusal) {
		kind = "refuse"
	}

	if errors.Is(err, ledger.ErrCannotAfford) {
		if (kind == "refuse") != local {
			panic(fmt.Sprintf("gen: %v from the wrong side", err))
		}

		return ".error .cannotAfford"
	}

	for _, r := range reasons {
		if errors.Is(err, r.err) {
			return fmt.Sprintf(".error (.ledger (.%s .%s))", kind,
				r.name)
		}
	}

	panic(fmt.Sprintf("gen: unknown error %v", err))
}

// leanBool returns the Lean term for a boolean.
func leanBool(b bool) string {
	return strconv.FormatBool(b)
}

// leanStatus returns the Lean term for a status.
func leanStatus(s ledger.Status) string {
	return "." + s.String()
}

// leanLock returns the Lean term for a lock kind.
func leanLock(k ledger.LockKind) string {
	return "." + k.String()
}

// leanCol returns the Lean term for a column: the values of ids 0 to the
// greatest id present, with gap for an id the map does not hold. A status
// column fills a gap with absent and a lock column with hash, as a Go map
// read of a missing key does.
func leanCol(col map[uint64]string, gap string) string {
	var n uint64
	for id := range col {
		n = max(n, id+1)
	}

	parts := make([]string, n)
	for id := range n {
		parts[id] = gap
		if s, ok := col[id]; ok {
			parts[id] = s
		}
	}

	return "[" + strings.Join(parts, ", ") + "]"
}

// leanTable returns the Lean term for a table: the two status columns, then
// the two lock columns.
func leanTable(t ledger.Table) string {
	cols := [2]map[uint64]string{{}, {}}
	locks := [2]map[uint64]string{{}, {}}
	for _, k := range t.Keys() {
		cols[k.Offerer][k.ID] = leanStatus(t.Status(k))
		locks[k.Offerer][k.ID] = leanLock(t.Lock(k))
	}

	return fmt.Sprintf("⟨%s, %s, %s, %s⟩",
		leanCol(cols[ledger.Local], ".absent"),
		leanCol(cols[ledger.Remote], ".absent"),
		leanCol(locks[ledger.Local], ".hash"),
		leanCol(locks[ledger.Remote], ".hash"))
}

// leanCommitment returns the Lean term for a commitment.
func leanCommitment(c ledger.Commitment) string {
	return fmt.Sprintf("⟨%d, %s⟩", c.Height, leanTable(c.Table))
}

var (
	// digestRE matches the string form of a ledger.Digest.
	digestRE = regexp.MustCompile(`^owner=(first|second) h=(\d+) \{(.*)\}$`)

	// entryRE matches one entry of a digest:
	// offerer/id=status:lock:amount.
	entryRE = regexp.MustCompile(
		`^(first|second)/(\d+)=(\w+):(hash|point):(\d+)$`)
)

// leanDigest returns the Lean term for a digest. The Go digest is a string
// that names the owner, the height and each HTLC by node id order; the Lean
// structure holds the same facts, with the statuses and the lock kinds in
// separate columns, and without the amounts, which the Lean model takes from
// the channel's Funding. The tables the digests are computed from are
// checked against that Funding (checkAmounts).
func leanDigest(d ledger.Digest) string {
	m := digestRE.FindStringSubmatch(string(d))
	if m == nil {
		panic(fmt.Sprintf("gen: digest %q", d))
	}

	cols := map[string]map[uint64]string{"first": {}, "second": {}}
	locks := map[string]map[uint64]string{"first": {}, "second": {}}
	for _, e := range strings.Fields(m[3]) {
		em := entryRE.FindStringSubmatch(e)
		if em == nil {
			panic(fmt.Sprintf("gen: digest entry %q", e))
		}

		id, err := strconv.ParseUint(em[2], 10, 64)
		if err != nil {
			panic(err)
		}
		cols[em[1]][id] = "." + em[3]
		locks[em[1]][id] = "." + em[4]
	}

	return fmt.Sprintf("⟨%s, %s, %s, %s, %s, %s⟩",
		leanBool(m[1] == "first"), m[2],
		leanCol(cols["first"], ".absent"),
		leanCol(cols["second"], ".absent"),
		leanCol(locks["first"], ".hash"),
		leanCol(locks["second"], ".hash"))
}

// leanUpdate returns the Lean term for an update, without its amount.
func leanUpdate(u ledger.Update) string {
	return fmt.Sprintf("⟨.%v, %d, %s⟩", u.Kind, u.ID, leanLock(u.Lock))
}

// leanUpdates returns the Lean term for a list of updates.
func leanUpdates(us []ledger.Update) string {
	parts := make([]string, len(us))
	for i, u := range us {
		parts[i] = leanUpdate(u)
	}

	return "[" + strings.Join(parts, ", ") + "]"
}

// leanInFlight returns the Lean term for an in-flight record.
func leanInFlight(f ledger.InFlight) string {
	return fmt.Sprintf("⟨%s, %s⟩", leanCommitment(f.Commitment),
		leanDigest(f.Digest))
}

// leanTurn returns the Lean term for a turn.
func leanTurn(t ledger.Turn) string {
	switch t := t.(type) {
	case ledger.HoldIdle:
		return ".holdIdle"
	case ledger.Building:
		return ".building " + leanUpdates(t.Updates)
	case ledger.Signed:
		return fmt.Sprintf(".signed %s %s", leanUpdates(t.Updates),
			leanInFlight(t.Pending))
	case ledger.Revoked:
		return ".revoked " + leanUpdates(t.Updates)
	case ledger.WaitIdle:
		return ".waitIdle " + leanBool(t.Requested)
	case ledger.Following:
		return ".following " + leanUpdates(t.Updates)
	case ledger.Answered:
		return ".answered " + leanInFlight(t.Pending)
	default:
		panic(fmt.Sprintf("gen: turn %T", t))
	}
}

// leanLedger returns the Lean term for a ledger.
func leanLedger(l ledger.Ledger) string {
	return fmt.Sprintf("⟨%s, %s, %s, %s⟩", leanBool(l.Lesser()),
		leanCommitment(l.Local()), leanCommitment(l.Remote()),
		leanTurn(l.Turn()))
}

// leanReest returns the Lean term for a channel_reestablish.
func leanReest(m ledger.ChannelReestablish) string {
	return fmt.Sprintf("⟨%d, %d, %s⟩", m.NextCommitmentNumber,
		m.NextRevocationNumber, leanBool(m.TurnUnfinished))
}

// leanMsg returns the Lean term for a message.
func leanMsg(m ledger.Message) string {
	switch m := m.(type) {
	case ledger.UpdateMsg:
		return ".update " + leanUpdate(m.Update)
	case ledger.CommitmentSigned:
		return fmt.Sprintf(".commitSig ⟨%d, %s, %s⟩", m.Height,
			leanDigest(m.Digest), leanBool(m.Verified))
	case ledger.RevokeAndAck:
		return fmt.Sprintf(".revokeAndAck %d", m.Height)
	case ledger.UpdateNoop:
		return ".noop"
	case ledger.Yield:
		return ".yield"
	case ledger.ChannelReestablish:
		return ".reestablish " + leanReest(m)
	default:
		panic(fmt.Sprintf("gen: message %T", m))
	}
}

// leanMsgs returns the Lean term for a list of messages.
func leanMsgs(ms []ledger.Message) string {
	parts := make([]string, len(ms))
	for i, m := range ms {
		parts[i] = leanMsg(m)
	}

	return "[" + strings.Join(parts, ", ") + "]"
}

// node is one node of a channel: its ledger and its disk.
type node struct {
	l    ledger.Ledger
	disk ledger.Restored
}

// world is a channel: two nodes, the messages in flight to each, the names
// of the Lean definitions of each node's limits and funding, and the amount
// of each id each node offers.
type world struct {
	nodes [2]node
	queue [2][]ledger.Message
	names [2]string
	amts  [2][]uint64
}

// maxID is one more than the greatest id a node offers in a channel: at most
// one add per action, and a strange update's id is below 4.
const maxID = actions + 4

// amount returns the amount of the add with the given id offered by node i.
func (w *world) amount(i int, id uint64) uint64 {
	if id >= maxID {
		panic(fmt.Sprintf("gen: id %d past maxID", id))
	}

	return w.amts[i][id]
}

// checkUpdates panics unless every add among us, sent by node i, carries the
// amount of its id.
func (w *world) checkUpdates(i int, us []ledger.Update) {
	for _, u := range us {
		if u.Kind == ledger.Add && u.Amount != w.amount(i, u.ID) {
			panic(fmt.Sprintf("gen: %v from node %d", u, i))
		}
	}
}

// checkTable panics unless every entry of a table of node i carries the
// amount of its key.
func (w *world) checkTable(i int, t ledger.Table) {
	for _, k := range t.Keys() {
		j := i
		if k.Offerer == ledger.Remote {
			j = 1 - i
		}
		if t.Amount(k) != w.amount(j, k.ID) {
			panic(fmt.Sprintf("gen: %v=%d in a table of node %d", k,
				t.Amount(k), i))
		}
	}
}

// checkAmounts panics unless every entry and every update of a ledger of
// node i carries the amount the Lean side's Funding gives its key, so that
// leaving the amounts out of the Lean terms loses nothing.
func (w *world) checkAmounts(i int, l ledger.Ledger) {
	w.checkTable(i, l.Local().Table)
	w.checkTable(i, l.Remote().Table)
	if p, ok := l.InFlight(); ok {
		w.checkTable(i, p.Commitment.Table)
	}

	switch t := l.Turn().(type) {
	case ledger.Building:
		w.checkUpdates(i, t.Updates)
	case ledger.Signed:
		w.checkUpdates(i, t.Updates)
	case ledger.Revoked:
		w.checkUpdates(i, t.Updates)
	case ledger.Following:
		w.checkUpdates(1-i, t.Updates)
	}
}

// balances returns the Lean term for Case.bal: the balances Go gives for a
// ledger's commitment, its record of the peer's and its in-flight
// commitment, if any.
func balances(l ledger.Ledger) string {
	tables := []ledger.Table{l.Local().Table, l.Remote().Table}
	if p, ok := l.InFlight(); ok {
		tables = append(tables, p.Commitment.Table)
	}

	f := l.Funding()
	var parts []string
	for _, t := range tables {
		parts = append(parts,
			strconv.FormatUint(f.Balance(t, ledger.Local), 10),
			strconv.FormatUint(f.Balance(t, ledger.Remote), 10))
	}

	return "[" + strings.Join(parts, ", ") + "]"
}

// gen holds the generator's state: the source of choices, the output and
// the counts printed at the end, by kind of call and by reconnection plan.
type gen struct {
	rng          *rand.Rand
	out          *bufio.Writer
	cases        int
	oks          int
	unaffordable int
	kinds        map[string]int
	plans        map[string]int
}

// record prints one case of node i of w: the node's limits and funding, the
// ledger before, the input, the result, and the balances after. A
// successful result is the next ledger, whether the step wrote, and what it
// sent. It panics if a step that writes does not write the next ledger's
// persisted state, since the Lean side reconstructs the write from that, and
// if a ledger carries an amount other than its key's.
func (g *gen) record(w *world, i int, kind string, before ledger.Ledger,
	op string, next ledger.Ledger, persist *ledger.Restored,
	send []ledger.Message, err error) {

	w.checkAmounts(i, before)

	want, bal := "", "[]"
	switch {
	case err != nil:
		want = leanErr(err, kind == "add")
		g.kinds[kind+" error"]++
		if errors.Is(err, ledger.ErrCannotAfford) {
			g.unaffordable++
			g.kinds[kind+" unaffordable"]++
		}

	default:
		if persist != nil && !persist.Equal(next.Restore()) {
			panic("gen: a step wrote a state other than its own")
		}
		w.checkAmounts(i, next)

		want = fmt.Sprintf(".ok (%s, %s, %s)", leanLedger(next),
			leanBool(persist != nil), leanMsgs(send))
		bal = balances(next)
		g.oks++
		g.kinds[kind+" ok"]++
	}

	fmt.Fprintf(g.out, "def c%d : Case :=\n  ⟨l%s, f%s,\n   %s,\n   "+
		"%s,\n   %s,\n   %s⟩\n\n", g.cases, w.names[i], w.names[i],
		leanLedger(before), op, want, bal)
	g.cases++
}

// call runs a ledger method on node i of w, records it, and on success
// installs the result and queues what it sends.
func (g *gen) call(w *world, i int, kind, op string,
	f func(ledger.Ledger) (ledger.Ledger, ledger.Step, error)) bool {

	n := &w.nodes[i]
	next, step, err := f(n.l)
	g.record(w, i, kind, n.l, op, next, step.Persist, step.Send, err)
	if err != nil {
		return false
	}

	n.l = next
	if step.Persist != nil {
		n.disk = *step.Persist
	}
	w.queue[1-i] = append(w.queue[1-i], step.Send...)

	return true
}

// probe records a call on node i without installing its result, so that
// inputs an honest peer would not send are covered too.
func (g *gen) probe(w *world, i int, kind, op string,
	f func(ledger.Ledger) (ledger.Ledger, ledger.Step, error)) {

	l := w.nodes[i].l
	next, step, err := f(l)
	g.record(w, i, kind, l, op, next, step.Persist, step.Send, err)
}

// receive returns the call that delivers m.
func receive(m ledger.Message) func(ledger.Ledger) (ledger.Ledger,
	ledger.Step, error) {

	return func(l ledger.Ledger) (ledger.Ledger, ledger.Step, error) {
		return l.Receive(m)
	}
}

// reconnect returns the call that restarts a node from its disk and
// answers the peer's channel_reestablish. The step it reports writes
// nothing and sends the plan's messages, as the Lean model's reconnect does.
func (g *gen) reconnect(disk ledger.Restored,
	peer ledger.ChannelReestablish) func(ledger.Ledger) (ledger.Ledger,
	ledger.Step, error) {

	return func(l ledger.Ledger) (ledger.Ledger, ledger.Step, error) {
		if !disk.Equal(l.Restore()) {
			panic("gen: the disk is not the ledger's persisted state")
		}

		next, plan, err := disk.Reestablish(peer)
		if err != nil {
			return l, ledger.Step{}, err
		}
		g.plans[fmt.Sprintf("%T", plan)]++

		return next, ledger.Step{Send: plan.Messages()}, nil
	}
}

// strange returns a message an honest peer might not send now to node i:
// one of the messages in flight in either direction, or a fixed one. An add
// is given the amount of its id as an add of node i's peer, which is how
// node i reads it.
func (g *gen) strange(w *world, i int) ledger.Message {
	var pool []ledger.Message
	pool = append(pool, w.queue[0]...)
	pool = append(pool, w.queue[1]...)
	pool = append(pool, ledger.UpdateNoop{}, ledger.Yield{},
		ledger.RevokeAndAck{Height: uint64(g.rng.IntN(4))},
		ledger.UpdateMsg{Update: ledger.Update{
			Kind: ledger.UpdateKind(1 + g.rng.IntN(3)),
			ID:   uint64(g.rng.IntN(4)),
			Lock: ledger.LockKind(g.rng.IntN(2)),
		}},
		ledger.ChannelReestablish{},

		// An add with the id node i expects next, which is
		// refused only if the bound refuses it.
		ledger.UpdateMsg{Update: ledger.Update{
			Kind: ledger.Add,
			ID:   expectedID(w.nodes[i].l),
			Lock: ledger.LockKind(g.rng.IntN(2)),
		}},
	)

	m := pool[g.rng.IntN(len(pool))]
	if um, ok := m.(ledger.UpdateMsg); ok && um.Update.Kind == ledger.Add {
		um.Update.Amount = w.amount(1-i, um.Update.ID)
		m = um
	}

	return m
}

// expectedID returns the id a ledger expects of the peer's next add.
func expectedID(l ledger.Ledger) uint64 {
	id := l.Local().Table.NextID(ledger.Remote)
	if t, ok := l.Turn().(ledger.Following); ok {
		for _, u := range t.Updates {
			if u.Kind == ledger.Add {
				id++
			}
		}
	}

	return id
}

// nextID returns the id node i's next add takes, if it may add now.
func nextID(l ledger.Ledger) uint64 {
	id := l.Local().Table.NextID(ledger.Local)
	if t, ok := l.Turn().(ledger.Building); ok {
		for _, u := range t.Updates {
			if u.Kind == ledger.Add {
				id++
			}
		}
	}

	return id
}

// removalID returns the id for a removal by node n: mostly an HTLC of the
// peer that is live in the node's commitment, if there is one, and otherwise
// any small id.
func (g *gen) removalID(n *node) uint64 {
	var live []uint64
	table := n.l.Local().Table
	for _, k := range table.Keys() {
		if k.Offerer == ledger.Remote && table.Status(k) == ledger.Live {
			live = append(live, k.ID)
		}
	}
	if len(live) > 0 && g.rng.IntN(5) > 0 {
		return live[g.rng.IntN(len(live))]
	}

	return uint64(g.rng.IntN(4))
}

// act takes one random action on w. It reports false if the channel failed
// and the world must be dropped.
func (g *gen) act(w *world) bool {
	// Half of the actions deliver a message, if one is in flight.
	if g.rng.IntN(2) == 0 {
		i := g.rng.IntN(2)
		if len(w.queue[i]) == 0 {
			i = 1 - i
		}
		if len(w.queue[i]) > 0 {
			m := w.queue[i][0]
			w.queue[i] = w.queue[i][1:]

			// One commitment_signed in sixteen arrives with a bad
			// half.
			cs, ok := m.(ledger.CommitmentSigned)
			if ok && g.rng.IntN(16) == 0 {
				cs.Verified = false
				m = cs
			}

			return g.call(w, i, "receive",
				fmt.Sprintf(".receive (%s)", leanMsg(m)), receive(m))
		}
	}

	// Three commands in four go to the node that holds the turn, so that
	// most of them are allowed.
	i := g.rng.IntN(2)
	if g.rng.IntN(4) > 0 && !w.nodes[i].l.HoldsTurn() {
		i = 1 - i
	}

	switch g.rng.IntN(17) {
	case 0, 1, 2:
		// An add draws its lock kind, so that tables mix HTLCs and
		// PTLCs.
		lock := ledger.LockKind(g.rng.IntN(2))
		amt := w.amount(i, nextID(w.nodes[i].l))
		g.call(w, i, "add", ".add "+leanLock(lock),
			func(l ledger.Ledger) (ledger.Ledger, ledger.Step,
				error) {

				return l.Add(lock, amt)
			})

	case 3, 4:
		id := g.removalID(&w.nodes[i])
		g.call(w, i, "fulfill", fmt.Sprintf(".fulfill %d", id),
			func(l ledger.Ledger) (ledger.Ledger, ledger.Step,
				error) {

				return l.Fulfill(id)
			})

	case 5, 6:
		id := g.removalID(&w.nodes[i])
		g.call(w, i, "fail", fmt.Sprintf(".fail %d", id),
			func(l ledger.Ledger) (ledger.Ledger, ledger.Step,
				error) {

				return l.Fail(id)
			})

	case 7, 8, 9:
		g.call(w, i, "sign", ".sign", ledger.Ledger.Sign)

	case 10, 11:
		g.call(w, 1-i, "request", ".requestTurn",
			ledger.Ledger.RequestTurn)

	case 12:
		// A restart of both nodes, which drops what is in flight.
		w.queue = [2][]ledger.Message{}
		peers := [2]ledger.ChannelReestablish{
			w.nodes[1].disk.ChannelReestablish(),
			w.nodes[0].disk.ChannelReestablish(),
		}
		for j := range 2 {
			ok := g.call(w, j, "reconnect",
				".reconnect "+leanReest(peers[j]),
				g.reconnect(w.nodes[j].disk, peers[j]))
			if !ok {
				return false
			}
		}

	case 13, 14:
		// A message the peer should not send now. Not installed.
		m := g.strange(w, i)
		g.probe(w, i, "strange receive",
			fmt.Sprintf(".receive (%s)", leanMsg(m)), receive(m))

	case 16:
		// An add the node that does not hold the turn expects next,
		// with its id's amount, which the peer may not be able to
		// afford. Not installed.
		j := i
		if w.nodes[j].l.HoldsTurn() {
			j = 1 - j
		}
		id := expectedID(w.nodes[j].l)
		m := ledger.UpdateMsg{Update: ledger.Update{
			Kind: ledger.Add, ID: id,
			Lock:   ledger.LockKind(g.rng.IntN(2)),
			Amount: w.amount(1-j, id),
		}}
		g.probe(w, j, "strange receive",
			fmt.Sprintf(".receive (%s)", leanMsg(m)), receive(m))

	default:
		// A channel_reestablish with arbitrary counters. Not installed.
		h := int(w.nodes[i].l.Local().Height)
		peer := ledger.ChannelReestablish{
			NextCommitmentNumber: uint64(h + g.rng.IntN(4)),
			NextRevocationNumber: uint64(max(h-1, 0) + g.rng.IntN(3)),
			TurnUnfinished:       g.rng.IntN(2) == 0,
		}
		g.probe(w, i, "strange reconnect",
			".reconnect "+leanReest(peer),
			g.reconnect(w.nodes[i].disk, peer))
	}

	return true
}

// newWorld returns channel n, with its funding, limits and amounts drawn,
// and prints the Lean definitions of each node's limits and funding. One
// channel in three is tight, so that each test of the bound refuses adds.
// The others are roomy: large balances and limits, so that most adds pass
// and their runs reach deep into the turn protocol.
func (g *gen) newWorld(n int) *world {
	w := &world{}
	roomy := n%3 != 2

	// draw returns a value in [lo, hi].
	draw := func(lo, hi int) uint64 {
		return uint64(lo + g.rng.IntN(hi-lo+1))
	}

	var (
		init                         [2]uint64
		reserve, minimum, cnt, value [2]uint64
	)
	for i := range 2 {
		if roomy {
			init[i] = draw(500_000, 1_000_000)
			reserve[i] = draw(0, 10_000)
			minimum[i] = draw(0, 1)
			cnt[i] = draw(30, 483)
			value[i] = draw(500_000, 1_000_000)
		} else {
			init[i] = draw(0, 20_000)
			reserve[i] = draw(0, 3_000)
			minimum[i] = draw(0, 1_000)
			cnt[i] = draw(1, 5)
			value[i] = draw(0, 15_000)
		}

		w.amts[i] = make([]uint64, maxID)
		for id := range w.amts[i] {
			switch g.rng.IntN(16) {
			case 0:
				w.amts[i][id] = 0
			case 1:
				w.amts[i][id] = draw(1, 1_000)
			case 2:
				w.amts[i][id] = draw(10_000, 30_000)
			default:
				w.amts[i][id] = draw(1, 5_000)
			}
		}
	}

	// Node 0 is the lesser node. Node 1 holds the same channel with the
	// parties exchanged.
	f := ledger.Funding{InitLocal: init[0], InitRemote: init[1]}
	lim := ledger.Limits{
		Reserve:     ledger.PerParty{Local: reserve[0], Remote: reserve[1]},
		Minimum:     ledger.PerParty{Local: minimum[0], Remote: minimum[1]},
		MaxAccepted: ledger.PerParty{Local: cnt[0], Remote: cnt[1]},
		MaxInFlight: ledger.PerParty{Local: value[0], Remote: value[1]},
	}
	for i := range 2 {
		l := ledger.New(true, f, lim)
		if i == 1 {
			l = ledger.New(false, f.ForPeer(), lim.ForPeer())
		}
		w.nodes[i] = node{l: l, disk: l.Restore()}
		w.names[i] = fmt.Sprintf("%d%c", n, 'a'+i)
		g.printChannel(w, i)
	}

	return w
}

// leanNats returns the Lean term for a list of natural numbers.
func leanNats(ns []uint64) string {
	parts := make([]string, len(ns))
	for i, n := range ns {
		parts[i] = strconv.FormatUint(n, 10)
	}

	return "[" + strings.Join(parts, ", ") + "]"
}

// leanPair returns the Lean term for a per-party value.
func leanPair(v ledger.PerParty) string {
	return fmt.Sprintf("(%d, %d)", v.Local, v.Remote)
}

// printChannel prints the Lean definitions of node i's limits and funding,
// from its own point of view.
func (g *gen) printChannel(w *world, i int) {
	l := w.nodes[i].l
	lim, f := l.Limits(), l.Funding()
	fmt.Fprintf(g.out, "def l%s : Limits :=\n  mkLimits %s %s %s %s\n\n",
		w.names[i], leanPair(lim.Reserve), leanPair(lim.Minimum),
		leanPair(lim.MaxAccepted), leanPair(lim.MaxInFlight))
	fmt.Fprintf(g.out, "def f%s : Funding :=\n  mkFunding\n    %s\n    "+
		"%s\n    %d %d\n\n", w.names[i], leanNats(w.amts[i]),
		leanNats(w.amts[1-i]), f.InitLocal, f.InitRemote)
}

func main() {
	g := &gen{
		rng:   rand.New(rand.NewPCG(4, 2026)),
		out:   bufio.NewWriter(os.Stdout),
		kinds: make(map[string]int),
		plans: make(map[string]int),
	}
	defer g.out.Flush()

	fmt.Fprint(g.out, `import PqChannels.Vectors.Case

/-!
# Recorded calls of the Go ledger

Generated by docs/formal/lean/gen from package ledger. Do not edit: run
`+"`make lean-vectors`"+`. Each case is a channel's limits and amounts, a
ledger, an input, what the Go method returned for them, and the balances Go
gives for the ledger after.
-/

namespace PqChannels.Ledger.Vectors

`)

	for n := range worlds {
		w := g.newWorld(n)

		for range actions {
			if !g.act(w) {
				break
			}
		}
	}

	fmt.Fprint(g.out, "/-- Every recorded case, in order. -/\n"+
		"def all : Array Case := #[\n")
	for i := range g.cases {
		sep := ","
		if i == g.cases-1 {
			sep = ""
		}
		fmt.Fprintf(g.out, "  c%d%s\n", i, sep)
	}
	fmt.Fprintf(g.out, "]\n\n/-- The number of cases the generator wrote. "+
		"-/\ndef count : Nat := %d\n\n"+
		"/-- The number of cases in which the Go method succeeded. -/\n"+
		"def okCount : Nat := %d\n\n"+
		"/-- The number of cases the bound on offers refused. -/\n"+
		"def unaffordableCount : Nat := %d\n\n"+
		"end PqChannels.Ledger.Vectors\n", g.cases, g.oks,
		g.unaffordable)

	// The counts by kind go to standard error, for the README.
	for _, r := range []string{"add", "fulfill", "fail", "sign", "request",
		"receive", "reconnect", "strange receive", "strange reconnect"} {

		fmt.Fprintf(os.Stderr, "%-18s ok %4d  error %4d  "+
			"unaffordable %4d\n", r, g.kinds[r+" ok"],
			g.kinds[r+" error"], g.kinds[r+" unaffordable"])
	}
	fmt.Fprintf(os.Stderr, "%-18s ok %4d  total %4d\n", "all", g.oks,
		g.cases)
	for _, p := range []string{"Resume", "Await", "ReplayTurn",
		"ResendRevocation", "ResendAnswer"} {

		fmt.Fprintf(os.Stderr, "plan %-17s %4d\n", p,
			g.plans["ledger."+p])
	}
}
