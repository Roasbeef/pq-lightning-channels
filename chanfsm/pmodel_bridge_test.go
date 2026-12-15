package chanfsm

import (
	"bufio"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/roasbeef/pq-lightning-channels/ledger"
	"github.com/stretchr/testify/require"
)

// This file replays the runs the P model of pmodel/ recorded into the Go
// state machine. The model and the machine were written separately from the
// same spec, so the bridge is a check of each against the other: every node
// of every recorded run becomes a Go machine, every input the model's node
// was given is applied to it, and after each input what the machine emitted
// is printed in the model's trace format and compared with the lines the
// model printed for that input. The first difference fails the test with the
// trace, the line and both sides.
//
// The two nodes of a run are replayed independently, each from its own "in"
// lines, rather than by routing one machine's messages to the other. The
// model's World decides what is delivered, cut or corrupted, and the trace
// records the outcome; feeding it back keeps the replay exactly on the
// model's schedule. Signatures are the package's test fake: a message the
// model received with ok=1 carries the peer's fake signature, one with ok=0
// carries a signature of another key, and a commitment_signed the machine
// sends prints ok=1 only if its sealed signature verifies as the node's.
//
// The two sides differ by design in four places, each mapped below. The
// first three are counted in the test's log:
//
//   - The model refuses a local command given between a reconnection and
//     the peer's channel_reestablish with ErrReestablishing, which the
//     ledger does not have. The machine refuses it in Reestablishing with
//     its own ErrNotReestablished, since it has no ledger to hand it to.
//   - The model fails the channel with ErrNotReestablished for a first
//     message after a reconnection that is not channel_reestablish. The
//     machine fails it with ErrReestablishFirst. The names collide: the
//     machine's ErrNotReestablished is the refusal of the first point.
//   - The model splits a transition that persists and sends into two steps,
//     so World can crash the node between the write and the send. The
//     machine emits Persist and Send as two effects of one transition. When
//     the model printed the persist line of an input and none of its sends,
//     and the node's next input is a crash or a cut, the bridge keeps the
//     machine's Persist (it is on the node's disk, which the restart reads)
//     and drops the machine's Send, as a driver that crashed after the
//     write would.
//
// The fourth is met by every add, so it is not counted:
//
//   - The model has no amounts. The bridge gives every add, a command or a
//     received update_add_htlc, the amount testAmount, which the channel's
//     funding and limits always allow, writes that amount into each entry
//     of a digest it reads from the model (ledgerDigest), and removes it
//     from each digest it prints for the model (modelDigest). Since every
//     entry is worth the same, the mapping loses nothing.

// pmodelTraceDir is where pmodel/check.sh writes the recorded traces.
const pmodelTraceDir = "../pmodel/traces"

// pmodelTraceEnv names an environment variable that, if set, is the directory
// of traces to replay instead of pmodelTraceDir: freshly recorded ones, or an
// altered copy to check that the bridge catches a change.
const pmodelTraceEnv = "CHANFSM_PMODEL_TRACES"

// Names of the machine's own errors, as the bridge prints them. They carry a
// prefix so that they cannot be confused with the model's names, one of which
// is the same word for a different thing.
const (
	goNotReestablished = "chanfsm.ErrNotReestablished"
	goReestablishFirst = "chanfsm.ErrReestablishFirst"
	goChannelFailed    = "chanfsm.ErrChannelFailed"
)

// bridgeErrs names every error a refusal or a failure can carry, so that the
// comparison is by error identity, through errors.Is, and not by message.
var bridgeErrs = []struct {
	name string
	err  error
}{
	{"ErrNotHolder", ledger.ErrNotHolder},
	{"ErrAlreadySigned", ledger.ErrAlreadySigned},
	{"ErrNothingToSign", ledger.ErrNothingToSign},
	{"ErrHolder", ledger.ErrHolder},
	{"ErrTurnInProgress", ledger.ErrTurnInProgress},
	{"ErrRequestOutstanding", ledger.ErrRequestOutstanding},
	{"ErrOutOfTurn", ledger.ErrOutOfTurn},
	{"ErrEmptyTurn", ledger.ErrEmptyTurn},
	{"ErrBadHtlcID", ledger.ErrBadHtlcID},
	{"ErrNotRemovable", ledger.ErrNotRemovable},
	{"ErrAlreadyRemoved", ledger.ErrAlreadyRemoved},
	{"ErrWrongHeight", ledger.ErrWrongHeight},
	{"ErrWrongDigest", ledger.ErrWrongDigest},
	{"ErrBadSignature", ledger.ErrBadSignature},
	{"ErrUnexpectedRevocation", ledger.ErrUnexpectedRevocation},
	{"ErrWrongRevocation", ledger.ErrWrongRevocation},
	{"ErrUnexpectedYield", ledger.ErrUnexpectedYield},
	{"ErrUnexpectedReestablish", ledger.ErrUnexpectedReestablish},
	{"ErrCannotSync", ledger.ErrCannotSync},
	{goNotReestablished, ErrNotReestablished},
	{goReestablishFirst, ErrReestablishFirst},
	{goChannelFailed, ErrChannelFailed},
}

// modelOnlyErrs maps each error name the model prints that the machine does
// not use to the machine's error for the same event: the first two design
// differences in the comment at the top of this file.
var modelOnlyErrs = map[string]string{
	"refuse ErrReestablishing": goNotReestablished,
	"fail ErrNotReestablished": goReestablishFirst,
}

// errName returns the bridge's name of an error, or the error's text in
// brackets if the table does not know it, so that it cannot match a model
// line.
func errName(err error) string {
	for _, e := range bridgeErrs {
		if errors.Is(err, e.err) {
			return e.name
		}
	}

	return fmt.Sprintf("<unknown error %q>", err)
}

// knownErr reports whether the model's error name is in the table.
func knownErr(name string) bool {
	for _, e := range bridgeErrs {
		if e.name == name {
			return true
		}
	}

	return false
}

// planNames are the reconnection plans of the ledger's SyncPlan, by type
// name. E7 is a failure, not a plan.
var planNames = []string{
	"Resume", "Await", "ReplayTurn", "ResendRevocation", "ResendAnswer",
}

// traceIn is one input a model node was given.
type traceIn struct {
	// line is the input's line number in the trace file.
	line int

	// text is the line after "<node> in ".
	text string

	// cmd is the command, for a "cmd" input.
	cmd Event

	// msg and ok are the message and its ok bit, for a "msg" input.
	msg ledger.Message
	ok  bool

	// reconnect is "cut" or "crash" for a reconnection, else empty.
	reconnect string
}

// traceOut is one line a model node printed for an input.
type traceOut struct {
	// line is the line number in the trace file.
	line int

	// text is the line after "<node> out ", with a failure's reason
	// dropped and a model-only error name mapped to the machine's.
	text string

	// raw is the line after "<node> out " as the model printed it.
	raw string
}

// traceStep is one input and what the model printed for it.
type traceStep struct {
	in  traceIn
	out []traceOut
}

// traceNode is one node's side of one recorded run.
type traceNode struct {
	name   string
	lesser bool
	begin  int
	steps  []traceStep
}

// traceRun is one recorded run: both nodes, by name.
type traceRun struct {
	start int
	nodes map[string]*traceNode
	lines int
}

// Patterns of the message and record formats of pmodel/README.md.
var (
	reUpdate = regexp.MustCompile(`^(add|fulfill|fail) id=(\d+)` +
		`(?: lock=(hash|point))?$`)
	reCS = regexp.MustCompile(`^cs h=(\d+) ok=([01]) ` +
		`d=(owner=(?:first|second) h=\d+ \{[^{}]*\})$`)
	reRAA    = regexp.MustCompile(`^raa h=(\d+)$`)
	reReest  = regexp.MustCompile(`^reest nc=(\d+) nr=(\d+) unf=([01])$`)
	reCmdID  = regexp.MustCompile(`^(fulfill|fail) id=(\d+)$`)
	reCmdAdd = regexp.MustCompile(`^add lock=(hash|point)$`)

	reCommit = `h=\d+ \{[^{}]*\}`
	reDigest = `owner=(?:first|second) ` + reCommit
	reUpd    = `(?:add|fulfill|fail) id=\d+(?: lock=(?:hash|point))?`
	reUpds   = `\[(?:` + reUpd + `(?:,` + reUpd + `)*)?\]`
	reRecord = regexp.MustCompile(`^(?:AtRest|HolderSigned|HolderRevoked|` +
		`ResponderAnswered) local=\(` + reCommit + `\) remote=\(` +
		reCommit + `\)(?: upd=` + reUpds + `)?(?: pending=\(` +
		reDigest + `\))?$`)
	reFail = regexp.MustCompile(`^(Err[A-Za-z]+)(?:: .+)?$`)
)

var (
	// reModelLock matches the lock kind that ends an entry of a digest as
	// the model prints it.
	reModelLock = regexp.MustCompile(`:(hash|point)\b`)

	// reLedgerAmount matches the lock kind and the amount that end an
	// entry of a ledger digest.
	reLedgerAmount = regexp.MustCompile(`:(hash|point):\d+\b`)
)

// ledgerDigest returns the ledger's digest for a digest the model printed:
// each entry with the amount every add of the bridge carries.
func ledgerDigest(d string) ledger.Digest {
	return ledger.Digest(reModelLock.ReplaceAllString(d,
		fmt.Sprintf(":$1:%d", testAmount)))
}

// modelDigest returns a ledger digest as the model prints it, with no
// amounts.
func modelDigest(d ledger.Digest) string {
	return reLedgerAmount.ReplaceAllString(string(d), ":$1")
}

// atoi parses a decimal field the patterns already matched.
func atoi(s string) uint64 {
	n, err := strconv.ParseUint(s, 10, 64)
	if err != nil {
		panic(err)
	}

	return n
}

// parseMsg parses a message as the model prints it, with its ok bit, which
// is true for every message but a commitment_signed with a bad half.
func parseMsg(s string) (ledger.Message, bool, error) {
	if m := reUpdate.FindStringSubmatch(s); m != nil {
		kind := map[string]ledger.UpdateKind{
			"add": ledger.Add, "fulfill": ledger.Fulfill,
			"fail": ledger.Fail,
		}[m[1]]

		u := ledger.Update{Kind: kind, ID: atoi(m[2]),
			Lock: locks[m[3]]}
		if kind == ledger.Add {
			u.Amount = testAmount
		}

		return ledger.UpdateMsg{Update: u}, true, nil
	}
	if m := reCS.FindStringSubmatch(s); m != nil {
		return ledger.CommitmentSigned{
			Height: atoi(m[1]), Digest: ledgerDigest(m[3]),
		}, m[2] == "1", nil
	}
	if m := reRAA.FindStringSubmatch(s); m != nil {
		return ledger.RevokeAndAck{Height: atoi(m[1])}, true, nil
	}
	if m := reReest.FindStringSubmatch(s); m != nil {
		return ledger.ChannelReestablish{
			NextCommitmentNumber: atoi(m[1]),
			NextRevocationNumber: atoi(m[2]),
			TurnUnfinished:       m[3] == "1",
		}, true, nil
	}
	switch s {
	case "noop":
		return ledger.UpdateNoop{}, true, nil
	case "yield":
		return ledger.Yield{}, true, nil
	}

	return nil, false, fmt.Errorf("unknown message %q", s)
}

// locks maps the model's name of a lock kind to the ledger's. A removal
// prints none, and the empty name maps to the zero value, HashLock, which
// is what a removal carries.
var locks = map[string]ledger.LockKind{
	"hash": ledger.HashLock, "point": ledger.PointLock,
}

// b01 prints a boolean as the model does.
func b01(b bool) int {
	if b {
		return 1
	}

	return 0
}

// fmtUpdate prints an update as the model does: an add with its lock kind.
func fmtUpdate(u ledger.Update) string {
	if u.Kind == ledger.Add {
		return fmt.Sprintf("%v id=%d lock=%v", u.Kind, u.ID, u.Lock)
	}

	return fmt.Sprintf("%v id=%d", u.Kind, u.ID)
}

// fmtMsg prints a message as the model does, with the given ok bit.
func fmtMsg(msg ledger.Message, ok bool) string {
	switch m := msg.(type) {
	case ledger.UpdateMsg:
		return fmtUpdate(m.Update)
	case ledger.CommitmentSigned:
		return fmt.Sprintf("cs h=%d ok=%d d=%s", m.Height, b01(ok),
			modelDigest(m.Digest))
	case ledger.RevokeAndAck:
		return fmt.Sprintf("raa h=%d", m.Height)
	case ledger.UpdateNoop:
		return "noop"
	case ledger.Yield:
		return "yield"
	case ledger.ChannelReestablish:
		return fmt.Sprintf("reest nc=%d nr=%d unf=%d",
			m.NextCommitmentNumber, m.NextRevocationNumber,
			b01(m.TurnUnfinished))
	default:
		return fmt.Sprintf("<unknown message %T>", msg)
	}
}

// fmtCommit prints a commitment as the model does, with the parties named
// in node id order: the ledger's canonical form, which the digest uses.
func fmtCommit(c ledger.Commitment, lesser bool) string {
	type entry struct {
		word string
		id   uint64
		s    ledger.Status
		lock ledger.LockKind
	}
	var entries []entry
	for _, k := range c.Table.Keys() {
		word := "second"
		if (k.Offerer == ledger.Local) == lesser {
			word = "first"
		}
		entries = append(entries, entry{word, k.ID, c.Table.Status(k),
			c.Table.Lock(k)})
	}
	sort.Slice(entries, func(i, j int) bool {
		if entries[i].word != entries[j].word {
			return entries[i].word < entries[j].word
		}

		return entries[i].id < entries[j].id
	})

	parts := make([]string, 0, len(entries))
	for _, e := range entries {
		parts = append(parts, fmt.Sprintf("%s/%d=%v:%v", e.word, e.id,
			e.s, e.lock))
	}

	return fmt.Sprintf("h=%d {%s}", c.Height, strings.Join(parts, " "))
}

// fmtUpdates prints a turn's updates as the model does.
func fmtUpdates(us []ledger.Update) string {
	parts := make([]string, 0, len(us))
	for _, u := range us {
		parts = append(parts, fmtUpdate(u))
	}

	return "[" + strings.Join(parts, ",") + "]"
}

// fmtRestored prints a persisted state as the model prints its record.
func fmtRestored(r ledger.Restored, lesser bool) string {
	head := fmt.Sprintf("local=(%s) remote=(%s)",
		fmtCommit(r.Local(), lesser), fmtCommit(r.Remote(), lesser))

	switch p := r.Turn().(type) {
	case ledger.HolderSigned:
		return fmt.Sprintf("HolderSigned %s upd=%s pending=(%s)", head,
			fmtUpdates(p.Updates), modelDigest(p.Pending.Digest))
	case ledger.HolderRevoked:
		return fmt.Sprintf("HolderRevoked %s upd=%s", head,
			fmtUpdates(p.Updates))
	case ledger.ResponderAnswered:
		return fmt.Sprintf("ResponderAnswered %s pending=(%s)", head,
			modelDigest(p.Pending.Digest))
	default:
		return "AtRest " + head
	}
}

// parseIn parses the text of an "in" line.
func parseIn(line int, text string) (traceIn, error) {
	in := traceIn{line: line, text: text}

	switch {
	case text == "cut" || text == "crash":
		in.reconnect = text

	case strings.HasPrefix(text, "cmd "):
		cmd := strings.TrimPrefix(text, "cmd ")
		if m := reCmdAdd.FindStringSubmatch(cmd); m != nil {
			in.cmd = AddHTLC{Lock: locks[m[1]], Amount: testAmount}
			break
		}
		switch cmd {
		case "sign":
			in.cmd = SignCommitment{}
		case "request":
			in.cmd = RequestTurn{}
		default:
			m := reCmdID.FindStringSubmatch(cmd)
			if m == nil {
				return in, fmt.Errorf("unknown command %q", cmd)
			}
			if m[1] == "fulfill" {
				in.cmd = FulfillHTLC{ID: atoi(m[2])}
			} else {
				in.cmd = FailHTLC{ID: atoi(m[2])}
			}
		}

	case strings.HasPrefix(text, "msg "):
		s := strings.TrimPrefix(text, "msg ")
		msg, ok, err := parseMsg(s)
		if err != nil {
			return in, err
		}
		if got := fmtMsg(msg, ok); got != s {
			return in, fmt.Errorf("message %q prints back as %q",
				s, got)
		}
		in.msg, in.ok = msg, ok

	default:
		return in, fmt.Errorf("unknown input %q", text)
	}

	return in, nil
}

// parseOut parses the text of an "out" line, checks it against the format,
// and returns it in the form the bridge compares.
func parseOut(line int, raw string) (traceOut, error) {
	out := traceOut{line: line, text: raw, raw: raw}
	kind, rest, _ := strings.Cut(raw, " ")

	switch kind {
	case "refuse":
		if mapped, ok := modelOnlyErrs[raw]; ok {
			out.text = "refuse " + mapped
		} else if !knownErr(rest) {
			return out, fmt.Errorf("unknown refusal %q", rest)
		}

	case "fail":
		m := reFail.FindStringSubmatch(rest)
		if m == nil {
			return out, fmt.Errorf("unknown failure %q", rest)
		}
		out.text = "fail " + m[1]
		if mapped, ok := modelOnlyErrs[out.text]; ok {
			out.text = "fail " + mapped
		} else if !knownErr(m[1]) {
			return out, fmt.Errorf("unknown failure %q", m[1])
		}

	case "send":
		msg, ok, err := parseMsg(rest)
		if err != nil {
			return out, err
		}
		if got := fmtMsg(msg, ok); got != rest {
			return out, fmt.Errorf("message %q prints back as %q",
				rest, got)
		}

	case "persist":
		if !reRecord.MatchString(rest) {
			return out, fmt.Errorf("unknown record %q", rest)
		}

	case "plan":
		if !slices.Contains(planNames, rest) {
			return out, fmt.Errorf("unknown plan %q", rest)
		}

	default:
		return out, fmt.Errorf("unknown output %q", raw)
	}

	return out, nil
}

// parseTraceFile reads the runs of a trace file. A run starts at the begin
// lines of its two nodes; a begin line after any other line starts the next
// run. Every line must parse: an unknown line is an error, so a change to
// the model's trace format fails the bridge instead of being skipped.
func parseTraceFile(path string) ([]*traceRun, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()

	var (
		runs []*traceRun
		cur  *traceRun
		n    int
	)
	sc := bufio.NewScanner(f)
	sc.Buffer(nil, 1<<20)
	for sc.Scan() {
		n++
		line := sc.Text()
		bad := func(err error) error {
			return fmt.Errorf("%s:%d: %q: %w", path, n, line, err)
		}

		name, rest, _ := strings.Cut(line, " ")
		if name != "A" && name != "B" {
			return nil, bad(errors.New("not a node line"))
		}
		word, body, _ := strings.Cut(rest, " ")

		if word == "begin" {
			if body != "lesser=1" && body != "lesser=0" {
				return nil, bad(errors.New("bad begin line"))
			}
			if cur == nil || cur.lines > len(cur.nodes) {
				cur = &traceRun{
					start: n,
					nodes: map[string]*traceNode{},
				}
				runs = append(runs, cur)
			}
			if cur.nodes[name] != nil {
				return nil, bad(errors.New("second begin " +
					"line for the node"))
			}
			cur.nodes[name] = &traceNode{
				name: name, lesser: body == "lesser=1",
				begin: n,
			}
			cur.lines++

			continue
		}

		if cur == nil || cur.nodes[name] == nil {
			return nil, bad(errors.New("line before the node's " +
				"begin line"))
		}
		node := cur.nodes[name]
		cur.lines++

		switch word {
		case "in":
			in, err := parseIn(n, body)
			if err != nil {
				return nil, bad(err)
			}
			node.steps = append(node.steps, traceStep{in: in})

		case "out":
			if len(node.steps) == 0 {
				return nil, bad(errors.New("output before " +
					"the node's first input"))
			}
			out, err := parseOut(n, body)
			if err != nil {
				return nil, bad(err)
			}
			s := &node.steps[len(node.steps)-1]
			s.out = append(s.out, out)

		default:
			return nil, bad(errors.New("unknown line kind"))
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}

	for _, r := range runs {
		if len(r.nodes) != 2 {
			return nil, fmt.Errorf("%s:%d: run without both nodes",
				path, r.start)
		}
		if r.nodes["A"].lesser == r.nodes["B"].lesser {
			return nil, fmt.Errorf("%s:%d: both nodes have the "+
				"same lesser bit", path, r.start)
		}
	}

	return runs, nil
}

// bridgeStats counts what a replay covered.
type bridgeStats struct {
	lines, steps, turns, crashBetween int
	plans                             map[string]int
	mapped                            map[string]int
}

// turnEnd is the transition that completes a turn: the revoke_and_ack that
// hands the responder the turn. Each completed turn takes it exactly once.
var turnEnd = typeKey(&Answered{}, PeerRevokeAndAck{}, &HoldIdle{},
	[]Outbox{Persist{}})

// fmtWire prints a message the named node sent as the model prints it. A
// commitment_signed prints ok=1 only if its sealed signature verifies as the
// node's.
func fmtWire(name string, w Wire) string {
	ok := true
	if cs, isCS := w.Msg.(ledger.CommitmentSigned); isCS {
		ok = fakeVerifier(name).VerifyCommitment(cs.Height, cs.Digest,
			w.Sig)
	}

	return fmtMsg(w.Msg, ok)
}

// replayStep applies one model input to the node's machine and returns what
// the machine emitted, printed as the model prints its out lines.
func replayStep(n *node, lesser bool, in traceIn,
	st *bridgeStats) []string {

	n.t.Helper()

	var (
		effects []Outbox
		plan    string
	)
	n.sent = nil
	switch {
	// A cut and a crash are replayed alike: the node continues from Restart
	// with its disk and then connects, as a driver does after either.
	case in.reconnect != "":
		n.restart()
		effects = n.apply(Connect{})

	case in.cmd != nil:
		effects = n.apply(in.cmd)

	default:
		var sig []byte
		if cs, ok := in.msg.(ledger.CommitmentSigned); ok {
			key := string(n.peer)
			if !in.ok {
				key = "corrupt"
			}
			sig = fakeSig(key, cs.Height, cs.Digest)
		}

		// The plan is not an effect of the machine: it is computed
		// from the same Restored with the same message, which is a
		// pure function, so that its variant can be compared too.
		if r, ok := n.state.(*Reestablishing); ok {
			reest, isReest := in.msg.(ledger.ChannelReestablish)
			if isReest {
				_, p, err := r.Restored().Reestablish(reest)
				if err == nil {
					plan = reflect.TypeOf(p).Name()
				}
			}
		}

		effects = n.apply(Open(n.peer, Wire{Msg: in.msg, Sig: sig}))
	}

	var (
		lines []string
		wires = n.sent
	)
	if plan != "" {
		lines = append(lines, "plan "+plan)
		st.plans[plan]++
	}
	for _, e := range effects {
		switch e := e.(type) {
		case Refused:
			lines = append(lines, "refuse "+errName(e.Err))

		case FailChannel:
			lines = append(lines, "fail "+errName(e.Err))

		case Persist:
			lines = append(lines, "persist "+fmtRestored(e.State,
				lesser))

		case Send:
			for range e.Msgs {
				lines = append(lines, "send "+fmtWire(n.name,
					wires[0]))
				wires = wires[1:]
			}
		}
	}

	return lines
}

// replayNode replays one node of a run and fails the test at the first input
// whose outputs differ from the model's.
func replayNode(t *testing.T, path string, tn *traceNode, st *bridgeStats) {
	t.Helper()

	cov := coverage{}
	n := newNode(t, tn.lesser, cov)
	require.Equal(t, tn.name, n.name, "%s:%d: node %s has the wrong "+
		"lesser bit", path, tn.begin, tn.name)

	// A failure inside the node driver names the event and state but not
	// the trace line; this names it too.
	cur := ""
	defer func() {
		if t.Failed() && cur != "" {
			t.Logf("while replaying %s", cur)
		}
	}()

	for i, s := range tn.steps {
		cur = fmt.Sprintf("%s:%d (%s in %s)", path, s.in.line, tn.name,
			s.in.text)
		got := replayStep(n, tn.lesser, s.in, st)

		want := make([]string, 0, len(s.out))
		for _, o := range s.out {
			want = append(want, o.text)
			if o.text != o.raw {
				st.mapped[strings.SplitN(o.raw, ":", 2)[0]]++
			}
		}

		// The third design difference: the model crashed the node
		// between the write and the send.
		if !slices.Equal(got, want) && crashedBetween(tn.steps, i,
			got, want) {

			got = got[:len(want)]
			st.crashBetween++
		}

		if !slices.Equal(got, want) {
			at := cur
			cur = ""
			t.Fatalf("divergence at %s\nmodel:\n  %s\ngo:\n  %s",
				at, joinOuts(s.out), strings.Join(got, "\n  "))
		}

		st.steps++
		st.lines += 1 + len(s.out)
	}
	st.lines++
	st.turns += cov[turnEnd]
}

// crashedBetween reports whether step i is a write the model's node made
// and then crashed or was cut before sending: the model printed exactly the
// machine's lines up to and including its persist line and no send, and the
// node's next input is a crash or a cut.
func crashedBetween(steps []traceStep, i int, got, want []string) bool {
	if i+1 >= len(steps) || steps[i+1].in.reconnect == "" {
		return false
	}
	if len(want) == 0 || !strings.HasPrefix(want[len(want)-1],
		"persist ") {

		return false
	}
	if len(got) <= len(want) || !slices.Equal(got[:len(want)], want) {
		return false
	}
	for _, g := range got[len(want):] {
		if !strings.HasPrefix(g, "send ") {
			return false
		}
	}

	return true
}

// joinOuts prints the model's lines for an input with their line numbers.
func joinOuts(outs []traceOut) string {
	parts := make([]string, 0, len(outs))
	for _, o := range outs {
		parts = append(parts, fmt.Sprintf("%d: %s", o.line, o.raw))
	}

	return strings.Join(parts, "\n  ")
}

// TestPModelBridge replays every committed P trace into the Go machine and
// requires the two to agree at every input. It also requires that there is
// something to replay, and that every reconnection plan appears.
func TestPModelBridge(t *testing.T) {
	t.Parallel()

	dir := pmodelTraceDir
	if d := os.Getenv(pmodelTraceEnv); d != "" {
		dir = d
	}
	files, err := filepath.Glob(filepath.Join(dir, "*.trace"))
	require.NoError(t, err)
	require.NotEmpty(t, files, "no traces in %s", dir)

	st := &bridgeStats{plans: map[string]int{}, mapped: map[string]int{}}
	for _, path := range files {
		runs, err := parseTraceFile(path)
		require.NoError(t, err)
		require.NotEmpty(t, runs, "%s has no node lines", path)

		before := st.lines
		for _, r := range runs {
			replayNode(t, path, r.nodes["A"], st)
			replayNode(t, path, r.nodes["B"], st)
		}
		t.Logf("%s: %d runs, %d lines", filepath.Base(path), len(runs),
			st.lines-before)
	}

	t.Logf("replayed %d lines, %d inputs, %d completed turns",
		st.lines, st.steps, st.turns)
	t.Logf("plans: %v", st.plans)
	t.Logf("mapped: %v; crash between persist and send: %d",
		st.mapped, st.crashBetween)

	for _, p := range planNames {
		require.Positive(t, st.plans[p], "no replayed trace reaches "+
			"plan %s", p)
	}
}

// TestPModelBridgeParser checks that the parser rejects what it does not
// know, so that a change to the model's trace format cannot pass unnoticed.
func TestPModelBridgeParser(t *testing.T) {
	t.Parallel()

	good := "B begin lesser=0\nA begin lesser=1\n" +
		"A in cmd add lock=point\nA out send add id=0 lock=point\n"

	for _, bad := range []string{
		"A in cmd teleport\n",
		"A in cmd add\n",
		"A in cmd add lock=ecdsa\n",
		"A in msg add id=0\n",
		"A in msg fulfill id=0 lock=point\n",
		"A in msg add id=x\n",
		"A out send cs h=1 ok=1 d=nonsense\n",
		"A out refuse ErrMadeUp\n",
		"A out fail ErrMadeUp: why\n",
		"A out plan Abandon\n",
		"A out persist Elsewhere local=(h=0 {}) remote=(h=0 {})\n",
		"A out sing add id=0\n",
		"C in cmd add\n",
		"A begin lesser=1\n",
		"\n",
	} {
		path := filepath.Join(t.TempDir(), "x.trace")
		require.NoError(t, os.WriteFile(path, []byte(good+bad), 0o600))
		_, err := parseTraceFile(path)
		require.Error(t, err, "%q", bad)
	}

	path := filepath.Join(t.TempDir(), "x.trace")
	require.NoError(t, os.WriteFile(path, []byte(good), 0o600))
	runs, err := parseTraceFile(path)
	require.NoError(t, err)
	require.Len(t, runs, 1)
}
