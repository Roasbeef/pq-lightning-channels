package chanfsm

import (
	"context"
	"errors"
	"fmt"

	"github.com/lightningnetwork/lnd/fn/v2"
	"github.com/lightningnetwork/lnd/protofsm"
	"github.com/roasbeef/pq-lightning-channels/ledger"
)

var (
	// ErrNotReestablished is the reason a local command is refused while
	// the channel is disconnected or reestablishing: there is no ledger to
	// apply it to until the peer's channel_reestablish is answered.
	ErrNotReestablished = errors.New("channel not reestablished")

	// ErrChannelFailed is the reason a local command is refused after the
	// channel failed.
	ErrChannelFailed = errors.New("channel failed")

	// ErrReestablishFirst is the reason the channel fails when the peer
	// sends a message other than channel_reestablish before it. BOLT 2
	// requires channel_reestablish first, and a Restored ledger has no
	// way to take any other message.
	ErrReestablishFirst = errors.New("peer message before " +
		"channel_reestablish")

	// ErrUnexpectedEvent is returned, with no transition, for an event a
	// correct driver never delivers: a peer message while disconnected, or
	// a Connect to a machine that is not disconnected.
	ErrUnexpectedEvent = errors.New("event the driver must not deliver " +
		"in this state")
)

// Env is the environment of the state machine. The machine needs nothing
// from it: everything a transition reads is in the state and the event.
type Env struct{}

// Name returns the environment's name, for logging.
//
// NOTE: This implements the protofsm.Environment interface.
func (*Env) Name() string {
	return "chanfsm"
}

// ChanState is a state of the machine.
type ChanState = protofsm.State[Event, Outbox, *Env]

// chanTransition is the transition type of the machine.
type chanTransition = protofsm.StateTransition[Event, Outbox, *Env]

// chanEmitted is the emitted event type of the machine.
type chanEmitted = protofsm.EmittedEvent[Event, Outbox]

// open is the part every connected, working state shares: the node's ledger.
// Seven state types embed it, one per ledger phase, so that the transition
// table can list each phase's transitions separately. Only stateOf builds
// them, so a state's type always matches its ledger's phase.
type open struct {
	l ledger.Ledger
}

// Ledger returns the node's ledger.
func (o open) Ledger() ledger.Ledger {
	return o.l
}

// String returns the ledger's phase.
func (o open) String() string {
	return o.l.Phase().String()
}

// IsTerminal returns false: a working channel lives on.
func (open) IsTerminal() bool {
	return false
}

// HoldIdle is ledger.PhaseHoldIdle: the node holds the turn and has sent
// nothing in it.
type HoldIdle struct{ open }

// Building is ledger.PhaseBuilding: the node holds the turn and has sent
// updates but not commitment_signed.
type Building struct{ open }

// Signed is ledger.PhaseSigned: the node has signed for its turn and awaits
// the peer's revoke_and_ack.
type Signed struct{ open }

// Revoked is ledger.PhaseRevoked: the peer revoked for the node's turn and
// the node awaits its commitment_signed.
type Revoked struct{ open }

// WaitIdle is ledger.PhaseWaitIdle: the node does not hold the turn and has
// received no update of the peer's.
type WaitIdle struct{ open }

// Following is ledger.PhaseFollowing: the node has received updates of the
// peer's turn but not its commitment_signed.
type Following struct{ open }

// Answered is ledger.PhaseAnswered: the node answered the peer's
// commitment_signed and awaits the revoke_and_ack that hands it the turn.
type Answered struct{ open }

// offline is the part the two states without a connection share: the
// node's persisted state, which only ledger.Restored.Reestablish turns back
// into a ledger.
type offline struct {
	r ledger.Restored
}

// Restored returns the node's persisted state.
func (o offline) Restored() ledger.Restored {
	return o.r
}

// IsTerminal returns false: the channel lives on.
func (offline) IsTerminal() bool {
	return false
}

// Disconnected is the state of a node with no connection to the peer. Only
// Restart builds it, from the disk, after a crash, a disconnection or a
// failed write alike.
type Disconnected struct{ offline }

// Reestablishing is the state of a node that has sent its
// channel_reestablish and awaits the peer's. If the connection is lost here,
// the driver goes back to Disconnected through Restart with what is on disk,
// which is the persisted state this state holds.
type Reestablishing struct{ offline }

// Failed is the terminal state of a channel that saw a protocol violation.
// It has no way back to Disconnected: the driver stops the channel on
// FailChannel and does not restart it. Failed is not persisted, so a restart
// from disk after a crash does not know the channel failed.
type Failed struct {
	// Err is the reason the channel failed.
	Err error
}

// String returns the state's name.
func (*Disconnected) String() string { return "Disconnected" }

// String returns the state's name.
func (*Reestablishing) String() string { return "Reestablishing" }

// String returns the state's name.
func (*Failed) String() string { return "Failed" }

// IsTerminal returns true: a failed channel stays failed.
func (*Failed) IsTerminal() bool { return true }

// New returns the first state of a freshly opened channel (rule G1): the
// lesser node id holds the turn. The funding and the limits are the
// channel's from this node's point of view (ledger.New).
func New(lesser bool, funding ledger.Funding,
	limits ledger.Limits) ChanState {

	return stateOf(ledger.New(lesser, funding, limits))
}

// Restart returns the state of a node restarted from what it has on disk.
// It is the only way into Disconnected: a driver calls it after a crash, a
// lost connection or a failed write, always with the state on its disk.
// Reestablish is the only way out of Disconnected to a working state.
func Restart(r ledger.Restored) ChanState {
	return &Disconnected{offline{r: r}}
}

// stateOf returns the state that wraps a ledger: the one for its phase.
func stateOf(l ledger.Ledger) ChanState {
	o := open{l: l}
	switch l.Phase() {
	case ledger.PhaseHoldIdle:
		return &HoldIdle{o}
	case ledger.PhaseBuilding:
		return &Building{o}
	case ledger.PhaseSigned:
		return &Signed{o}
	case ledger.PhaseRevoked:
		return &Revoked{o}
	case ledger.PhaseWaitIdle:
		return &WaitIdle{o}
	case ledger.PhaseFollowing:
		return &Following{o}
	default:
		return &Answered{o}
	}
}

// emit returns a transition to next that emits the given effects.
func emit(next ChanState, out ...Outbox) (*chanTransition, error) {
	t := &chanTransition{NextState: next}
	if len(out) > 0 {
		t.NewEvents = fn.Some(chanEmitted{Outbox: out})
	}

	return t, nil
}

// fail returns the transition to Failed.
func fail(err error) (*chanTransition, error) {
	return emit(&Failed{Err: err}, FailChannel{Err: err})
}

// transition turns what a ledger method returned into a transition from s. A
// refusal leaves s as it is; a violation fails the channel; a step moves to
// the state of the new ledger and emits Persist strictly before Send.
func transition(s ChanState, l ledger.Ledger, step ledger.Step,
	err error) (*chanTransition, error) {

	var (
		refusal   *ledger.Refusal
		violation *ledger.Violation
	)
	switch {
	case errors.As(err, &refusal):
		return emit(s, Refused{Err: err})

	case errors.As(err, &violation):
		return fail(err)

	case err != nil:
		return nil, err
	}

	var out []Outbox
	if step.Persist != nil {
		out = append(out, Persist{State: *step.Persist})
	}
	if len(step.Send) > 0 {
		out = append(out, Send{Msgs: step.Send})
	}

	return emit(stateOf(l), out...)
}

// ProcessEvent hands the event to the ledger. Every state with a ledger
// handles events this way: the ledger, not the state type, decides what an
// event does, and the type only names the phase for the transition table.
//
// NOTE: This implements the protofsm.State interface.
func (o open) ProcessEvent(_ context.Context, event Event,
	_ *Env) (*chanTransition, error) {

	s := stateOf(o.l)

	var (
		l    ledger.Ledger
		step ledger.Step
		err  error
	)
	switch e := event.(type) {
	case AddHTLC:
		l, step, err = o.l.Add(e.Lock, e.Amount)
	case FulfillHTLC:
		l, step, err = o.l.Fulfill(e.ID)
	case FailHTLC:
		l, step, err = o.l.Fail(e.ID)
	case SignCommitment:
		l, step, err = o.l.Sign()
	case RequestTurn:
		l, step, err = o.l.RequestTurn()

	case PeerUpdate:
		l, step, err = o.l.Receive(e.Msg)
	case PeerCommitSig:
		l, step, err = o.l.Receive(e.Msg)
	case PeerRevokeAndAck:
		l, step, err = o.l.Receive(e.Msg)
	case PeerNoop:
		l, step, err = o.l.Receive(ledger.UpdateNoop{})
	case PeerYield:
		l, step, err = o.l.Receive(ledger.Yield{})
	case PeerReestablish:
		l, step, err = o.l.Receive(e.Msg)

	default:
		return nil, fmt.Errorf("%v: %w: %T", s, ErrUnexpectedEvent,
			event)
	}

	return transition(s, l, step, err)
}

// isCommand reports whether an event is a local command.
func isCommand(e Event) bool {
	switch e.(type) {
	case AddHTLC, FulfillHTLC, FailHTLC, SignCommitment, RequestTurn:
		return true
	default:
		return false
	}
}

// ProcessEvent handles an event while there is no connection: Connect sends
// channel_reestablish, and a command is refused.
//
// NOTE: This implements the protofsm.State interface.
func (s *Disconnected) ProcessEvent(_ context.Context, event Event,
	_ *Env) (*chanTransition, error) {

	if isCommand(event) {
		return emit(s, Refused{Err: ErrNotReestablished})
	}

	if _, ok := event.(Connect); !ok {
		return nil, fmt.Errorf("%v: %w: %T", s, ErrUnexpectedEvent,
			event)
	}

	return emit(&Reestablishing{s.offline}, Send{
		Msgs: []ledger.Message{s.r.ChannelReestablish()},
	})
}

// ProcessEvent handles an event after our channel_reestablish was sent:
// the peer's channel_reestablish goes to ledger.Restored.Reestablish, whose
// SyncPlan's messages are sent.
//
// NOTE: This implements the protofsm.State interface.
func (s *Reestablishing) ProcessEvent(_ context.Context, event Event,
	_ *Env) (*chanTransition, error) {

	switch e := event.(type) {
	case PeerReestablish:
		l, plan, err := s.r.Reestablish(e.Msg)
		if err != nil {
			return transition(s, l, ledger.Step{}, err)
		}

		return transition(s, l, ledger.Step{Send: plan.Messages()}, nil)

	case Connect:
		return nil, fmt.Errorf("%v: %w: %T", s, ErrUnexpectedEvent,
			event)
	}

	if isCommand(event) {
		return emit(s, Refused{Err: ErrNotReestablished})
	}

	return fail(ErrReestablishFirst)
}

// ProcessEvent handles an event in the Failed state: a command is refused,
// and everything else is dropped.
//
// NOTE: This implements the protofsm.State interface.
func (s *Failed) ProcessEvent(_ context.Context, event Event,
	_ *Env) (*chanTransition, error) {

	if isCommand(event) {
		return emit(s, Refused{Err: fmt.Errorf("%w: %w",
			ErrChannelFailed, s.Err)})
	}

	return emit(s)
}
