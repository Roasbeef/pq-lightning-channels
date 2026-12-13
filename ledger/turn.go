package ledger

import (
	"fmt"
	"slices"
)

// Phase names where a node is in the turn protocol. Section 4 of
// docs/spec/01-turn-protocol.md draws the phases as a state diagram. Four
// belong to the turn holder and three to the other node; HoldIdle and WaitIdle
// are the resting phases.
type Phase uint8

const (
	// PhaseHoldIdle: the node holds the turn and has sent nothing in it.
	PhaseHoldIdle Phase = iota + 1

	// PhaseBuilding: the node holds the turn and has sent at least one
	// update, but not commitment_signed.
	PhaseBuilding

	// PhaseSigned: the node holds the turn and has sent commitment_signed
	// for the peer's next commitment. It awaits revoke_and_ack.
	PhaseSigned

	// PhaseRevoked: the node holds the turn and has received the peer's
	// revoke_and_ack. It awaits the peer's commitment_signed.
	PhaseRevoked

	// PhaseWaitIdle: the node does not hold the turn and has received no
	// update of the peer's turn.
	PhaseWaitIdle

	// PhaseFollowing: the node does not hold the turn and has received at
	// least one update of the peer's turn, but not its commitment_signed.
	PhaseFollowing

	// PhaseAnswered: the node has accepted the peer's commitment_signed
	// and sent revoke_and_ack and its own commitment_signed. It awaits the
	// peer's revoke_and_ack, which hands it the turn.
	PhaseAnswered
)

// String returns the phase's name.
func (p Phase) String() string {
	switch p {
	case PhaseHoldIdle:
		return "HoldIdle"
	case PhaseBuilding:
		return "Building"
	case PhaseSigned:
		return "Signed"
	case PhaseRevoked:
		return "Revoked"
	case PhaseWaitIdle:
		return "WaitIdle"
	case PhaseFollowing:
		return "Following"
	case PhaseAnswered:
		return "Answered"
	default:
		return fmt.Sprintf("Phase(%d)", uint8(p))
	}
}

// Holder reports whether a node in this phase holds the turn.
func (p Phase) Holder() bool {
	return p >= PhaseHoldIdle && p <= PhaseRevoked
}

// Turn is a node's phase together with exactly the data that phase needs.
// It is a sealed sum: the only implementations are the types below, so a
// state such as "signed, with no in-flight commitment" cannot be written.
type Turn interface {
	// Phase returns the phase.
	Phase() Phase

	turn()
}

// HoldIdle is PhaseHoldIdle.
type HoldIdle struct{}

// Building is PhaseBuilding.
type Building struct {
	// Updates are the updates sent so far in this turn, in order.
	Updates []Update
}

// Signed is PhaseSigned.
type Signed struct {
	// Updates are the updates of this turn, in order.
	Updates []Update

	// Pending is the peer's commitment this node signed.
	Pending InFlight
}

// Revoked is PhaseRevoked.
type Revoked struct {
	// Updates are the updates of this turn, in order. They are needed to
	// check the peer's commitment_signed.
	Updates []Update
}

// WaitIdle is PhaseWaitIdle.
type WaitIdle struct {
	// Requested is set if the node has sent update_noop and has had no
	// answer.
	Requested bool
}

// Following is PhaseFollowing.
type Following struct {
	// Updates are the peer's updates received so far in its turn.
	Updates []Update
}

// Answered is PhaseAnswered.
type Answered struct {
	// Pending is the peer's commitment this node signed in answer.
	Pending InFlight
}

func (HoldIdle) turn()  {}
func (Building) turn()  {}
func (Signed) turn()    {}
func (Revoked) turn()   {}
func (WaitIdle) turn()  {}
func (Following) turn() {}
func (Answered) turn()  {}

// Phase returns PhaseHoldIdle.
func (HoldIdle) Phase() Phase { return PhaseHoldIdle }

// Phase returns PhaseBuilding.
func (Building) Phase() Phase { return PhaseBuilding }

// Phase returns PhaseSigned.
func (Signed) Phase() Phase { return PhaseSigned }

// Phase returns PhaseRevoked.
func (Revoked) Phase() Phase { return PhaseRevoked }

// Phase returns PhaseWaitIdle.
func (WaitIdle) Phase() Phase { return PhaseWaitIdle }

// Phase returns PhaseFollowing.
func (Following) Phase() Phase { return PhaseFollowing }

// Phase returns PhaseAnswered.
func (Answered) Phase() Phase { return PhaseAnswered }

// turnUpdates returns the updates of the turn in progress, as the turn
// records them.
func turnUpdates(t Turn) []Update {
	switch t := t.(type) {
	case Building:
		return t.Updates
	case Signed:
		return t.Updates
	case Revoked:
		return t.Updates
	case Following:
		return t.Updates
	default:
		return nil
	}
}

// cloneTurn returns a copy of the turn that shares no slice with it.
func cloneTurn(t Turn) Turn {
	switch t := t.(type) {
	case Building:
		return Building{Updates: slices.Clone(t.Updates)}
	case Signed:
		return Signed{Updates: slices.Clone(t.Updates),
			Pending: t.Pending}
	case Revoked:
		return Revoked{Updates: slices.Clone(t.Updates)}
	case Following:
		return Following{Updates: slices.Clone(t.Updates)}
	default:
		return t
	}
}

// appendUpdate returns a new slice with u after the updates.
func appendUpdate(updates []Update, u Update) []Update {
	return append(slices.Clone(updates), u)
}
