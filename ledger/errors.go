package ledger

import (
	"errors"
	"fmt"
)

// Reasons a local command is refused. Each is wrapped in a *Refusal.
var (
	// ErrNotHolder is returned for an update or a signature while the node
	// does not hold the turn.
	ErrNotHolder = errors.New("the node does not hold the turn")

	// ErrAlreadySigned is returned for an update or a signature after the
	// node has signed for its turn.
	ErrAlreadySigned = errors.New("the node has already signed for " +
		"this turn")

	// ErrNothingToSign is returned for a signature in a turn with no
	// updates. Empty turns are not allowed.
	ErrNothingToSign = errors.New("the turn has no updates to sign")

	// ErrHolder is returned for a turn request while the node holds the
	// turn.
	ErrHolder = errors.New("the node already holds the turn")

	// ErrTurnInProgress is returned for a turn request while the peer's
	// turn is under way.
	ErrTurnInProgress = errors.New("the peer's turn is under way")

	// ErrRequestOutstanding is returned for a turn request while an
	// earlier one is unanswered.
	ErrRequestOutstanding = errors.New("a turn request is outstanding")
)

// Reasons a peer message is a protocol violation. Each is wrapped in a
// *Violation. ErrNotRemovable and ErrAlreadyRemoved are also refusal reasons
// for local removals.
var (
	// ErrOutOfTurn is returned for an update or commitment_signed that
	// arrives when the protocol does not allow the peer to send one.
	ErrOutOfTurn = errors.New("message out of turn")

	// ErrEmptyTurn is returned for a commitment_signed that opens a turn
	// with no updates.
	ErrEmptyTurn = errors.New("commitment_signed with no updates")

	// ErrBadHtlcID is returned for an update_add_htlc whose id is not the
	// sender's next id.
	ErrBadHtlcID = errors.New("update_add_htlc with the wrong id")

	// ErrNotRemovable is returned for a removal of an HTLC that the
	// remover did not receive or that is not live in both current
	// commitments.
	ErrNotRemovable = errors.New("HTLC is not irrevocably committed")

	// ErrAlreadyRemoved is returned for a second removal of an HTLC in
	// one turn.
	ErrAlreadyRemoved = errors.New("HTLC already removed in this turn")

	// ErrWrongHeight is returned for a commitment_signed for a commitment
	// number other than the receiver's next.
	ErrWrongHeight = errors.New("commitment_signed for the wrong " +
		"commitment number")

	// ErrWrongDigest is returned for a commitment_signed that signs a
	// commitment other than the one the receiver computes.
	ErrWrongDigest = errors.New("commitment_signed over the wrong " +
		"commitment")

	// ErrBadSignature is returned for a commitment_signed whose ECC half
	// or PQC half does not verify.
	ErrBadSignature = errors.New("commitment_signed half does not verify")

	// ErrUnexpectedRevocation is returned for a revoke_and_ack while no
	// commitment of ours awaits one.
	ErrUnexpectedRevocation = errors.New("unexpected revoke_and_ack")

	// ErrWrongRevocation is returned for a revoke_and_ack that revokes a
	// commitment other than the peer's current one.
	ErrWrongRevocation = errors.New("revoke_and_ack for the wrong " +
		"commitment")

	// ErrUnexpectedYield is returned for a yield the node did not ask for
	// or can no longer accept.
	ErrUnexpectedYield = errors.New("unexpected yield")

	// ErrUnexpectedReestablish is returned for a channel_reestablish
	// received outside reconnection.
	ErrUnexpectedReestablish = errors.New("channel_reestablish outside " +
		"reconnection")

	// ErrCannotSync is returned when the peer's channel_reestablish is not
	// consistent with this node's persisted state.
	ErrCannotSync = errors.New("channel_reestablish cannot be reconciled")
)

// ErrCannotAfford is the reason an add is refused, if the node offers it, or
// is a violation, if the peer does: the add fails the bound on an offer
// (offerOK). It is AmtErr.cannotAfford in the Lean model, which is not one of
// the ledger's own reasons, so it stands apart from the two lists above.
var ErrCannotAfford = errors.New("update_add_htlc breaks the bound on " +
	"an offer")

// Refusal is the error for a local command the protocol does not allow. The
// ledger is unchanged and nothing is sent.
type Refusal struct {
	// Command names the refused command.
	Command string

	// Err is the reason.
	Err error
}

// Error returns a description of the refusal.
func (r *Refusal) Error() string {
	return fmt.Sprintf("%s refused: %v", r.Command, r.Err)
}

// Unwrap returns the reason.
func (r *Refusal) Unwrap() error {
	return r.Err
}

// Violation is the error for a peer message the protocol does not allow.
// The receiver must fail the channel.
type Violation struct {
	// Message is the offending message.
	Message Message

	// Err is the reason.
	Err error
}

// Error returns a description of the violation.
func (v *Violation) Error() string {
	return fmt.Sprintf("protocol violation on %v: %v", v.Message, v.Err)
}

// Unwrap returns the reason.
func (v *Violation) Unwrap() error {
	return v.Err
}

// refuse returns a *Refusal.
func refuse(cmd string, err error) error {
	return &Refusal{Command: cmd, Err: err}
}

// violate returns a *Violation.
func violate(m Message, err error) error {
	return &Violation{Message: m, Err: err}
}
