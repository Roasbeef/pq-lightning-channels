package chanfsm

import "github.com/roasbeef/pq-lightning-channels/ledger"

// Event is an input to the state machine: a command from the local node, a
// message from the peer, or a connection coming up. It is a sealed sum,
// so a switch over it is exhaustive. Events carry only what the ledger
// takes: an add's amount, but nothing about routing, which is above this
// package.
type Event interface {
	chanEvent()
}

// AddHTLC is the command to offer the peer a new HTLC or PTLC
// (ledger.Ledger.Add). The entry takes the next id of the node's own
// sequence. The name stays AddHTLC for both kinds; Lock says which. The
// ledger refuses an add that breaks the bound on offers.
type AddHTLC struct {
	// Lock is the new entry's lock kind. The zero value, ledger.HashLock,
	// offers an HTLC; ledger.PointLock offers a PTLC.
	Lock ledger.LockKind

	// Amount is the amount in millisatoshis the entry is worth.
	Amount uint64
}

// FulfillHTLC is the command to fulfill one of the peer's HTLCs
// (ledger.Ledger.Fulfill).
type FulfillHTLC struct {
	// ID is the id of the HTLC the peer offered.
	ID uint64
}

// FailHTLC is the command to fail one of the peer's HTLCs
// (ledger.Ledger.Fail).
type FailHTLC struct {
	// ID is the id of the HTLC the peer offered.
	ID uint64
}

// SignCommitment is the command to sign the peer's next commitment and end
// the sending part of the node's turn (ledger.Ledger.Sign).
type SignCommitment struct{}

// RequestTurn is the command to ask the peer for the turn with update_noop
// (ledger.Ledger.RequestTurn).
type RequestTurn struct{}

// PeerUpdate is an update_add_htlc, update_fulfill_htlc, update_fail_htlc or
// update_fail_malformed_htlc from the peer.
type PeerUpdate struct {
	// Msg is the message.
	Msg ledger.UpdateMsg
}

// PeerCommitSig is a commitment_signed from the peer. Its Verified field is
// set at the edge by a Verifier (see sig.go), never by the peer.
type PeerCommitSig struct {
	// Msg is the message.
	Msg ledger.CommitmentSigned
}

// PeerRevokeAndAck is a revoke_and_ack from the peer.
type PeerRevokeAndAck struct {
	// Msg is the message.
	Msg ledger.RevokeAndAck
}

// PeerNoop is an update_noop from the peer: a request for the turn.
type PeerNoop struct{}

// PeerYield is a yield from the peer: the turn, in answer to our request.
type PeerYield struct{}

// PeerReestablish is a channel_reestablish from the peer.
type PeerReestablish struct {
	// Msg is the message.
	Msg ledger.ChannelReestablish
}

// Connect tells a disconnected machine that a connection to the peer is up,
// so it sends its channel_reestablish (rule E2).
//
// There is no event for a lost connection. A driver handles a disconnection
// exactly as it handles a crash: it discards the machine and continues from
// Restart with what is on disk (rule E1). The reconnection state is then
// always built from the disk, never from a machine whose memory may hold a
// state that a failed write did not record.
type Connect struct{}

func (AddHTLC) chanEvent()          {}
func (FulfillHTLC) chanEvent()      {}
func (FailHTLC) chanEvent()         {}
func (SignCommitment) chanEvent()   {}
func (RequestTurn) chanEvent()      {}
func (PeerUpdate) chanEvent()       {}
func (PeerCommitSig) chanEvent()    {}
func (PeerRevokeAndAck) chanEvent() {}
func (PeerNoop) chanEvent()         {}
func (PeerYield) chanEvent()        {}
func (PeerReestablish) chanEvent()  {}
func (Connect) chanEvent()          {}

// PeerEvent returns the event for a message received from the peer. It is
// the inverse of how the ledger names messages, so a test or a simulation can
// hand one machine's Send effect to the other.
func PeerEvent(msg ledger.Message) Event {
	switch m := msg.(type) {
	case ledger.UpdateMsg:
		return PeerUpdate{Msg: m}
	case ledger.CommitmentSigned:
		return PeerCommitSig{Msg: m}
	case ledger.RevokeAndAck:
		return PeerRevokeAndAck{Msg: m}
	case ledger.UpdateNoop:
		return PeerNoop{}
	case ledger.Yield:
		return PeerYield{}
	default:
		return PeerReestablish{Msg: msg.(ledger.ChannelReestablish)}
	}
}

// Outbox is an effect a transition asks the driver to carry out, in the
// order the transition emits them. It is a sealed sum.
type Outbox interface {
	chanOutbox()
}

// Persist asks the driver to write the node's whole persisted state. The
// driver must complete the write before it carries out any later effect of
// the same event, in particular before it releases a Send (rule S2). If the
// write fails, the driver must carry out no later effect, discard the
// machine, and continue only from Restart with what is on disk, as it does
// after a crash or a disconnection. A machine kept after a failed write holds
// a state the disk does not, and could sign a leaf the disk has no record of.
type Persist struct {
	// State is the state to write.
	State ledger.Restored
}

// Send asks the driver to send messages to the peer, in order. A
// commitment_signed among them is signed by the driver's Signer as it is
// sent, after every earlier Persist has been written.
type Send struct {
	// Msgs are the messages.
	Msgs []ledger.Message
}

// Refused answers a local command that the protocol does not allow now. The
// state is unchanged and nothing else is emitted.
type Refused struct {
	// Err is the reason: a *ledger.Refusal, or ErrNotReestablished or
	// ErrChannelFailed for a command the machine cannot hand to a ledger.
	Err error
}

// FailChannel reports that the channel failed on a protocol violation (rule
// G4). The driver sends error to the peer and stops the channel.
type FailChannel struct {
	// Err is the reason, a *ledger.Violation or ErrReestablishFirst.
	Err error
}

func (Persist) chanOutbox()     {}
func (Send) chanOutbox()        {}
func (Refused) chanOutbox()     {}
func (FailChannel) chanOutbox() {}
