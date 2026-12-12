package ledger

import "fmt"

// Message is a peer message of the turn protocol. It is a sealed sum: the
// only implementations are the types in this file, so a switch over them is
// exhaustive. The messages carry only what the protocol state depends on.
type Message interface {
	fmt.Stringer

	message()
}

// UpdateMsg is update_add_htlc, update_fulfill_htlc, update_fail_htlc or
// update_fail_malformed_htlc, according to its kind. An update_add_htlc
// carries the lock kind of the entry it offers, so it stands for the add of
// a PTLC too.
type UpdateMsg struct {
	// Update is the update the message carries.
	Update Update
}

// CommitmentSigned is commitment_signed for the receiver's next commitment.
// The real message carries an ECC half and a PQC half. Here both are reduced
// to the digest the sender signed and whether both halves verify. The PQC
// half is signed with the leaf of the sender's pq_funding_key whose index is
// Height, so the message carries no separate leaf index.
type CommitmentSigned struct {
	// Height is the commitment number of the receiver's new commitment.
	Height uint64

	// Digest is what the sender signed.
	Digest Digest

	// Verified is true if both the ECC half and the PQC half of the
	// message verify against the commitment the digest names. An honest
	// sender always sets it; the tests clear it to model a bad half.
	Verified bool
}

// RevokeAndAck is revoke_and_ack. Height is the commitment number of the
// sender's commitment that it revokes.
type RevokeAndAck struct {
	// Height is the revoked commitment's number.
	Height uint64
}

// UpdateNoop is update_noop: a request for the turn from a node that does
// not hold it.
type UpdateNoop struct{}

// Yield is yield: the turn holder hands over the turn in answer to
// update_noop.
type Yield struct{}

// ChannelReestablish is channel_reestablish, reduced to BOLT 2's two
// counters and the one field this protocol adds.
type ChannelReestablish struct {
	// NextCommitmentNumber is one more than the height of the sender's
	// current commitment: the number of the next commitment_signed it
	// expects to receive.
	NextCommitmentNumber uint64

	// NextRevocationNumber is the height of the receiver's current
	// commitment as the sender knows it: the number of the next
	// revoke_and_ack it expects to receive.
	NextRevocationNumber uint64

	// TurnUnfinished is set if the sender's persisted state is in the
	// middle of its own turn: it has sent commitment_signed for that turn
	// and has not yet sent the revoke_and_ack that ends it.
	TurnUnfinished bool
}

func (UpdateMsg) message()          {}
func (CommitmentSigned) message()   {}
func (RevokeAndAck) message()       {}
func (UpdateNoop) message()         {}
func (Yield) message()              {}
func (ChannelReestablish) message() {}

// String returns the message in a short form.
func (m UpdateMsg) String() string {
	return "update_" + m.Update.String()
}

// String returns the message in a short form.
func (m CommitmentSigned) String() string {
	return fmt.Sprintf("commitment_signed(h=%d verified=%v)", m.Height,
		m.Verified)
}

// String returns the message in a short form.
func (m RevokeAndAck) String() string {
	return fmt.Sprintf("revoke_and_ack(h=%d)", m.Height)
}

// String returns the message's name.
func (UpdateNoop) String() string {
	return "update_noop"
}

// String returns the message's name.
func (Yield) String() string {
	return "yield"
}

// String returns the message in a short form.
func (m ChannelReestablish) String() string {
	return fmt.Sprintf("channel_reestablish(next_commitment=%d "+
		"next_revocation=%d turn_unfinished=%v)",
		m.NextCommitmentNumber, m.NextRevocationNumber,
		m.TurnUnfinished)
}
