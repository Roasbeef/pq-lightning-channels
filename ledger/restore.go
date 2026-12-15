package ledger

import (
	"fmt"
	"reflect"
	"slices"
)

// Persisted is the part of a node's turn phase that is written to disk
// (rule S1). It is a sealed sum. A node at rest persists no phase, because
// the resting turn is decided again on reconnection; a node in the middle of
// a turn persists where it is, with what it needs to finish the turn
// exactly as it began.
type Persisted interface {
	persisted()
}

// AtRest means no turn was in progress at the last write: the node was in
// HoldIdle, Building, WaitIdle or Following, all of which restore the same
// way, since the updates of a turn are not persisted before it is signed.
type AtRest struct{}

// HolderSigned means the node had signed for its own turn and had no
// revocation for it: PhaseSigned.
type HolderSigned struct {
	// Updates are the turn's updates, to be retransmitted as they were.
	Updates []Update

	// Pending is the signed commitment and its digest.
	Pending InFlight
}

// HolderRevoked means the node had received the peer's revocation for its
// own turn and awaited the peer's signature: PhaseRevoked.
type HolderRevoked struct {
	// Updates are the turn's updates, needed to check the signature.
	Updates []Update
}

// ResponderAnswered means the node had accepted the peer's signature and
// answered it, and awaited the revocation that ends the peer's turn:
// PhaseAnswered.
type ResponderAnswered struct {
	// Pending is the commitment the node signed in answer.
	Pending InFlight
}

func (AtRest) persisted()            {}
func (HolderSigned) persisted()      {}
func (HolderRevoked) persisted()     {}
func (ResponderAnswered) persisted() {}

// Restored is what a node has on disk: the state it restarts from after a
// crash, and the state it continues from after any disconnection (rule E1).
// Its only way back to a Ledger is Reestablish.
//
// The channel's funding and limits are part of it, since a channel's
// parameters are written when it opens and a restarted node needs them to
// apply the bound on offers.
type Restored struct {
	lesser  bool
	funding Funding
	limits  Limits
	local   Commitment
	remote  Commitment
	turn    Persisted
}

// Restore returns the ledger's persisted state: what is on disk if every
// Step's Persist was written.
func (l Ledger) Restore() Restored {
	r := Restored{
		lesser:  l.lesser,
		funding: l.funding,
		limits:  l.limits,
		local:   l.local,
		remote:  l.remote,
		turn:    AtRest{},
	}

	switch t := l.turn.(type) {
	case Signed:
		r.turn = HolderSigned{Updates: slices.Clone(t.Updates),
			Pending: t.Pending}
	case Revoked:
		r.turn = HolderRevoked{Updates: slices.Clone(t.Updates)}
	case Answered:
		r.turn = ResponderAnswered{Pending: t.Pending}
	}

	return r
}

// Local returns the persisted current commitment.
func (r Restored) Local() Commitment {
	return r.local
}

// Remote returns the persisted current commitment of the peer.
func (r Restored) Remote() Commitment {
	return r.remote
}

// Turn returns the persisted phase.
func (r Restored) Turn() Persisted {
	return r.turn
}

// Equal reports whether two persisted states are the same.
func (r Restored) Equal(o Restored) bool {
	return r.lesser == o.lesser && r.funding == o.funding &&
		r.limits == o.limits && r.local.Equal(o.local) &&
		r.remote.Equal(o.remote) && persistedEqual(r.turn, o.turn)
}

// persistedEqual reports whether two persisted phases are the same.
func persistedEqual(a, b Persisted) bool {
	switch a := a.(type) {
	case HolderSigned:
		b, ok := b.(HolderSigned)
		return ok && slices.Equal(a.Updates, b.Updates) &&
			a.Pending.Equal(b.Pending)

	case HolderRevoked:
		b, ok := b.(HolderRevoked)
		return ok && slices.Equal(a.Updates, b.Updates)

	case ResponderAnswered:
		b, ok := b.(ResponderAnswered)
		return ok && a.Pending.Equal(b.Pending)

	default:
		return reflect.TypeOf(a) == reflect.TypeOf(b)
	}
}

// pending returns the persisted in-flight commitment, if any.
func (r Restored) pending() (InFlight, bool) {
	switch t := r.turn.(type) {
	case HolderSigned:
		return t.Pending, true
	case ResponderAnswered:
		return t.Pending, true
	default:
		return InFlight{}, false
	}
}

// ChannelReestablish returns the channel_reestablish the node sends (rule
// E2).
func (r Restored) ChannelReestablish() ChannelReestablish {
	var unfinished bool
	switch r.turn.(type) {
	case HolderSigned, HolderRevoked:
		unfinished = true
	}

	return ChannelReestablish{
		NextCommitmentNumber: r.local.Height + 1,
		NextRevocationNumber: r.remote.Height,
		TurnUnfinished:       unfinished,
	}
}

// SyncPlan is what a node does after channel_reestablish. It is a sealed
// sum with one variant per row of the reconnection table in the spec.
type SyncPlan interface {
	// Messages lists what the plan sends, in order.
	Messages() []Message

	syncPlan()
}

// Resume means no turn is unfinished. Nothing is retransmitted, and the
// node with the lesser node id holds the turn (rule E6).
type Resume struct{}

// Await means a turn is unfinished and this node has nothing to
// retransmit: it waits for the peer's retransmission or next message.
type Await struct{}

// ReplayTurn means this node's turn is unfinished and the peer never
// received its commitment_signed. The node retransmits the turn's updates
// and the same commitment_signed, over the same digest with the same leaf
// (rule E3).
type ReplayTurn struct {
	// Updates are the turn's updates, in their original order.
	Updates []Update

	// Sig is the original commitment_signed.
	Sig CommitmentSigned
}

// ResendRevocation means this node sent the revoke_and_ack that ends its
// turn and the peer never received it. The node sends it again, which hands
// the peer the turn (rule E5).
type ResendRevocation struct {
	// Revocation is the revoke_and_ack to resend.
	Revocation RevokeAndAck
}

// ResendAnswer means this node answered the peer's commitment_signed and
// the peer lacks some of the answer. Revocation is set if the peer never
// received the revoke_and_ack, Sig if it never received the
// commitment_signed. At least one is set (rule E4).
type ResendAnswer struct {
	// Revocation is the revoke_and_ack to resend, if any.
	Revocation *RevokeAndAck

	// Sig is the commitment_signed to resend, if any, with its original
	// digest.
	Sig *CommitmentSigned
}

func (Resume) syncPlan()           {}
func (Await) syncPlan()            {}
func (ReplayTurn) syncPlan()       {}
func (ResendRevocation) syncPlan() {}
func (ResendAnswer) syncPlan()     {}

// Messages returns nothing.
func (Resume) Messages() []Message { return nil }

// Messages returns nothing.
func (Await) Messages() []Message { return nil }

// Messages returns the updates and then the commitment_signed.
func (p ReplayTurn) Messages() []Message {
	msgs := make([]Message, 0, len(p.Updates)+1)
	for _, u := range p.Updates {
		msgs = append(msgs, UpdateMsg{Update: u})
	}

	return append(msgs, p.Sig)
}

// Messages returns the revoke_and_ack.
func (p ResendRevocation) Messages() []Message {
	return []Message{p.Revocation}
}

// Messages returns the revoke_and_ack and then the commitment_signed, each
// if set, in the order they were first sent.
func (p ResendAnswer) Messages() []Message {
	var msgs []Message
	if p.Revocation != nil {
		msgs = append(msgs, *p.Revocation)
	}
	if p.Sig != nil {
		msgs = append(msgs, *p.Sig)
	}

	return msgs
}

// cannotSync returns the *Violation for an inconsistent channel_reestablish.
func cannotSync(peer ChannelReestablish, why string) error {
	return violate(peer, fmt.Errorf("%w: %s", ErrCannotSync, why))
}

// Reestablish answers the peer's channel_reestablish (rules E3 to E7). It
// returns the ledger the protocol continues from and the plan of what to
// retransmit, or a *Violation if the peer's counters and field cannot be
// reconciled with this node's persisted state.
func (r Restored) Reestablish(peer ChannelReestablish) (Ledger, SyncPlan,
	error) {

	var (
		nr = peer.NextRevocationNumber
		nc = peer.NextCommitmentNumber

		// owes: the peer never received our last revoke_and_ack.
		owes = r.local.Height > 0 && nr == r.local.Height-1

		// synced: the peer received our last revoke_and_ack.
		synced = nr == r.local.Height

		pending, inFlight = r.pending()

		// lacks: the peer never received our in-flight signature.
		lacks = inFlight && nc == pending.Commitment.Height

		// has: the peer received every signature we sent.
		has = nc == r.remote.Height+1
	)
	if inFlight {
		has = nc == pending.Commitment.Height+1
	}

	l := Ledger{
		lesser:  r.lesser,
		funding: r.funding,
		limits:  r.limits,
		local:   r.local,
		remote:  r.remote,
	}

	switch t := r.turn.(type) {
	case HolderSigned:
		if !synced || !(lacks || has) || peer.TurnUnfinished {
			return Ledger{}, nil, cannotSync(peer,
				"our turn is signed and unfinished")
		}

		l.turn = Signed{Updates: slices.Clone(t.Updates),
			Pending: t.Pending}
		if lacks {
			return l, ReplayTurn{
				Updates: slices.Clone(t.Updates),
				Sig:     t.Pending.sig(),
			}, nil
		}

		return l, Await{}, nil

	case HolderRevoked:
		if !synced || !has || peer.TurnUnfinished {
			return Ledger{}, nil, cannotSync(peer,
				"our turn is revoked and unfinished")
		}

		l.turn = Revoked{Updates: slices.Clone(t.Updates)}

		return l, Await{}, nil

	case ResponderAnswered:
		if !(owes || synced) || !(lacks || has) ||
			!(peer.TurnUnfinished || synced && has) {

			return Ledger{}, nil, cannotSync(peer,
				"the peer's turn is answered and unfinished")
		}

		l.turn = Answered{Pending: t.Pending}
		if !owes && !lacks {
			return l, Await{}, nil
		}

		var plan ResendAnswer
		if owes {
			plan.Revocation = &RevokeAndAck{Height: r.local.Height - 1}
		}
		if lacks {
			sig := t.Pending.sig()
			plan.Sig = &sig
		}

		return l, plan, nil

	default:
		switch {
		case !has:
			return Ledger{}, nil, cannotSync(peer,
				"the peer expects a commitment we never signed")

		case peer.TurnUnfinished && synced:
			l.turn = WaitIdle{}
			return l, Await{}, nil

		case peer.TurnUnfinished:
			return Ledger{}, nil, cannotSync(peer,
				"the peer's turn is unfinished but we owe it "+
					"a revocation")

		case owes:
			l.turn = WaitIdle{}
			return l, ResendRevocation{
				Revocation: RevokeAndAck{
					Height: r.local.Height - 1,
				},
			}, nil

		case synced:
			l.turn = WaitIdle{}
			if r.lesser {
				l.turn = HoldIdle{}
			}

			return l, Resume{}, nil

		default:
			return Ledger{}, nil, cannotSync(peer,
				"the peer expects a revocation we never sent")
		}
	}
}
