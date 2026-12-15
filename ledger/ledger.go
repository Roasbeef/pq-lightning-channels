package ledger

import "slices"

// Ledger is one node's state in the turn protocol: its current commitment,
// the peer's current commitment as it knows it, and its turn phase with the
// data the phase needs. Rule identifiers in the comments (U1, C3, and so on) refer to
// docs/spec/01-turn-protocol.md.
//
// A Ledger is a value. Every method returns a new ledger and leaves the
// receiver unchanged, so a caller can compute what an event would do before
// anything happens.
//
// A Ledger also holds the channel's opening balances and the limits on what
// each party offers, both fixed when the channel opens, and refuses an add
// that breaks the bound (offerOK).
type Ledger struct {
	lesser  bool
	funding Funding
	limits  Limits
	local   Commitment
	remote  Commitment
	turn    Turn
}

// Step is what a node must do after a transition, in order: write Persist if
// it is set, and only then send Send. Persist is the node's whole persisted
// state after the transition, as a value.
type Step struct {
	// Persist is the state to write before anything is sent, or nil if
	// the transition changes nothing that is persisted.
	Persist *Restored

	// Send lists the messages for the peer, in order.
	Send []Message
}

// New returns the ledger of a freshly opened channel (rule G1). Both
// commitments are at height zero with no HTLCs, and leaf zero of each node's
// pq_funding_key signed the peer's commitment zero during funding. The node
// with the lesser node id holds the first turn. The funding and the limits
// are the channel's, from this node's point of view; the peer's ledger
// holds them with the parties exchanged (ForPeer).
func New(lesser bool, funding Funding, limits Limits) Ledger {
	l := Ledger{
		lesser:  lesser,
		funding: funding,
		limits:  limits,
		turn:    WaitIdle{},
	}
	if lesser {
		l.turn = HoldIdle{}
	}

	return l
}

// Lesser reports whether the node has the lesser node id.
func (l Ledger) Lesser() bool {
	return l.lesser
}

// Funding returns the channel's opening balances.
func (l Ledger) Funding() Funding {
	return l.funding
}

// Limits returns the limits on what each party offers.
func (l Ledger) Limits() Limits {
	return l.limits
}

// Local returns the node's current commitment.
func (l Ledger) Local() Commitment {
	return l.local
}

// Remote returns the peer's current commitment as the node knows it.
func (l Ledger) Remote() Commitment {
	return l.remote
}

// Turn returns the node's phase and its data. The returned value shares no
// memory with the ledger.
func (l Ledger) Turn() Turn {
	return cloneTurn(l.turn)
}

// Phase returns the node's phase.
func (l Ledger) Phase() Phase {
	return l.turn.Phase()
}

// HoldsTurn reports whether the node holds the turn.
func (l Ledger) HoldsTurn() bool {
	return l.turn.Phase().Holder()
}

// InFlight returns the commitment the node signed for the peer and holds no
// revocation for, if any.
func (l Ledger) InFlight() (InFlight, bool) {
	switch t := l.turn.(type) {
	case Signed:
		return t.Pending, true
	case Answered:
		return t.Pending, true
	default:
		return InFlight{}, false
	}
}

// persisted returns a Step that persists the ledger's state and then sends
// the given messages.
func (l Ledger) persisted(msgs ...Message) Step {
	r := l.Restore()
	return Step{Persist: &r, Send: msgs}
}

// holderUpdates returns the updates of the turn if the node may still add
// to it: it holds the turn and has not signed (rule U1).
func (l Ledger) holderUpdates(cmd string) ([]Update, error) {
	switch t := l.turn.(type) {
	case HoldIdle:
		return nil, nil
	case Building:
		return t.Updates, nil
	case Signed, Revoked:
		return nil, refuse(cmd, ErrAlreadySigned)
	default:
		return nil, refuse(cmd, ErrNotHolder)
	}
}

// removable checks that the HTLC with the given key may be removed in a turn
// with the given updates so far: it is live in both current commitments,
// which is BOLT 2's "irrevocably committed", and the turn has not already
// removed it (rules U3 and U6).
func (l Ledger) removable(k HtlcKey, updates []Update) error {
	if l.local.Table.Status(k) != Live || l.remote.Table.Status(k) != Live {
		return ErrNotRemovable
	}

	removed := slices.ContainsFunc(updates, func(u Update) bool {
		return u.Kind != Add && u.ID == k.ID
	})
	if removed {
		return ErrAlreadyRemoved
	}

	return nil
}

// Add returns the ledger after the node offers a new HTLC or PTLC in its
// turn, with the next id of its own sequence, the given lock kind and the
// given amount in millisatoshis (rules U1 and U2). HashLock offers an HTLC
// and PointLock a PTLC. An add the node cannot afford is refused with
// ErrCannotAfford (offerOK), after the protocol's own checks.
func (l Ledger) Add(lock LockKind, amount uint64) (Ledger, Step, error) {
	updates, err := l.holderUpdates("add")
	if err != nil {
		return l, Step{}, err
	}

	id := l.local.Table.apply(Local, updates).NextID(Local)
	u := Update{Kind: Add, ID: id, Lock: lock, Amount: amount}
	if !l.offerOK(Local, updates, u) {
		return l, Step{}, refuse("add", ErrCannotAfford)
	}

	next := l
	next.turn = Building{Updates: appendUpdate(updates, u)}

	return next, Step{Send: []Message{UpdateMsg{Update: u}}}, nil
}

// Fulfill returns the ledger after the node fulfills the peer's HTLC with
// the given id in its turn (rules U1 and U3).
func (l Ledger) Fulfill(id uint64) (Ledger, Step, error) {
	return l.remove("fulfill", Fulfill, id)
}

// Fail returns the ledger after the node fails the peer's HTLC with the
// given id in its turn (rules U1 and U3).
func (l Ledger) Fail(id uint64) (Ledger, Step, error) {
	return l.remove("fail", Fail, id)
}

// remove is Fulfill and Fail.
func (l Ledger) remove(cmd string, kind UpdateKind, id uint64) (Ledger, Step,
	error) {

	updates, err := l.holderUpdates(cmd)
	if err != nil {
		return l, Step{}, err
	}

	err = l.removable(HtlcKey{Offerer: Remote, ID: id}, updates)
	if err != nil {
		return l, Step{}, refuse(cmd, err)
	}

	u := Update{Kind: kind, ID: id}
	next := l
	next.turn = Building{Updates: appendUpdate(updates, u)}

	return next, Step{Send: []Message{UpdateMsg{Update: u}}}, nil
}

// Sign returns the ledger after the turn holder signs the peer's next
// commitment, which is the peer's current commitment with this turn's
// updates (rules C1, C4 and S2). The signature uses the leaf whose index is
// the commitment's height, and the signed commitment, its digest and the
// turn's updates are persisted before the commitment_signed is sent.
func (l Ledger) Sign() (Ledger, Step, error) {
	var updates []Update
	switch t := l.turn.(type) {
	case HoldIdle:
		return l, Step{}, refuse("sign", ErrNothingToSign)
	case Building:
		updates = t.Updates
	case Signed, Revoked:
		return l, Step{}, refuse("sign", ErrAlreadySigned)
	default:
		return l, Step{}, refuse("sign", ErrNotHolder)
	}

	c := Commitment{
		Height: l.remote.Height + 1,
		Table:  l.remote.Table.apply(Local, updates),
	}
	pending := InFlight{
		Commitment: c,
		Digest:     c.digest(Remote, l.lesser),
	}

	next := l
	next.turn = Signed{Updates: slices.Clone(updates), Pending: pending}

	return next, next.persisted(pending.sig()), nil
}

// RequestTurn returns the ledger after the node asks for the turn with
// update_noop (rule N1). Only a node in WaitIdle with no request outstanding
// may ask.
func (l Ledger) RequestTurn() (Ledger, Step, error) {
	switch t := l.turn.(type) {
	case WaitIdle:
		if t.Requested {
			return l, Step{}, refuse("request turn",
				ErrRequestOutstanding)
		}

	case Following, Answered:
		return l, Step{}, refuse("request turn", ErrTurnInProgress)

	default:
		return l, Step{}, refuse("request turn", ErrHolder)
	}

	next := l
	next.turn = WaitIdle{Requested: true}

	return next, Step{Send: []Message{UpdateNoop{}}}, nil
}

// Receive returns the ledger after the node receives a message from the
// peer. A message the protocol does not allow returns a *Violation and the
// unchanged ledger.
func (l Ledger) Receive(msg Message) (Ledger, Step, error) {
	switch m := msg.(type) {
	case UpdateNoop:
		return l.receiveNoop()

	case Yield:
		return l.receiveYield(m)

	case UpdateMsg:
		return l.receiveUpdate(m)

	case CommitmentSigned:
		return l.receiveSig(m)

	case RevokeAndAck:
		return l.receiveRevocation(m)

	default:
		return l, Step{}, violate(msg, ErrUnexpectedReestablish)
	}
}

// receiveNoop answers a turn request: with yield if the node holds the turn
// and has sent nothing in it (rule N2), and by ignoring it otherwise (rule
// N3).
func (l Ledger) receiveNoop() (Ledger, Step, error) {
	if _, ok := l.turn.(HoldIdle); !ok {
		return l, Step{}, nil
	}

	next := l
	next.turn = WaitIdle{}

	return next, Step{Send: []Message{Yield{}}}, nil
}

// receiveYield takes the turn handed over in answer to the node's request
// (rule N5).
func (l Ledger) receiveYield(m Yield) (Ledger, Step, error) {
	if t, ok := l.turn.(WaitIdle); !ok || !t.Requested {
		return l, Step{}, violate(m, ErrUnexpectedYield)
	}

	next := l
	next.turn = HoldIdle{}

	return next, Step{}, nil
}

// receiveUpdate takes one update of the peer's turn (rules U4 to U7). An add
// the peer cannot afford is a violation with ErrCannotAfford (offerOK),
// after the protocol's own checks.
func (l Ledger) receiveUpdate(m UpdateMsg) (Ledger, Step, error) {
	var updates []Update
	switch t := l.turn.(type) {
	case WaitIdle:
	case Following:
		updates = t.Updates
	default:
		return l, Step{}, violate(m, ErrOutOfTurn)
	}

	u := m.Update
	switch u.Kind {
	case Add:
		want := l.local.Table.apply(Remote, updates).NextID(Remote)
		if u.ID != want {
			return l, Step{}, violate(m, ErrBadHtlcID)
		}

	case Fulfill, Fail:
		err := l.removable(HtlcKey{Offerer: Local, ID: u.ID}, updates)
		if err != nil {
			return l, Step{}, violate(m, err)
		}

	default:
		return l, Step{}, violate(m, ErrOutOfTurn)
	}

	if !l.offerOK(Remote, updates, u) {
		return l, Step{}, violate(m, ErrCannotAfford)
	}

	next := l
	next.turn = Following{Updates: appendUpdate(updates, u)}

	return next, Step{}, nil
}

// checkSig checks a commitment_signed for the node's next commitment, which
// is its current commitment with the given updates from the given sender
// (rule C7).
func (l Ledger) checkSig(m CommitmentSigned, sender Party,
	updates []Update) (Commitment, error) {

	c := Commitment{
		Height: l.local.Height + 1,
		Table:  l.local.Table.apply(sender, updates),
	}
	switch {
	case m.Height != c.Height:
		return c, violate(m, ErrWrongHeight)
	case m.Digest != c.digest(Local, l.lesser):
		return c, violate(m, ErrWrongDigest)
	case !m.Verified:
		return c, violate(m, ErrBadSignature)
	}

	return c, nil
}

// receiveSig takes a commitment_signed: the holder's, which the node answers
// with revoke_and_ack and its own commitment_signed (rules C2, C6, C7, R1),
// or the answer to the node's own, which it acknowledges with the
// revoke_and_ack that ends its turn (rule R2).
func (l Ledger) receiveSig(m CommitmentSigned) (Ledger, Step, error) {
	switch t := l.turn.(type) {
	case Following:
		c, err := l.checkSig(m, Remote, t.Updates)
		if err != nil {
			return l, Step{}, err
		}

		answer := Commitment{Height: l.remote.Height + 1, Table: c.Table}
		pending := InFlight{
			Commitment: answer,
			Digest:     answer.digest(Remote, l.lesser),
		}

		next := l
		next.local = c
		next.turn = Answered{Pending: pending}

		return next, next.persisted(
			RevokeAndAck{Height: l.local.Height}, pending.sig(),
		), nil

	case Revoked:
		c, err := l.checkSig(m, Local, t.Updates)
		if err != nil {
			return l, Step{}, err
		}

		next := l
		next.local = c
		next.turn = WaitIdle{}

		return next, next.persisted(
			RevokeAndAck{Height: l.local.Height},
		), nil

	case WaitIdle:
		return l, Step{}, violate(m, ErrEmptyTurn)

	default:
		return l, Step{}, violate(m, ErrOutOfTurn)
	}
}

// receiveRevocation takes a revoke_and_ack for the peer's current
// commitment: the answer to the holder's commitment_signed, or the one that
// ends the peer's turn and hands this node the turn (rule R3).
func (l Ledger) receiveRevocation(m RevokeAndAck) (Ledger, Step, error) {
	pending, ok := l.InFlight()
	if !ok {
		return l, Step{}, violate(m, ErrUnexpectedRevocation)
	}
	if m.Height != l.remote.Height {
		return l, Step{}, violate(m, ErrWrongRevocation)
	}

	next := l
	next.remote = pending.Commitment
	switch t := l.turn.(type) {
	case Signed:
		next.turn = Revoked{Updates: slices.Clone(t.Updates)}
	default:
		next.turn = HoldIdle{}
	}

	return next, next.persisted(), nil
}
