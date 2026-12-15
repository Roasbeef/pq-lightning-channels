package chanfsm

import "github.com/lightningnetwork/lnd/protofsm"

// This file lists every transition the machine can take. The table is
// documentation, and the tests make it a specification of the machine: a
// transition the table does not list fails them, and so does a listed
// transition that no run and no probe can produce.

type (
	// chanTable is the transition table type of the machine.
	chanTable = protofsm.TransitionTable[ChanState, Event, Outbox]

	// chanFrom is the per-state entry type of the table.
	chanFrom = protofsm.StateTransitions[ChanState, Event, Outbox]

	// chanEntry is a single transition of the table.
	chanEntry = protofsm.TransitionEntry[ChanState, Event, Outbox]
)

// outbox is shorthand for a list of effect types in a table entry.
func outbox(o ...Outbox) []Outbox {
	return o
}

// commands are the local commands, one value of each type.
var commands = []Event{
	AddHTLC{}, FulfillHTLC{}, FailHTLC{}, SignCommitment{},
	RequestTurn{},
}

// to returns an entry to the given state.
func to(ev Event, s ChanState, why string, out ...Outbox) chanEntry {
	return chanEntry{
		Event: ev, ToState: s, Description: why, EmitsOutbox: out,
	}
}

// refused lists the given commands as refused by the ledger in state s.
func refused(s ChanState, why string, evs ...Event) []chanEntry {
	entries := make([]chanEntry, 0, len(evs))
	for _, ev := range evs {
		entries = append(entries, to(ev, s, why, Refused{}))
	}

	return entries
}

// violations lists the given peer messages as protocol violations, which
// fail the channel.
func violations(why string, evs ...Event) []chanEntry {
	entries := make([]chanEntry, 0, len(evs))
	for _, ev := range evs {
		entries = append(entries, chanEntry{
			Event:       ev,
			ToState:     &Failed{},
			Description: why,
			EmitsOutbox: outbox(FailChannel{}),
			IsTerminal:  true,
		})
	}

	return entries
}

// working lists what every state with a ledger does on the events they all
// handle alike, after the state's own entries. No entry leaves a working
// state for Disconnected: a driver that loses the connection discards the
// machine and calls Restart with its disk (rule E1).
func working(own ...[]chanEntry) []chanEntry {
	var entries []chanEntry
	for _, e := range own {
		entries = append(entries, e...)
	}

	return append(entries, violations("G4: channel_reestablish outside "+
		"reconnection.", PeerReestablish{})...)
}

// updatesSent lists the updates a holder that may still update sends, from
// HoldIdle or Building, and the removals the ledger refuses (U1 to U3).
func updatesSent(s ChanState) []chanEntry {
	return append([]chanEntry{
		to(AddHTLC{}, &Building{}, "U1, U2: send update_add_htlc.",
			Send{}),
		to(FulfillHTLC{}, &Building{}, "U1, U3: send "+
			"update_fulfill_htlc.", Send{}),
		to(FailHTLC{}, &Building{}, "U1, U3: send update_fail_htlc.",
			Send{}),
	}, append(refused(s, "U3: the HTLC is not the peer's, not "+
		"irrevocably committed, or already removed in this turn.",
		FulfillHTLC{}, FailHTLC{}), refused(s, "Bound on offers: the "+
		"node cannot afford the add.", AddHTLC{})...)...)
}

// reestablished lists where the peer's channel_reestablish leads, one entry
// per row of the reconnection table, and E7.
func reestablished() []chanEntry {
	ev := PeerReestablish{}

	return append([]chanEntry{
		to(ev, &HoldIdle{}, "E6, Resume: no turn unfinished, lesser "+
			"node id."),
		to(ev, &WaitIdle{}, "E6, Resume or Await: no turn "+
			"unfinished and greater node id, or the peer's turn "+
			"is unfinished."),
		to(ev, &WaitIdle{}, "E5, ResendRevocation: resend the "+
			"revoke_and_ack that ended our turn.", Send{}),
		to(ev, &Signed{}, "E3, Await: the peer has our "+
			"commitment_signed and resends its answer."),
		to(ev, &Signed{}, "E3, ReplayTurn: replay the turn's updates "+
			"and the same commitment_signed.", Send{}),
		to(ev, &Revoked{}, "E3, Await: the peer resends its "+
			"commitment_signed."),
		to(ev, &Answered{}, "E4, Await: the peer has our whole "+
			"answer."),
		to(ev, &Answered{}, "E4, ResendAnswer: resend the part of "+
			"our answer the peer lacks.", Send{}),
	}, violations("E7: the peer's channel_reestablish cannot be "+
		"reconciled.", ev)...)
}

// peerMessages are the peer messages of a working channel, one value of
// each type, apart from channel_reestablish.
var peerMessages = []Event{
	PeerUpdate{}, PeerCommitSig{}, PeerRevokeAndAck{}, PeerNoop{},
	PeerYield{},
}

// Transitions is the transition table of the machine.
var Transitions = chanTable{
	MachineName: "TurnChannelStateMachine",
	States: []chanFrom{{
		FromState: &HoldIdle{},
		Transitions: working(updatesSent(&HoldIdle{}), []chanEntry{
			to(PeerNoop{}, &WaitIdle{}, "N2: hand over the idle "+
				"turn with yield.", Send{}),
		}, refused(&HoldIdle{}, "C1: no empty turns.",
			SignCommitment{}), refused(&HoldIdle{}, "N1: the "+
			"node holds the turn.", RequestTurn{}),
			violations("U4, C6, R3, N5: the peer does not hold "+
				"the turn and asked for nothing.",
				PeerUpdate{}, PeerCommitSig{},
				PeerRevokeAndAck{}, PeerYield{})),
	}, {
		FromState: &Building{},
		Transitions: working(updatesSent(&Building{}), []chanEntry{
			to(SignCommitment{}, &Signed{}, "C1, C5, S2: persist "+
				"the turn, then send commitment_signed.",
				Persist{}, Send{}),
			to(PeerNoop{}, &Building{}, "N3: the turn has "+
				"started; ignore the request."),
		}, refused(&Building{}, "N1: the node holds the turn.",
			RequestTurn{}), violations("U4, C6, R3, N5: the "+
			"peer does not hold the turn and asked for nothing.",
			PeerUpdate{}, PeerCommitSig{}, PeerRevokeAndAck{},
			PeerYield{})),
	}, {
		FromState: &Signed{},
		Transitions: working([]chanEntry{
			to(PeerRevokeAndAck{}, &Revoked{}, "R3, S2: the peer "+
				"revoked; persist.", Persist{}),
			to(PeerNoop{}, &Signed{}, "N3: ignore the request."),
		}, refused(&Signed{}, "U1, C1: the node has signed for "+
			"this turn.", AddHTLC{}, FulfillHTLC{}, FailHTLC{},
			SignCommitment{}), refused(&Signed{}, "N1: the node "+
			"holds the turn.", RequestTurn{}),
			violations("U4, C6, R3, N5: out of turn, or a "+
				"revoke_and_ack for another height.",
				PeerUpdate{}, PeerCommitSig{},
				PeerRevokeAndAck{}, PeerYield{})),
	}, {
		FromState: &Revoked{},
		Transitions: working([]chanEntry{
			to(PeerCommitSig{}, &WaitIdle{}, "R1, R2, S2: accept "+
				"the answer, persist, then send the "+
				"revoke_and_ack that ends the turn.",
				Persist{}, Send{}),
			to(PeerNoop{}, &Revoked{}, "N3: ignore the request."),
		}, refused(&Revoked{}, "U1, C1: the node has signed for "+
			"this turn.", AddHTLC{}, FulfillHTLC{}, FailHTLC{},
			SignCommitment{}), refused(&Revoked{}, "N1: the "+
			"node holds the turn.", RequestTurn{}),
			violations("U4, C7, R3, N5: out of turn, or a "+
				"commitment_signed that fails C7.",
				PeerUpdate{}, PeerCommitSig{},
				PeerRevokeAndAck{}, PeerYield{})),
	}, {
		FromState: &WaitIdle{},
		Transitions: working([]chanEntry{
			to(RequestTurn{}, &WaitIdle{}, "N1: send "+
				"update_noop.", Send{}),
			to(PeerUpdate{}, &Following{}, "U5, U6, U7: the "+
				"peer's turn starts."),
			to(PeerNoop{}, &WaitIdle{}, "N3: a request that "+
				"crossed a turn transfer; ignore it."),
			to(PeerYield{}, &HoldIdle{}, "N5: our request is "+
				"answered; take the turn."),
		}, refused(&WaitIdle{}, "U1, C3: the node does not hold "+
			"the turn.", AddHTLC{}, FulfillHTLC{}, FailHTLC{},
			SignCommitment{}), refused(&WaitIdle{}, "N1: a "+
			"request is outstanding.", RequestTurn{}),
			violations("U5, U6, C8, R3, N5: a bad update or "+
				"one that breaks the bound on offers, an "+
				"empty turn, an unexpected revoke_and_ack "+
				"or yield.", PeerUpdate{}, PeerCommitSig{},
				PeerRevokeAndAck{}, PeerYield{})),
	}, {
		FromState: &Following{},
		Transitions: working([]chanEntry{
			to(PeerUpdate{}, &Following{}, "U5, U6: another "+
				"update of the peer's turn."),
			to(PeerCommitSig{}, &Answered{}, "C2, C7, R1, S2: "+
				"accept, persist, then send revoke_and_ack "+
				"and commitment_signed.", Persist{}, Send{}),
			to(PeerNoop{}, &Following{}, "N3: ignore the "+
				"request."),
		}, refused(&Following{}, "U1, C3: the node does not hold "+
			"the turn.", AddHTLC{}, FulfillHTLC{}, FailHTLC{},
			SignCommitment{}), refused(&Following{}, "N1: the "+
			"peer's turn is under way.", RequestTurn{}),
			violations("U5, U6, C7, R3, N5: a bad update, "+
				"one that breaks the bound on offers, or a "+
				"bad signature, an unexpected revoke_and_ack "+
				"or yield.", PeerUpdate{}, PeerCommitSig{},
				PeerRevokeAndAck{}, PeerYield{})),
	}, {
		FromState: &Answered{},
		Transitions: working([]chanEntry{
			to(PeerRevokeAndAck{}, &HoldIdle{}, "R3, S2: the "+
				"peer's turn ends; persist and take the "+
				"turn.", Persist{}),
			to(PeerNoop{}, &Answered{}, "N3: ignore the "+
				"request."),
		}, refused(&Answered{}, "U1, C3: the node does not hold "+
			"the turn.", AddHTLC{}, FulfillHTLC{}, FailHTLC{},
			SignCommitment{}), refused(&Answered{}, "N1: the "+
			"peer's turn is under way.", RequestTurn{}),
			violations("U4, C6, R3, N5: out of turn, or a "+
				"revoke_and_ack for another height.",
				PeerUpdate{}, PeerCommitSig{},
				PeerRevokeAndAck{}, PeerYield{})),
	}, {
		FromState: &Disconnected{},
		Transitions: append([]chanEntry{
			to(Connect{}, &Reestablishing{}, "E2: send "+
				"channel_reestablish.", Send{}),
		}, refused(&Disconnected{}, "No ledger until "+
			"reestablished.", commands...)...),
	}, {
		FromState: &Reestablishing{},
		Transitions: append(append(reestablished(),
			refused(&Reestablishing{}, "No ledger until "+
				"reestablished.", commands...)...),
			violations("BOLT 2: channel_reestablish must come "+
				"first.", peerMessages...)...),
	}, {
		FromState:   &Failed{},
		Transitions: failedEntries(),
	}},
}

// failedEntries lists how Failed absorbs every event.
func failedEntries() []chanEntry {
	var entries []chanEntry
	for _, ev := range commands {
		entries = append(entries, chanEntry{
			Event:       ev,
			ToState:     &Failed{},
			Description: "Refused: the channel failed.",
			EmitsOutbox: outbox(Refused{}),
			IsTerminal:  true,
		})
	}

	others := append(append([]Event(nil), peerMessages...),
		PeerReestablish{}, Connect{})
	for _, ev := range others {
		entries = append(entries, chanEntry{
			Event:       ev,
			ToState:     &Failed{},
			Description: "Dropped: the channel failed.",
			IsTerminal:  true,
		})
	}

	return entries
}
