// Package chanfsm is the state machine of one node of the turn protocol of
// docs/spec/01-turn-protocol.md, written with lnd's protofsm API.
//
// The package exists to put the ledger package's value model behind the
// interface a channel actor drives: a state, an event, and a transition that
// returns the next state and its effects as values. It adds no protocol rule.
// Every decision is the ledger's: a state wraps a ledger.Ledger, or the
// ledger.Restored a node has on disk, and a transition calls the ledger and
// turns what it returns into the next state and outbox effects. A Step's
// Persist becomes a Persist effect emitted strictly before the Send effect
// that carries its messages; a *ledger.Refusal becomes a Refused effect with
// the state unchanged; a *ledger.Violation becomes a FailChannel effect and
// the Failed state.
//
// The package does no I/O, starts no goroutine and reads no clock. A caller
// drives a state with protofsm.ApplyEvents, one event at a time, and carries
// out the effects it returns in order. Signatures are applied at that edge,
// through the Signer and Verifier interfaces of sig.go, because the ledger
// reduces a signature to a digest and one boolean.
//
// The package covers only the core channel state machine. There is no link,
// switch, wallet, funding flow, transaction or script here.
package chanfsm
