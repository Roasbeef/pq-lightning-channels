// Package ledger is a value model of one node's state in the turn-taking
// channel update protocol of docs/spec/01-turn-protocol.md.
//
// The package exists so that the protocol's rules can be stated, tested and
// checked against the TLA+ model in tla/ before any state machine, signature
// code or transaction code is written. It holds no scripts, keys or
// signatures. An HTLC or a PTLC is an id with a status, a lock kind, hash or
// point, and an amount in millisatoshis, a commitment is a height and a
// table of them, and a signature is reduced to the digest of what it signed
// and one boolean that says whether both the ECC half and the PQC half
// verified. No rule of the turn protocol depends on the lock kind or the
// amount; both are recorded because they are part of what a commitment is.
//
// Amounts are checked by one test apart from the protocol's rules: BOLT 2's
// bound on what a node offers (amounts.go), against the opening balances
// (Funding) and the limits each party announced (Limits). With it, no
// balance of a reachable state is negative and the balances and the locked
// value add up to the opening balances, which the Lean model in
// docs/formal/lean proves of its own steps and checks against this package
// on recorded calls. The leaf of the signer's stateful pq_funding_key that signs a
// commitment is that commitment's height, so the ledger tracks no leaf index
// of its own.
//
// A Ledger is the state of one node. Every method returns a new ledger and
// leaves its receiver unchanged. Nothing here performs I/O, starts a
// goroutine or reads a clock. A method that takes a step also returns a Step,
// which says, as plain values, what must be persisted and what must then be
// sent. A local command the protocol does not allow returns a *Refusal and the
// unchanged ledger. A peer message the protocol does not allow returns a
// *Violation, after which the channel must be failed.
//
// What survives a restart is a Restored value, the persisted part of a
// ledger. Its only way back to a Ledger is Reestablish, given the peer's
// channel_reestablish, which also returns the SyncPlan of what to retransmit.
package ledger
