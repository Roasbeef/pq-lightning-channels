// Package ledger is a value model of one node's state in the turn-taking
// channel update protocol of docs/spec/01-turn-protocol.md.
//
// The package exists so that the protocol's rules can be stated, tested and
// checked against the TLA+ model in tla/ before any state machine, signature
// code or transaction code is written. It holds no amounts, scripts, keys or
// signatures. An HTLC or a PTLC is an id with a status and a lock kind, hash
// or point, a commitment is a height and a table of them, and a signature is
// reduced to the digest of what it signed and one boolean that says whether
// both the ECC half and the PQC half verified. No rule depends on the lock
// kind; it is recorded because it is part of what a commitment is. The leaf of the signer's stateful pq_funding_key that signs a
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
