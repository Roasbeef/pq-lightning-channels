// Package pqtx builds the channel's transactions: the funding transaction,
// the commitment, the second-level and PTLC-claim transactions, the
// cooperative close, the sweeps and the fee-paying child.
//
// It is a transcription of the Lean package's transaction layer
// (docs/formal/chain/PqChain/Tx/Build.lean and Channel.lean, on btclean's
// assembler and BIP 341 signature hash), and the vectors under
// testdata/vectors/tx.json, which that package computes, are its tests.
// Every builder here has the Lean builder of the same name, and each
// comment cites the spec rule the Lean builder cites.
//
// The boundary exists so that the transactions are built in one place,
// from the trees of package pqscript, by code that a reader can hold next
// to the Lean definitions. The package does no I/O and starts no
// goroutines, and its builders are plain functions over values, so that
// they stay translatable to a model.
//
// Three things the Lean satisfier checks are not checked here, and the
// package documents each where it applies. An ECC leaf is not refused under
// a rule that disables ECC, since pqscript.Rule has no such flag. A
// signature the Signer returns
// is not verified: the Lean satisfier asks the rule's verification
// whether the item is accepted, and for a signer that signs correctly the
// answer is always yes. And the stack bound of 1,000 items is not checked:
// the channel's leaves need at most five witness items, so the bound
// cannot be reached from any tree of package pqscript.
//
// Nothing here says the channel type is secure. The base layer it builds
// for is a proposal with no BIP text.
package pqtx
