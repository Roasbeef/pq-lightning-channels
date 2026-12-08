---
title: The TLA+ model
type: implementation
updated: 2026-12-07
sources: [tla/README.md, tla/TurnProtocol.tla, tla/check.sh]
---

# The TLA+ model

`tla/TurnProtocol.tla` is the turn protocol in PlusCal, translated to TLA+ in
the same file, with the algorithm in a comment block. It has two nodes with
volatile and persisted state, two in-order queues, and processes for each
node's protocol and user, an environment that cuts, crashes and corrupts, and a
link that reconnects. The signer's leaf is the height, so the model keeps no
leaf index. The ECC and PQC halves are one boolean.

`make tla` (`tla/check.sh`) re-translates the PlusCal and fails if the file's
translation is stale, then runs TLC on ten configurations: three good ones
that must hold, one witness that must be violated, and six mutants that each
remove a rule and must be refuted with the named violation. The bounds are
small: at most two HTLC ids per node with one fault, or one id with six faults,
and liveness with one id and three faults. The README quotes the summary lines
of one run, the state counts and what is not modelled (amounts, a malicious
peer, forwarding, shutdown, splicing, data loss recovery, the real wire
format). It needs TLC 2.19 and a Java of 11 or newer; the system Java on the
development machine is 1.8, and the script looks for Homebrew's openjdk.

Property names match the spec and the [ledger's harness](ledger.md); the P7 and
P8 comments in the file once had each other's labels and were fixed on
2026-12-07 (see [log](../../log.md)). See also the [P model](pmodel.md) and
[verification layers](../concepts/verification-layers.md). The README is
[here](../../../tla/README.md).
