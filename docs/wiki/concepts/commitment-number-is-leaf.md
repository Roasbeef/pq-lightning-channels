---
title: The commitment number is the leaf index
type: concept
updated: 2026-12-07
sources: [docs/design.md, docs/spec/turn-protocol.md, pqsig/README.md, chanfsm/README.md]
---

# The commitment number is the leaf index

A SHRINCS stateful signature must never sign two different messages with one
leaf. The owner's ruling of 2026-12-07 makes that easy to state: leaf *n* of a
node's `pq_funding_key` signs the peer's commitment number *n*, and there is no
separate counter to persist. The spec's rule C4 and the property P4
(`NoLeafReuse`) are stated over commitment numbers: no commitment number is
signed with two digests. P4 is implied by P5 (`ExactReplay`), and whether to
fold them is an [open question](../open-questions.md).

Safety rests on three things. Rule S2 writes the in-flight commitment and its
digest in one write before `commitment_signed` is released, so after a crash a
node either retransmits the same message or never released the leaf; mutant
`MutSignBeforePersist` shows what goes wrong without it. Exact replay under
[turn taking](turn-taking.md) gives one transaction per commitment number. And
rule E7 stops a node that is behind its peer from signing. The spec states the
assumption that a completed write is never lost, and notes that a rollback of
only the write before a `commitment_signed` the peer never received is not
detected (an [open question](../open-questions.md)).

The seam is deliberately small. The ledger and `chanfsm` know only the height
and a 32-byte digest; the `Signer` and `Verifier` interfaces take `(height,
digest)`. In [`pqsig`](../implementation/pqsig.md) the library maps a counter c
to leaf c at height 255 - d in a balanced tree of depth d, a stateful
signature spells out its leaf, and `Verify` requires that the leaf equal the
commitment's height.

Two limits follow. A tree has a fixed number of leaves (about a million at
depth 20), after which the channel must splice or sign statelessly, and
nothing in the spec or code bounds the commitment number. After a splice to
fresh funding keys a new tree starts at leaf 0 while commitment numbers
continue. Both are [open questions](../open-questions.md); signing cost is in
[cost of signing](cost-of-signing.md).
