---
title: The commitment number is the leaf index
type: concept
updated: 2026-12-13
sources: [docs/design.md, docs/spec/01-turn-protocol.md, docs/spec/02-funding-and-messages.md, pqsig/README.md, chanfsm/README.md]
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

Some signatures by the funding key have no commitment number: a closing
transaction, and a node's own commitment when it broadcasts through the hybrid
funding leaf. By the owner's ruling of 2026-12-11 the top R leaves of each
tree are a reserve for them, R provisional at 1,024, and commitment numbers
stop at 2^d - R. A reserved leaf is used under the same persist-before-release
rule, which needs a small persisted record of the reserve
([spec document 2](../../spec/02-funding-and-messages.md), section 3). `pqsig` knows no reserve
yet. A proposal to give those signatures their own short leaves near the root
is on the [closing leaves page](closing-leaves.md). A channel announcement still has no leaf.

The rulings also change what a reused leaf costs, as an argument and not a
proof. No leaf is spent by SHRINCS signatures alone any more, so a reused
SHRINCS leaf does not by itself let the peer spend: the hybrid leaf also
needs a P-521 signature the peer cannot make alone. That holds only while
P-521 is unbroken, so the persist rules stay as they are.

Two limits follow. A tree has a fixed number of leaves (about a million at
depth 20). Past the last usable leaf a channel may either splice to fresh
funding keys or sign statelessly (both allowed by the ruling of 2026-12-11,
the mechanism of each open), and a node that lost its counter signs
statelessly at its own cost. Rules C4 and MC3 were written with no exception
for either; since 2026-12-12 they say that a stateful signature for
commitment *n* uses leaf *n* and that a stateless one, in those two cases,
uses no leaf (a resolution recorded in [appendix
B](../../spec/appendix-open.md#4-resolutions-of-2026-12-12), provisional
until the owner reviews it). Nothing in the turn protocol or the code bounds
the commitment number. After a splice to fresh funding keys a new tree starts
at leaf 0 while commitment numbers continue. These are
[open questions](../open-questions.md); signing cost is in
[cost of signing](cost-of-signing.md).
