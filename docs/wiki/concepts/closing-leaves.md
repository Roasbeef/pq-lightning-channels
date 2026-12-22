---
title: Closing leaves near the root
type: concept
updated: 2026-12-14
sources: [pqsig/closing.go, pqsig/closing_test.go, docs/formal/chain/README.md, docs/spec/02-funding-and-messages.md, docs/spec/appendix-sizes.md, pqsig/README.md]
---

# Closing leaves near the root

This page describes a proposal that the spec has not adopted. It is tracked in
[issue 37](https://github.com/Roasbeef/pq-lightning-channels/issues/37). The
code for it is in `pqsig`, beside the layout the spec prescribes, and nothing
else in the repository uses it. Nothing here is a security claim.

## The idea

A stateful SHRINCS signature costs 16 bytes for each level between its leaf
and the root of the tree. Rule LF3 of
[spec document 2](../../spec/02-funding-and-messages.md) takes the signatures
that have no commitment number from the top 1,024 leaves of a balanced tree,
so a closing signature under a depth 20 key is 854 bytes, the same as a
commitment signature. Most commitment signatures never reach the chain. A
closing signature through the hybrid funding leaf always does, and a channel
closes once. So the few leaves that sign a close are the ones worth making
small.

The SHRINCS verifier does not know where a signer puts its leaves. It checks
one leaf, its position and its authentication path, and the specification
says a signer may shape its tree as it likes while prescribing only two
shapes. A `pq_funding_key` can therefore be laid out as two subtrees under
one root:

```mermaid
flowchart TD
    root["root of pq_funding_key"]
    root --> commit["balanced tree of depth d<br/>leaf n signs commitment n"]
    root --> chain["unbalanced chain"]
    chain --> c1["..."]
    chain --> c0["closing leaf 0<br/>2 levels below the root"]
    c1 --> c2["..."]
    c1 --> c1leaf["closing leaf 1<br/>3 levels below the root"]
```

The commitment leaves are a balanced tree as before, one level deeper. The
closing leaves hang off a chain under the root's other child. The first is two
levels below the root, and each later one is a level deeper, so the first
attempt at a close has the smallest signature and each replacement by fee
costs 16 bytes more than the one before.

## Sizes

The sizes below are printed by `pqsig.CommitmentSignatureSize` and
`pqsig.ClosingSignatureSize` for a key of depth 20 with 8 closing leaves, and
`TestClosingSizes` pins the first, second and last rows. The balanced column is
the size under today's rules, from rule LF6.

| Signature | Balanced tree, depth 20 | With 8 closing leaves |
|---|---:|---:|
| Commitment | 854 | 870 |
| Closing, first | 854 | 564 |
| Closing, second | 854 | 580 |
| Closing, third | 854 | 596 |
| Closing, eighth | 854 | 660 |

A cooperative close through the hybrid leaf carries one funding-key signature
from each node, and
[appendix A](../../spec/appendix-sizes.md) puts that transaction at 660
virtual bytes with 854-byte signatures. If both nodes sign with their first
closing leaf, each signature is 290 bytes smaller, which is 580 witness bytes
or 145 virtual bytes (arithmetic, not measured on a transaction). The close
would be about 515 virtual bytes.

The cost is 16 bytes on every commitment signature. Those bytes are sent in
every `commitment_signed`, and reach the chain only in a force close through
the hybrid leaf, where the peer's commitment signature is 4 virtual bytes
larger.

A force close may also gain. Rule LF3 reserves a leaf for the node's own
signature on its commitment when it broadcasts through the hybrid leaf. If
that signature took a closing leaf, it would be 564 bytes in place of 854,
and the commitment transaction would be 274 witness bytes smaller on balance
(arithmetic). Whether it should take one is not decided.

With 20 closing leaves or more, the last of them is no smaller than a
commitment signature, so a longer chain buys nothing for a depth 20 key. A
chain of 64, the most `pqsig` allows, ends at a 1,563-byte signature.

## What is in the code

`pqsig.GenerateKeyWithClosing(seed, depth, closing)` generates a key with this
layout. `Sign` is unchanged: leaf n still signs commitment n, since the
commitment leaves come first in the state counter order. `SignClosing(i,
digest)` signs with closing leaf i. `VerifyWithClosing` checks a commitment
signature and `VerifyClosing` a closing signature, each requiring the exact
depth and index the layout gives that leaf before the library verifies. The
tests check that a commitment signature is refused as a closing signature,
that a closing signature is refused as a commitment signature at every height,
and that a commitment signature under this layout is refused by the plain
`Verify`.

The checks are against one layout. A verifier that applied the balanced
layout to a key with closing leaves could accept a closing signature as a
commitment signature when the key has at least as many closing leaves as its
depth, since closing leaf d - 2 then sits where a balanced tree of depth d has
a leaf. The two layouts give different public keys from one seed, so this
needs a verifier that was told the wrong layout for the key it holds.

The Lean package on btclean states the same checks as theorems, over
btclean's transcription of the library's signer
([SHRINCS in the chain README](../../formal/chain/README.md#shrincs)). Within
the bounds `pqsig` enforces, commitment leaves of depth 1 to 30 and 1 to 64
closing leaves, a stateful signature `VerifyClosing` accepts is refused by
`VerifyWithClosing` at every height and the reverse
(`verifyClosing_not_commitment`, `verifyCommitment_not_closing`), and every
signature the key makes at a commitment or closing leaf passes its check.
`wrong_layout_accepts` is the case above for d = 2 with two closing leaves.
A Lean run of the channel signs its cooperative close with a closing leaf
and checks both functions on the signature, and 43 signatures from 10 keys of
the library, closing layout included, are reproduced byte for byte. With
closing leaves a commitment signature is at depth d + 1, 870 bytes at d =
20, and `commitment_signed` still carries at most 70 HTLCs
(`htlc_capacity_closing`).

The layout comes from the SHRINCS library's typed tree,
`Join(Balanced(d), Unbalanced(c-1))`, added in a pull request against the
library's branch
([Roasbeef/btcd pull request 40](https://github.com/Roasbeef/btcd/pull/40)).
`go.mod` pins that commit.

## What is not decided or not done

The SHRINCS specification prescribes only the balanced and unbalanced shapes
and asks for more study of others before production use. A joined layout
gives ordinary public keys and signatures, but the reference implementation
cannot generate one, and the library derives its one-time keys from a seed
that depends on the layout. No analysis of joined layouts was done here.

The spec is unchanged. Rules LF3 to LF5 still describe a reserve of 1,024
leaves at the top of a balanced tree, and this proposal would replace that
with a far smaller number of closing leaves. How many a channel needs depends
on the cap of rule CL6, which is open. The reserve also serves the node's own
signature on a hybrid force close, which this page only sketches.

Both nodes must know the layout to check the leaf a signature names, so the
number of closing leaves would be a channel parameter beside the depth. No
message carries it.

A closing leaf is a one-time key. The record of rule LF5, which closing leaf
signed which message, is still needed, and `pqsig` does not keep it.

See also [the commitment number is the leaf index](commitment-number-is-leaf.md),
[keys for each state](keys-per-state.md) and
[the pqsig package](../implementation/pqsig.md).
