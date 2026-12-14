---
title: "Source: owner direction of 2026-12-07 and rulings of 2026-12-11"
type: source
updated: 2026-12-14
sources: [docs/raw/2026-12-07-owner-direction.md, docs/raw/2026-12-11-owner-rulings.md, docs/next.md, docs/stack-handoff.md, docs/design.md, docs/spec/README.md]
---

# Source: owner direction of 2026-12-07 and rulings of 2026-12-11

The rulings that shape the design, as the handoffs record them: channels start
from BOLTs pull request 1330 with turn taking from pull request 867; no
identity leaf; a three-leaf funding tree; the commitment number is the funding
key's leaf index; the state machine builds on the protofsm API of lnd pull
request 11229; verification uses P and PlusCal. The same day the owner gave a
direction on signature modes: rely on ECC at every level and also carry SHRINCS
signatures to fall back to (hybrid), with ECC-only and PQC-only as the other
modes. The [signature modes page](../concepts/signature-modes.md) states it.

The repository has no transcript, so the [raw record](../../raw/2026-12-07-owner-direction.md)
points at where each ruling is written down and marks the signature-mode
wording as the agent's. Rulings are not to be relitigated without new
evidence; the open owner decisions are on the
[open questions page](../open-questions.md).

## Rulings of 2026-12-11

After reading the first draft of the channel spec (now [the spec](../../spec/README.md)) the
owner replaced two of the items above. The three-leaf funding tree became a
two-leaf tree, and the three signature modes became two states of one channel.
The rulings, as the [second raw record](../../raw/2026-12-11-owner-rulings.md)
states them: no leaf is spent by SHRINCS signatures alone, so every output has
ECC leaves and hybrid leaves; the funding tree has the MuSig2 leaf and the
hybrid leaf; both sets of signatures are exchanged on every update and the
nodes expect to publish only the ECC-leaf ones; only pure ECC leaves are
expected to be disabled, after which the channel keeps the hybrid signatures;
the top 1,024 leaves of each funding key, a provisional number, are a reserve
for closing signatures and for a node's own commitment at broadcast; past the
last usable leaf a channel may splice or sign statelessly; and a node that
lost its counter signs statelessly at its own cost. The
[funding tree](../concepts/funding-tree.md) and
[signature modes](../concepts/signature-modes.md) pages state the result. The
Go code followed in part: `chansig` moved to the two-leaf tree on 2026-12-14,
and `pqsig` has no reserve.

## Rulings of 2026-12-12

The owner asked for PTLCs in the channel and ruled on two points, in answer
to two questions put in the working session; there is no raw record beyond
this paragraph. First, a PTLC's hybrid leaves carry the same point lock as
its ECC leaves, held by a P-521 adaptor signature, and the documents say
plainly that the lock is only as strong as P-521; a node stops offering PTLCs
once ECC leaves are disabled. A variant with a hash beside the point was
offered and not chosen. Second, the Go ledger and the models record the kind
of lock of each entry. The owner also asked for adaptor signatures to be
added to libp521 in a pull request of its own. The
[PTLCs](../concepts/ptlcs.md) page states the result.
