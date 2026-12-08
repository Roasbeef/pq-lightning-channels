---
title: "Source: owner direction of 2026-12-07"
type: source
updated: 2026-12-07
sources: [docs/raw/2026-12-07-owner-direction.md, docs/next.md, docs/stack-handoff.md, docs/design.md]
---

# Source: owner direction of 2026-12-07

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
