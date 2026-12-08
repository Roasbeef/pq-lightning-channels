# Owner direction of 2026-12-07

Not verbatim. The owner's rulings reached this repository through the
handoff documents and through the briefs given to the agents, and the
repository holds no transcript of the messages. This file points at where
each ruling is recorded and says which are applied.

Rulings recorded in docs/stack-handoff.md ("Owner rulings") and in
docs/next.md ("Rulings, not to be relitigated without new evidence"):

- Channels start from BOLTs pull request 1330 with turn taking from pull
  request 867. No `commitment_signed` out of turn, no `update_fee`.
- No identity leaf. The funding tree has three leaves: P-521 with MuSig2,
  SHRINCS two-of-two, and a combined leaf that needs both.
- The commitment number is the stateful leaf index of the funding key, with
  no separate counter. A tree covers a fixed number of commitments.
- The channel state machine builds on the protofsm API of lnd pull request
  11229, as a reference only. Verification uses P and PlusCal.

The signature-mode direction, relayed in the brief for the documentation
update on 2026-12-07: a channel can rely on the ECC signature at every level
and also carry SHRINCS signatures so that it can fall back to them (the
hybrid mode), with ECC-only and PQC-only as the other two modes, matching the
three leaves of the funding tree. It is applied in docs/design.md, "Signature
modes", and in `chansig/`. The wording there is the agent's, not the owner's.

Not read from the owner and so not recorded: anything said outside the
documents named above.
