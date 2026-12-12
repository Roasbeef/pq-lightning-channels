# Owner rulings of 2026-12-11

Not verbatim. The owner made these rulings after reading the first draft of
docs/spec/channel.md, and they reached this repository through the brief given
to the agent that revised the documents. The repository holds no transcript.
This file records the rulings as the brief stated them and points at where
each is applied. The wording is the agent's.

- No pure SHRINCS leaf anywhere. Every output's tree has ECC leaves and hybrid
  leaves, and a hybrid leaf requires, for each signer, a P-521 signature and a
  SHRINCS signature. Reason given: a hybrid leaf is secure if either scheme
  is, so a pure SHRINCS leaf beside it only lowers the bar, and a hybrid leaf
  beside a pure SHRINCS leaf is never the rational spend.
- The funding tree has two leaves, the MuSig2 leaf and the hybrid leaf, both
  at depth 1. This replaces the three-leaf tree of 2026-12-07.
- Both sets of signatures are exchanged on every update. The nodes expect to
  publish only the ECC-leaf signatures, and publish the hybrid ones if they
  must.
- Only pure ECC leaves are expected to be disabled. The design assumes a
  hybrid signature in a PQC leaf stays valid afterwards, so the channel then
  stops exchanging ECC-leaf signatures and keeps the hybrid ones.
- The top R leaves of each `pq_funding_key` are a reserve for signatures with
  no commitment number: closing transactions and a node's own commitment at
  broadcast. Commitment numbers stop at 2^d - R. R is provisional at 1,024. A
  cap on closing signatures per close is needed, and its value is open.
- Past the last usable leaf a channel may either splice to fresh funding keys
  or sign statelessly. Both are allowed.
- A node that has lost its counter signs statelessly with its own keys and
  bears the cost. The peer's signatures stay stateful.

With the rulings the owner directed that five gaps of the spec draft be closed
with provisional rules: the derivation of `pq_htlc_key`, the key that signs
the remote node's direct HTLC spends, the owner's own SHRINCS key in a two-key
HTLC leaf, where the revocation hash travels, and which leaf signs a node's
own commitment and a closing transaction. A nonce pushed into each script to
vary the leaves per commitment was considered and not adopted.

Applied in docs/design.md and docs/spec/channel.md on 2026-12-11, and in the
wiki pages that describe them. Not applied to the Go code: `chansig` still has
the three modes of 2026-12-07, and `pqsig` has no reserve.

Not read from the owner and so not recorded: anything said outside that brief.
