---
title: "Source: BOLTs pull request 1330"
type: source
updated: 2026-12-07
sources: [docs/raw/2026-12-07-bolts-pr-1330-zero-fee-taproot.md, docs/design.md, docs/stack-handoff.md]
---

# Source: BOLTs pull request 1330

Zero-fee taproot channels on version 3 transactions (features 82 and 83),
open when the design draft was written. The owner's ruling is that channels
start from it. The record of reading is thin: it was
[summarized by a research pass](../../raw/2026-12-07-bolts-pr-1330-zero-fee-taproot.md)
and not checked against the diff a second time.

The design draft takes from it, unchanged: zero-fee version 3 commitment and
HTLC transactions, one shared pay-to-anchor output capped at 240 satoshis, no
`update_fee`, the remote's HTLC signatures under
`SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`, no one-block delay on `to_remote`, and
two plain signatures on second-level HTLC transactions. It changes what a base
layer with no key path forces: the revocation key and the `to_remote` key
path become leaves, and the MuSig2 funding key moves into a leaf (see the
[funding tree](../concepts/funding-tree.md)). It also cites the pull
request's `max_accepted_htlcs` of 114, which is why the HTLC count is an open
question ([open questions](../open-questions.md)).
