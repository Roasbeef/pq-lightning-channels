---
title: "Source: five related BOLTs pull requests"
type: source
updated: 2026-12-07
sources: [docs/raw/2026-12-07-bolts-prs-related.md, docs/design.md]
---

# Source: five related BOLTs pull requests

Pull requests 1228 (zero-fee commitments, merged 2026-05-04), 995 (simple
taproot channels, merged 2026-05-04), 1340 (upgrade the channel type when
splicing, open), 1324 (TLVs for splicing taproot channels, open) and 1371
(gossip version 2, open). Each was summarized by a research pass and not
checked against its diff; the [raw record](../../raw/2026-12-07-bolts-prs-related.md)
says so.

They matter in three places in the design draft. Pull request 1340 is the
migration path: a splice that names a new channel type in `splice_init`
replaces the funding output, so it can move an existing channel onto this type
and renew a funding key whose tree has run out (an unresolved point, see
[open questions](../open-questions.md)). Pull request 1324's nonce fields are
needed for the ECC half as they are. Pull request 1371's `merkle_root_hash` is
the model for the channel announcement, which reveals the hybrid leaf and the
hash of the ECC leaf; the proof itself is specified in pq-lightning-gossip.
