---
title: "Source: the SHRINCS specification"
type: source
updated: 2026-12-07
sources: [docs/raw/2026-12-07-shrincs-spec.md, docs/design.md]
---

# Source: the SHRINCS specification

A hash-based signature scheme with a 48-byte public key and two ways to sign.
A stateful signature is 548 to 4,619 bytes and needs a leaf index that never
repeats; a stateless signature is 5,777 bytes and needs no state. A verifier
accepts either. The design draft reads three consequences from it: no
aggregation (two parties means two signatures), no key derivation by tweak
(so the per-commitment key derivation of today's channels does not carry over)
and large signatures with slow stateless signing (1,707,229 compressions on
average).

Only the overview, performance, rationale and parameters were read; the
algorithms and the state-management section were not, which limits two open
questions: whether a per-commitment HTLC key may reuse one stateless component,
and what exactly the leaf index in a stateful signature encodes. The Go code
does not read this document; it uses
[the btcd implementation](btcd-pr-2707.md). The [raw record](../../raw/2026-12-07-shrincs-spec.md)
lists the pinned commit and the numbers taken from it.
