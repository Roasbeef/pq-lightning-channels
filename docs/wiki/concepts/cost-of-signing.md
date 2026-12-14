---
title: The cost of signing
type: concept
updated: 2026-12-14
sources: [pqsig/README.md, chansig/README.md, docs/design.md]
---

# The cost of signing

Each node signs once per update with `pq_funding_key`, so signing time is part
of the latency of every [turn](turn-taking.md). The design draft recommended
stateful signing but said signing time on real hardware had not been measured.
These are the measurements so far. Each is one run on one machine, so treat
them as orders of magnitude, and none says anything about security.

**Depths 4 to 12, before and after the node cache.** `go test ./pqsig -run xxx
-bench . -benchtime 20x -count=1` on an Apple M4 Max (16 cores, arm64, darwin),
Go 1.27.3, signing with the last leaf, gave the "before" signing and key
generation columns. The cached columns are from `go test ./pqsig -run xxx
-bench 'KeyGen|BenchmarkSign$|BenchmarkVerify$' -benchtime 20x -count=1` on the
same machine, one run with other work running. Copied from
[`pqsig/README.md`](../../../pqsig/README.md):

| depth | leaves | signature (bytes) | sign, before | sign, cached | verify | key generation, before | key generation, cached |
|------:|-------:|------------------:|-------------:|-------------:|-------:|-----------------------:|-----------------------:|
| 4 | 16 | 596 | 0.44 ms | 27 us | 18 us | 17 ms | 25 ms |
| 8 | 256 | 660 | 7.1 ms | 27 us | 19 us | 25 ms | 35 ms |
| 10 | 1024 | 693 | 28 ms | 25 us | 17 us | 48 ms | 63 ms |
| 12 | 4096 | 725 | 127 ms | 1.8 ms | 18 us | 140 ms | 67 ms |

The depth 12 cached figure is the mean of 20 signatures at the last leaf, the
first of which rebuilt the bottom subtree. Key generation differences between
the two runs are not claimed, since each is one run under different load.

**The node cache.** Stateful signing used to recompute the whole tree on every
signature, so cost grew about fourfold per two levels. The cache, in the
commit of btcd pull request 2707 that `go.mod` names, keeps the top of the tree
and the one 1,024-leaf bottom subtree that holds the leaf in use. It holds
public nodes only and does not change a signature. The first signature in each
new bottom subtree rebuilds that subtree; every other one reads its path from
memory. This is the first option of the issue that
[open questions](../open-questions.md) tracks as issue 4, done in that pull
request. `MaxDepth` in `pqsig` is now 30, the deepest tree the cache holds.

**Depth 20.** Measured in the `shrincs` module on the same machine, one run
each, with the cache: key generation 8.36 s; a first signature of 96 ms (taken
before a later change that keeps subtree zero, not re-measured); a mean of 104
us over the first 4,096 counters; a worst later signature of 52 ms, at a new
bottom subtree; 854 bytes. Without the cache, an earlier single run through
`pqsig` gave key generation 48.0 s, signing 55.2 s and verification 95 us. The
`pqsig` README used to extrapolate about 30 s for the uncached signature, which
was low; the extrapolation is gone from it. Depth 20, the size the design draft
proposes for the funding key, is therefore usable for signing, and what is left
open is what a node does at a bottom-subtree boundary (tens of milliseconds
once per 1,024 commitments) and how long it takes to generate a key.

**Stateless.** A stateless signature is 5,777 bytes; at the depths above it took
94 ms to sign and 94 us to verify, whatever the depth (same README). The
design's 1,707,229 compressions per stateless signature is from the SHRINCS
specification, not measured here.

**The P-521 half.** `chansig` adds two P-521 MuSig2 partial signatures, one
for each funding leaf. In one run recorded in
[`chansig/README.md`](../../../chansig/README.md), on an Apple M4 Max at a
depth-4 tree, signing all three took about 6 ms and verifying about 12 ms,
almost all of it P-521 arithmetic, against 0.15 ms and 0.11 ms for the
single-signer secp256k1 stand-in it replaced. See
[signature modes](signature-modes.md). A turn's latency with real signatures has
not been measured, and depths past 12 are in the repository's benchmarks only
through the `shrincs` module's own runs quoted above.
