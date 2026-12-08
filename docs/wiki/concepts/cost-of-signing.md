---
title: The cost of signing
type: concept
updated: 2026-12-07
sources: [pqsig/README.md, chansig/README.md, docs/design.md]
---

# The cost of signing

Each node signs once per update with `pq_funding_key`, so signing time is part
of the latency of every [turn](turn-taking.md). The design draft recommended
stateful signing but said signing time on real hardware had not been measured.
These are the measurements so far. Each is one run on one machine, so treat
them as orders of magnitude, and none says anything about security.

**Depths 4 to 12.** `go test ./pqsig -run xxx -bench . -benchtime 20x -count=1`
on an Apple M4 Max (16 cores, arm64, darwin), Go 1.27.3, one run, signing with
the last leaf. Copied from [`pqsig/README.md`](../../../pqsig/README.md):

| depth | leaves | signature (bytes) | sign | verify | key generation |
|------:|-------:|------------------:|-----:|-------:|---------------:|
| 4 | 16 | 596 | 0.44 ms | 14 us | 17 ms |
| 8 | 256 | 660 | 7.1 ms | 14 us | 25 ms |
| 10 | 1024 | 693 | 28 ms | 15 us | 48 ms |
| 12 | 4096 | 725 | 127 ms | 16 us | 140 ms |

**Depth 20.** A separate single run, reported to the agent that wrote this
page and not recorded in a repository file, measured key generation at 48.0 s,
one signature at 55.2 s (854 bytes) and verification at 95 microseconds. The
machine and command were not recorded with it. The 854 bytes is the size the
design draft gives for a depth-20 stateful signature, about 855.

Signing time grows about fourfold per two levels, and the implementation
recomputes the whole tree on every signature. So depth 20, the size the design
draft proposes for the funding key, is not usable until the tree nodes are
cached, in the library or in a wrapper; the cost of that is what a node must
then store and protect. The measured 55.2 s is above the roughly 30 s that
`pqsig/README.md` extrapolated (127 ms times 256), so that extrapolation was low
by almost a factor of two, and the README is not updated here. The
[open question](../open-questions.md) is tracked in issue 4.

**Stateless.** A stateless signature is 5,777 bytes; at the depths above it took
94 ms to sign and 94 us to verify, whatever the depth (same README). The
design's 1,707,229 compressions per stateless signature is from the SHRINCS
specification, not measured here.

**Modes.** `chansig` adds the ECC half. In [`chansig/README.md`](../../../chansig/README.md),
ECC signs in 0.15 ms and verifies in 0.11 ms, and a Hybrid signature at depth
10 is 761 bytes and signs in 30 ms, dominated by SHRINCS. See
[signature modes](signature-modes.md). A turn's latency with real signatures has
not been measured, and depths past 12 are not in the repository's benchmarks.
