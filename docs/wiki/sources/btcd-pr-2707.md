---
title: "Source: btcd pull request 2707, SHRINCS in Go"
type: source
updated: 2026-12-07
sources: [docs/raw/2026-12-07-btcd-pr-2707-shrincs.md, pqsig/README.md, go.mod]
---

# Source: btcd pull request 2707, SHRINCS in Go

The only SHRINCS implementation the Go code uses, as module
`github.com/btcsuite/btcd/shrincs` at the pull request's head `9cb41d9b5878`, which includes pull requests 40, 41 and 42 of the author's fork: typed tree layouts, an optimization pass, and keys with one path disabled (the raw pointer still names the earlier `fb1633bf72b1`, before the node cache). The commit
does not resolve through the base repository, so `go.mod` replaces the module
with the author's fork at the same commit, to be dropped when the pull request
merges.

What matters here is how it maps a counter to a leaf. In a balanced tree of
depth d the library maps state counter c to leaf index c at height 255 - d, so
passing a commitment's height as the counter makes leaf n sign commitment n
([the commitment number is the leaf](../concepts/commitment-number-is-leaf.md)).
A stateful signature spells out its leaf, and the stateful path draws no
randomness. The first version recomputed the authentication path on every
signature; the commit now used adds an optional node cache that `pqsig` turns on
([cost of signing](../concepts/cost-of-signing.md)). The
[pqsig page](../implementation/pqsig.md) says how the package uses it.
