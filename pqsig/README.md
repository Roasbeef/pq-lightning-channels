# pqsig

The post-quantum half of `commitment_signed`: SHRINCS signatures over a
32-byte digest, where leaf n of a node's `pq_funding_key` signs commitment
number n and there is no separate counter. The package comment in `pqsig.go`
is the contract; this page records what was measured.

The SHRINCS implementation is btcd pull request 2707 (module
`github.com/btcsuite/btcd/shrincs`) at its head `9cb41d9b5878`, which includes
the typed tree layouts, the optimization pass and the keys with one path
disabled (pull requests 40, 41 and 42 in the author's fork, merged into the
pull request's branch). The commit does not resolve through the base
repository, so `go.mod` replaces the module with the fork,
`github.com/Roasbeef/btcd/shrincs`, at `9cb41d9b5878`. Drop the `replace` once
pull request 2707 merges. The measurements below were taken at `8434cb598be7`,
before the optimization pass, and were not repeated.

## How a height selects a leaf

In a balanced tree of depth d the library maps state counter c to leaf index
c at height 255 - d (`Tree.Leaf`), so passing the height as the
counter makes leaf n sign commitment n. A stateful signature spells out its
leaf: a height byte (255 - d), a 16-byte R, then ceil(d/8) index bytes in
big-endian. `Verify` reads those two fields and requires depth and index to
equal the expected depth and the commitment's height before the library
checks the signature. The leaf index is also hashed into the signed digest,
so a signature cannot be relabelled to another leaf. The public key does not
carry the tree depth, so the verifier supplies it (it is a channel parameter).
This is the receiver-side leaf check that `docs/spec/01-turn-protocol.md`
section 11 leaves open, in the form the encoding allows: exact equality of
depth and index, no more.

The stateful path draws no randomness, and the stateless path is
deterministic unless the caller supplies auxiliary randomness, which this
package never does. A retransmission can therefore be re-signed to the same
bytes, which the tests check. With the node cache a re-signature is cheap
unless it is the first in its bottom subtree; whether to store the signature
instead is left to the caller.

## Closing leaves

`closing.go` adds a second layout, which the spec has not adopted (issue 37):
the commitment leaves as a balanced tree of depth d under the root's left
child, and a few closing leaves on an unbalanced chain under its right child.
`GenerateKeyWithClosing` makes such a key, `SignClosing` signs with closing
leaf i, and `VerifyWithClosing` and `VerifyClosing` check a commitment and a
closing signature against the exact leaf the layout gives each. `Sign` is
unchanged, since the commitment leaves come first in the state counter order.
At depth 20 with 8 closing leaves a commitment signature is 870 bytes and the
first closing signature 564, against 854 for both in the balanced tree
(`TestClosingSizes`). The record of which closing leaf signed which message
is the caller's, as for every leaf. The
[closing leaves page](../docs/wiki/concepts/closing-leaves.md) has the sizes
and what is undecided.

## Measurements

Every key is generated with the SHRINCS node cache (`shrincs.WithNodeCache`,
in the commit of btcd pull request 2707 that `go.mod` now names). The cache
holds public tree nodes only, never secret key material, and it does not change
a signature: a cached and an uncached key sign the same bytes. It keeps the top
of the tree and the one 1,024-leaf bottom subtree that holds the leaf in use,
so a signature reads its authentication path from memory. The first signature
in each new bottom subtree rebuilds that subtree, which costs the same as one
uncached signature in a 1,024-leaf tree. `MaxDepth` is 30, the deepest tree the
cache holds; a deeper tree could not be generated in practice either.

Measured with

```text
go test ./pqsig -run xxx -bench 'KeyGen|BenchmarkSign$|BenchmarkVerify$' -benchtime 20x -count=1
```

on an Apple M4 Max (16 cores, arm64, darwin), Go 1.27.3, one run with other work
running, so treat the figures as an order of magnitude. Signing uses the last
leaf. The "before" columns are the same benchmark without the cache, from the
earlier run of `go test ./pqsig -run xxx -bench . -benchtime 20x -count=1` on
the same machine. Signature size is the formula checked by `TestSignatureSize`,
which the test confirms for each listed depth up to 12.

| depth | leaves | signature (bytes) | sign, before | sign, cached | verify | key generation, before | key generation, cached |
|------:|-------:|------------------:|-------------:|-------------:|-------:|-----------------------:|-----------------------:|
| 4 | 16 | 596 | 0.44 ms | 27 us | 18 us | 17 ms | 25 ms |
| 8 | 256 | 660 | 7.1 ms | 27 us | 19 us | 25 ms | 35 ms |
| 10 | 1024 | 693 | 28 ms | 25 us | 17 us | 48 ms | 63 ms |
| 12 | 4096 | 725 | 127 ms | 1.8 ms | 18 us | 140 ms | 67 ms |

The depth 12 cached figure is the mean of 20 signatures at the last leaf, and
the first of them rebuilt the bottom subtree; the other 19 read the cache. In
the `shrincs` module itself, on the same machine, one run each, signing at
consecutive counters at depth 12 took 202 ms uncached and 86 us cached, and 89
us cached at depth 16. Verification is about 17 to 19 us here against 14 to 16
us before; the two runs were not made under the same load, and verification
does not use the cache. Key generation at depths 4 to 10 is slower in this run
than before and at depth 12 faster; with one run each and other work running,
no difference in key generation is claimed.

At depth 20 the `shrincs` module measured, with the cache, key generation in
8.36 s, a first signature in 96 ms (taken before a later change that keeps
subtree zero, and not re-measured), a mean of 104 us over the first 4,096
counters, a worst later signature of 52 ms (the rebuild at a new bottom
subtree), and an 854-byte signature. Without the cache, an earlier single run
through this package measured key generation in 48.0 s, signing in 55.2 s and
verification in 95 us. So at depth 20 a node signs in microseconds except at
a bottom-subtree boundary, which comes once every 1,024 commitments and costs
tens of milliseconds, and it spends several seconds generating the key. A
stateless signature is 5777 bytes; it took 94 ms to sign and 94 us to verify,
independent of depth, and the cache does not apply to it.

## Tests

The tests use depth 4 (16 leaves) except the round trip (depths 1, 4, 8, 9),
the mapping test (depth 9) and the size test (up to depth 12), which cover
one-byte and two-byte leaf indexes. The package's tests take about 5 seconds
under `-race`.
