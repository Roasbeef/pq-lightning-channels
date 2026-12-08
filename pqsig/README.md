# pqsig

The post-quantum half of `commitment_signed`: SHRINCS signatures over a
32-byte digest, where leaf n of a node's `pq_funding_key` signs commitment
number n and there is no separate counter. The package comment in `pqsig.go`
is the contract; this page records what was measured.

The SHRINCS implementation is btcd pull request 2707 (module
`github.com/btcsuite/btcd/shrincs`, head commit `fb1633bf72b1`). The commit
does not resolve through the base repository, so `go.mod` replaces the module
with the author's fork, `github.com/Roasbeef/btcd/shrincs`, at the same
commit. Drop the `replace` once the pull request merges.

## How a height selects a leaf

In a balanced tree of depth d the library maps state counter c to leaf index
c at height 255 - d (`Structure.leafSelect`), so passing the height as the
counter makes leaf n sign commitment n. A stateful signature spells out its
leaf: a height byte (255 - d), a 16-byte R, then ceil(d/8) index bytes in
big-endian. `Verify` reads those two fields and requires depth and index to
equal the expected depth and the commitment's height before the library
checks the signature. The leaf index is also hashed into the signed digest,
so a signature cannot be relabelled to another leaf. The public key does not
carry the tree depth, so the verifier supplies it (it is a channel parameter).
This is the receiver-side leaf check that `docs/spec/turn-protocol.md`
section 11 leaves open, in the form the encoding allows: exact equality of
depth and index, no more.

The stateful path draws no randomness, and the stateless path is
deterministic unless the caller supplies auxiliary randomness, which this
package never does. A retransmission can therefore be re-signed to the same
bytes, which the tests check. Storing the signature is still cheaper than
re-signing at depth 20.

## Measurements

Measured with

```text
go test ./pqsig -run xxx -bench . -benchtime 20x -count=1
```

on an Apple M4 Max (16 cores, arm64, darwin), Go 1.27.3, one run, so treat
the figures as an order of magnitude. Signing uses the last leaf. Signature
size is the formula checked by `TestSignatureSize`, which the test confirms
for each listed depth up to 12.

| depth | leaves | signature (bytes) | sign | verify | key generation |
|------:|-------:|------------------:|-----:|-------:|---------------:|
| 4 | 16 | 596 | 0.44 ms | 14 us | 17 ms |
| 8 | 256 | 660 | 7.1 ms | 14 us | 25 ms |
| 10 | 1024 | 693 | 28 ms | 15 us | 48 ms |
| 12 | 4096 | 725 | 127 ms | 16 us | 140 ms |

A stateless signature is 5777 bytes; it took 94 ms to sign and 94 us to
verify, independent of depth.

Sign and key generation grow about fourfold per two levels here. Depth 20 was
not run. Extending the trend, signing at depth 20 would take on the order of
30 seconds (127 ms times 256), and the stateful signature would be 854 bytes
by the size formula. Both are extrapolations. Signing recomputes the whole
tree on every call, so a production signer at depth 20 needs a cached tree
that this package does not provide.

## Tests

The tests use depth 4 (16 leaves) except the round trip (depths 1, 4, 8, 9),
the mapping test (depth 9) and the size test (up to depth 12), which cover
one-byte and two-byte leaf indexes. The package's tests take about 5 seconds
under `-race`.
