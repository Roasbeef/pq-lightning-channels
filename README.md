# pq-lightning-channels

A Lightning channel type for a base layer with hash-based signatures:
every output is a script tree with an elliptic-curve half for daily use
and a SHRINCS half that is signed on every update, so a channel always
holds a complete exit that needs no elliptic curve. Updates take turns, as
in `option_simplified_update`.

This is a design draft with a first stage of reference code: the update
protocol's spec, a TLA+ model of it checked with TLC at small bounds, and a
Go value model of one node's protocol state. There is no transaction,
script or signature code, the base-layer proposal it builds on has no BIP
text yet, and nothing about its security is proven.

- [Design draft](docs/design.md): the outputs, the keys, the turn-taking
  update protocol and the verification plan.
- [Turn protocol spec](docs/spec/turn-protocol.md): the rules, the
  reconnection table and the properties.
- [TLA+ model](tla/README.md) and [`ledger`](ledger/doc.go).
- [Handoff](docs/next.md): where the work is and what comes next.

`make check` runs gofmt, vet and the Go tests. `make tla` runs TLC.

Related: [pq-sphinx](https://github.com/Roasbeef/pq-sphinx) for the onion,
pq-bolt-noise for the transport handshake, and
pq-lightning-gossip for gossip and invoice signatures.
