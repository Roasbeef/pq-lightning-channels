# pq-lightning-channels

A Lightning channel type for a base layer with hash-based signatures:
every output is a script tree with an elliptic-curve half for daily use
and a SHRINCS half that is signed on every update, so a channel always
holds a complete exit that needs no elliptic curve. Updates take turns, as
in `option_simplified_update`.

This is a design draft with reference code for the core channel state
machine: the update protocol's spec, a TLA+ model of it checked with TLC at
small bounds, a Go value model of one node's protocol state, a state machine
over it, the SHRINCS and commitment signature packages, and a P model. There
is no transaction or script code, no link or wallet, the base-layer proposal it
builds on has no BIP text yet, and nothing about its security is proven.

- [Overview](docs/wiki/overview.md) and the [catalog](docs/index.md) of
  every document.
- [Design draft](docs/design.md): the outputs, the keys, the signature modes,
  the turn-taking update protocol and the verification plan.
- [Turn protocol spec](docs/spec/turn-protocol.md): the rules, the
  reconnection table and the properties.
- [TLA+ model](tla/README.md), [P model](pmodel/README.md) and
  [`ledger`](ledger/doc.go); [`chanfsm`](chanfsm/README.md),
  [`pqsig`](pqsig/README.md) and [`chansig`](chansig/README.md).
- [Handoff](docs/next.md): where the work is and what comes next.

`make check` runs gofmt, vet, the Go tests and the documentation check.
`make tla` runs TLC and `make pmodel` runs the P model.

Related: [pq-sphinx](https://github.com/Roasbeef/pq-sphinx) for the onion,
pq-bolt-noise for the transport handshake, and
pq-lightning-gossip for gossip and invoice signatures.
