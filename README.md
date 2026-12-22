# pq-lightning-channels

A Lightning channel type for a base layer with hash-based signatures. Every
output is a script tree with an elliptic-curve half for daily use and a
SHRINCS half that is signed on every update, so a channel always holds a
complete exit that needs no elliptic curve. Updates take turns, as in
`option_simplified_update`, which is what makes stateful signing safe.

This is a design draft with reference code for the core channel state
machine, not a channel implementation. There is no transaction or script
code, no link, switch or wallet, and no forwarding. The base-layer proposal
it builds on has no BIP text yet, so every script in the design is an
assumption about what that proposal will allow. The ECC half of the
signature is a stand-in (secp256k1 Schnorr where the design has P-521). The
wire format is a draft, and nothing about its security is proven. Don't route
real payments with it.

## Why

A BOLT 3 commitment transaction spends a 2-of-2 funding output and pays to
keys that are tweaked per commitment: `to_local`, the HTLC outputs and the
revocation path are all built on elliptic-curve keys. An attacker with a
quantum computer can forge those signatures and take the funds. The
base-layer proposal in [Delving 3338](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338)
answers with a new output type that commits to a Merkle tree of scripts and
has no key path. Its leaves are P-521 (ECC) or SHRINCS (hash-based, PQC),
and ECC leaves may later be disabled by a soft fork.

SHRINCS has no aggregation, no key tweaking and large signatures, and
Lightning's key derivation and MuSig2 funding output rely on exactly what it
lacks. So this design starts from
[BOLTs pull request 1330](https://github.com/lightning/bolts/pull/1330) (zero
fee taproot channels on version 3 transactions) and moves it onto the new
output type. Each output becomes a tree with the ECC leaves of that pull
request and a set of hybrid leaves, in which each key check is followed by a
SHRINCS key check. No leaf is spent by SHRINCS signatures alone. The hybrid
revocation leaf also checks a hash, as revocation did before revocation keys. Updates use the turn-taking
protocol of [BOLTs pull request 867](https://github.com/lightning/bolts/pull/867),
with the changes the spec makes to it.

```text
funding output:  root( ECC leaf: MuSig2 P-521 key
                     | hybrid leaf: SHA-256 of the MuSig2 key,
                       and both SHRINCS pq_funding_keys )
chansig's hybrid signature:  ecc_len (2) | ecc | pqc_len (2) | pqc
```

The funding tree has exactly two leaves (the owner's ruling of 2026-12-11,
which replaced an earlier tree with a third, SHRINCS-only leaf), so its root
follows from the four funding keys alone. [The spec](docs/spec/README.md)
has every leaf, script and message field; none of it is built. The sources are recorded in [docs/raw/](docs/raw/), and
[design.md](docs/design.md) says how much of each was read.

## Turn taking

BOLT 2 lets both nodes propose updates and sign commitments at once, so each
can hold a commitment whose inputs the other has not seen. This channel
type uses turns instead. One node holds the turn and only it proposes
updates. A turn is the holder's updates and `commitment_signed`, then the
other node's `revoke_and_ack` and `commitment_signed`, then the holder's
`revoke_and_ack`, which passes the turn. A node that wants the turn sends
`update_noop` and the holder answers `yield`.

Stateful signing needs this. A SHRINCS leaf that signs two different
messages lets anyone forge, and under BOLT 2 a reconnection can lead a node
to sign a different commitment at the same height. Under turn taking, an
unfinished turn is retransmitted exactly, so the same updates produce the
same transactions and the same signatures from the same leaf. At most one
commitment is in flight, so at most one leaf is in flight and at most one
MuSig2 nonce each way. The spec departs from pull request 867 in four
places: an out-of-turn node sends only `update_noop` and never signs, there
are no empty turns, an idle holder keeps the turn until asked, and
`channel_reestablish` carries a `turn_unfinished` field. The last is there
because BOLT 2's counters cannot tell a node that its peer's turn is
unfinished; both models refute the mutant that ignores the field. The rules
are in [the turn protocol](docs/spec/01-turn-protocol.md).

## The commitment number is the leaf index

Leaf n of a node's `pq_funding_key` signs the peer's commitment number n.
There is no separate counter to persist. A node already writes the commitment
it signs before it releases the signature (spec rule S2), so the number is
durable by the time it matters. Property P4, `NoLeafReuse`, says no
commitment number is ever signed with two different digests.

A tree does not have the 2^48 leaves of BOLT 2's commitment numbers.
`pqsig` caps the depth at 30, and the receiver checks that a signature's
depth and leaf index equal the expected depth and the commitment number. At
the last leaf the channel stalls, and the simulation test pins that
behaviour. What should happen there (a splice to fresh keys, stateless
signing, or failing the channel) is an open question.

## The commitment signature in the code

The package `chansig` makes the signatures `commitment_signed` carries for the
funding output, as spec document 3 describes them: a P-521 MuSig2 partial
signature with its nonce for each of the two funding leaves, `funding_ecc`
and `funding_hybrid`, and a SHRINCS signature of leaf *n* over the
`funding_hybrid` message. The P-521 arithmetic is
[libp521](https://github.com/Roasbeef/libp521)'s. Signing is deterministic,
including the MuSig2 signing nonce, so a retransmission is byte for byte the
original. The messages signed are stand-ins for the transaction's signature
hashes, which this repository does not build, and the code has no way yet to
leave out the `funding_ecc` signature once ECC leaves are disabled.

| Part | Bytes | Wire field |
|---|---:|---|
| `funding_ecc` partial signature and nonce | 200 | `partial_signature_with_nonce` |
| `funding_hybrid` partial signature and nonce | 200 | `hybrid_partial_signature_with_nonce` |
| SHRINCS signature, depth 4 | 596 | `pq_commitment_signature` |

One run recorded in [chansig/README.md](chansig/README.md), on an Apple M4
Max at a depth-4 tree, took about 6 ms to sign all three and 12 ms to verify
them, almost all of it P-521 arithmetic. With the node cache,
[pqsig/README.md](pqsig/README.md) measures a stateful SHRINCS signature at 25
to 27 us at depths 4 to 10 and 1.8 ms at depth 12. At depth 20 the `shrincs`
module's own run took 8.36 s for key generation and 52 ms for the worst
signature, at a bottom-subtree boundary that comes once every 1,024
commitments. A stateless signature is 5,777 bytes and took 94 ms to sign.
These are single runs on one machine, so treat them as an order of magnitude.
The design recommends stateful signing by default, and stateless after the
last leaf or a restore from a backup.

## Use

Nothing drives these packages over a network. `ledger` is a value model of
one node's protocol state, `chanfsm` is a state machine over it written with
lnd's [protofsm](https://github.com/lightningnetwork/lnd/pull/11229) API,
and `chansig` is the seam the machine calls to sign and verify. Signing and
verifying a commitment:

```go
// Each node has a P-521 funding key, a nonce seed and a pq_funding_key.
newKeys := func() chansig.NodeKeys {
	var k chansig.NodeKeys
	priv, _ := p521.NewPrivateKey(rand.Reader)
	copy(k.FundingKey[:], priv.Serialize())
	rand.Read(k.NonceSeed[:])
	seed := make([]byte, pqsig.SeedSize)
	rand.Read(seed)
	k.PQFundingKey, _ = pqsig.GenerateKey(seed, 4) // 16 leaves
	return k
}
peerOf := func(k chansig.NodeKeys) chansig.PeerKeys {
	priv, _ := p521.ParsePrivateKey(k.FundingKey[:])
	return chansig.PeerKeys{
		FundingKey:   [67]byte(priv.PubKey().SerializeCompressed()),
		PQFundingKey: k.PQFundingKey.PublicKey(),
		Depth:        k.PQFundingKey.Depth(),
	}
}
a, b := newKeys(), newKeys()
alice, _ := chansig.New(a, peerOf(b))
bob, _ := chansig.New(b, peerOf(a))

msgs := chansig.Messages{
	FundingECC:    sha256.Sum256([]byte("sighash for funding_ecc")),
	FundingHybrid: sha256.Sum256([]byte("sighash for funding_hybrid")),
}

// Alice signs Bob's commitment 7, with Bob's verification nonces for it.
sig, _ := alice.Sign(7, msgs, bob.VerificationNonces(7))
err := bob.Verify(7, msgs, sig) // nil; height 8 would fail
```

This example was compiled and run as a test on 2026-12-14, and its flat
encoding (`sig.Bytes()`) was 996 bytes. For the machine, `chanfsm.New` and `chanfsm.Restart` build one,
and a driver applies events and carries out the effects in order, persisting
before it sends; see [chanfsm/README.md](chanfsm/README.md).

## Formal Verification & Testing

[The formal README](docs/formal/README.md) is the page to start from: it maps
every checked layer, from the prose spec to the Go code, says how each is tied
to its neighbours, lists the headline results with their hypotheses and what
none of them covers, and gives the commands that check each one. This section
is a summary.

`make check` passes on this tree. Statement coverage in that run was
`chanfsm` 97.6%, `chansig` 95.7%, `ledger` 96.7% and `pqsig` 95.5% (the run of 2026-12-12 recorded in [docs/next.md](docs/next.md)); after `chansig` moved to P-521 on 2026-12-14, a run of `make check` reported `chansig` 98.3%. The `ledger` package has a property harness and a
determinism test, and a mutation pass of 50 mutants of which 49 were caught,
which was run before the latest rulings and not rerun. The `chansig` README
records that each rejecting check was removed in turn and a test failed. The `chanfsm` tests enforce a 126-entry transition
table and step through the spec's three figures and every row of the
reconnection table. A deterministic simulation drives two machines with real
P-521 and SHRINCS keys, with crashes at every write, failed writes and two
byzantine events, and checks the ledger's invariants after every step. One
recorded run of 100 seeds had 95 failed writes and took 76 of the 126 table
entries.

The model checking figures below are copied from the runs of 2026-12-12 that
[tla/README.md](tla/README.md) and [pmodel/README.md](pmodel/README.md)
quote, made after each entry gained a lock kind.

| Check | Result as recorded |
|---|---|
| TLC, `Safety.cfg` (2 HTLC ids, hash locks only, 1 fault) | 16,515,010 distinct states, no error |
| TLC, `Faults.cfg` (1 id, both lock kinds, 6 faults, 1 corruption) | 326,977 distinct states, no error |
| TLC, `Liveness.cfg` (1 id, both lock kinds, 3 faults, 1 corruption) | 162,724 distinct states, no error |
| TLC, the witness and six mutants | each refuted with the violation its configuration names |
| P model, three honest cases | 0 bugs in 2,000 schedules each |
| P model, six mutant profiles | each fired its monitor |
| Replay of recorded P traces into `chanfsm` | 4220 lines, 2109 inputs, 54 completed turns, no divergence |

The TLA+ run is a bounded exhaustive check of a small instance, and the P
model is randomised scheduling with monitors. Both are evidence about the
rules, not proofs.

The Lean models in [docs/formal/lean](docs/formal/lean/README.md) are run by
`make lean`, which is not part of `make check`. They hold two models of the
leaf-reuse rule, with a theorem over every trace and a mutant that breaks
each, and a hand-written model of the ledger with invariants proved for every
state one node can reach (`wf_reachable`, `no_settle_and_fail`,
`ledger_no_leaf_reuse`). The ledger model agreed with 2137 recorded calls of
the Go ledger. These are machine-checked theorems about models written by
hand, for one node, with no hashing and no signature scheme; they are not a
proof about the Go code or the security of the channel type. They show that
`pqsig.Signer` holds no state, so persist-before-sign is enforced by no
production code
([issue 26](https://github.com/Roasbeef/pq-lightning-channels/issues/26)).
The theorems that balances stay non-negative under BOLT 2's bound on offers
and that the total is conserved are about the model. The Go ledger applies
the same bound, and the recorded calls tie it to the model, balances
included; that is evidence on those calls, not a proof about the code.

The Lean package in [docs/formal/chain](docs/formal/chain/README.md) is run by
`make chain`, which is not part of `make check` either. It is built on
[btclean](https://github.com/Roasbeef/btclean), a Lean model of Bitcoin that
includes a model of the base-layer proposal. It states the message fields as
codecs with round-trip laws, every output tree with a theorem that lists the
spends the model's rule accepts, every transaction as a function, what an
accepted spend of each output contains, and the channel's life as a state
machine over those transactions and the ledger model. These are theorems about
what a model of a proposed rule accepts. They assume nothing about who can make
a signature, and they model no chain, no network and no key derivation, so none
of them is a statement about the channel type's security.

`make goose`, outside `make check` and `make chain`, proves Go triples
about Goose's translation of the Go source in the same Lean package: the
`pqwire` decoders `ReadBigSize`, `ReadRecord` and `DecodeStream` return what
the Lean decoders return, and `pqscript`'s `taggedHash`, `TapBranchHash` and
`Tree.Root` return btclean's hashes and balanced-tree root, under named
hypotheses for `fmt.Errorf`, `sha256.Sum256` and `Tree.LeafHash`. The
encoders, the leaf scripts and `pqtx` are tied to Lean only by the vectors
([The Go code](docs/formal/chain/README.md#the-go-code)).

What this does not give you:

- No security proof and no independent implementation of the spec. The
  first stage (spec, TLA+ model, ledger) has had no independent review. One
  review of the state machine, simulation and signature packages found a gap
  in the driver contract, which the code now closes
  ([issue 23](https://github.com/Roasbeef/pq-lightning-channels/issues/23)).
- No funding flow, link or wallet code in Go. The scripts and transactions
  are stated in Lean against a model of the base-layer proposal, and the Go
  packages `pqscript` and `pqtx` build them and are tested against vectors
  the Lean package computes. Neither has been run against any base-layer
  implementation, since none exists.
- The ECC half is two MuSig2 partial signatures on P-521, through libp521's
  draft, over messages that are stand-ins for the signature hashes. The
  nonce flow is stated in Lean for one node (`PqChain.Ecc.MuSig`), and is
  not model checked.
- No forwarding (P9), no data loss recovery, no rule for the end of the
  tree, and `chanfsm` does not persist the `Failed` state. The spec has two
  reconnection gaps recorded as open points.
- The `shrincs` library is an unmerged pull request, [btcd 2707](https://github.com/btcsuite/btcd/pull/2707),
  pinned through a fork in `go.mod`, and `protofsm` is lnd's unmerged
  pull request 11229.

[The open-questions page](docs/wiki/open-questions.md) lists everything
undecided. The open questions are tracked as GitHub issues in this
repository.

## Documents

- [Handoff](docs/next.md): where the work stands, the rulings made, and what
  to do next. [The stack handoff](docs/stack-handoff.md) covers all four
  repositories.
- [The formal README](docs/formal/README.md): what is specified, what a
  machine checks, how to read it in fifteen minutes and how to check it.
- [Design draft](docs/design.md): the outputs, the keys, the signature modes,
  the update protocol and the verification plan.
- [The spec](docs/spec/README.md): four BOLT-style documents (the turn
  protocol; funding and messages; transactions and scripts; PTLCs) and two
  appendices, with a table from each formal artifact to the rules it covers.
  [The turn protocol](docs/spec/01-turn-protocol.md) maps each rule to the
  TLA+ model, the P model and the ledger.
- [Wiki overview](docs/wiki/overview.md) and the [index](docs/index.md) of
  every document, and the [log](docs/log.md) of changes.

## Layout

```text
ledger/      Package ledger: the value model of one node's protocol state.
chanfsm/     Package chanfsm: the state machine over the ledger.
pqsig/       Package pqsig: the SHRINCS half of commitment_signed.
chansig/     Package chansig: the funding-output signatures of commitment_signed.
tla/         The PlusCal/TLA+ model of the turn protocol, and its TLC runs.
pmodel/      The P model of the turn protocol, with recorded traces.
docs/formal/       README.md, the entry page for everything machine checked.
docs/formal/lean/  The Lean models of the leaf-reuse rule and the ledger.
docs/formal/chain/ The Lean package on btclean: codecs, trees, transactions,
                   properties and the channel's state machine.
scripts/     doc_check.sh, the documentation check.
docs/        Design, spec, handoffs, the wiki and the raw source pointers.
```

## Checks

```sh
make check    # gofmt, vet, race tests with coverage, doc check; 99 seconds on one run
make tla      # TLC on every configuration; needs Java 11 or newer and tla2tools.jar
make pmodel   # the P model; needs P 3.0.4 and a .NET SDK, about ten minutes
make lean     # the Lean models and their check against the Go ledger; needs elan
make chain    # the Lean package on btclean; needs elan, fetches btclean and mathlib
```

## Siblings

The other repositories in this stack are
[pq-sphinx](https://github.com/Roasbeef/pq-sphinx) for onion routing,
[pq-bolt-noise](https://github.com/Roasbeef/pq-bolt-noise) for the transport
handshake and [pq-lightning-gossip](https://github.com/Roasbeef/pq-lightning-gossip)
for gossip and invoice signatures. This repository is the channel state
machine. The gossip repository specifies how the funding keys sign the
channel announcement over the revealed hybrid leaf, which holds the hash of
the MuSig2 key and not the key.

## License

MIT. See [LICENSE](LICENSE).
