---
title: Verification layers
type: concept
updated: 2026-12-15
sources: [docs/formal/README.md, docs/formal/vcvio/README.md, docs/formal/lean/README.md, docs/formal/chain/README.md, docs/design.md, docs/next.md, tla/README.md, pmodel/README.md, chanfsm/README.md, chanfsm/dst_test.go, chanfsm/pmodel_bridge_test.go]
---

# Verification layers

Several independent checks cover the same rules, and each rule has an
identifier (G, U, C, R, N, S, E) so that every layer can be tied back to the
[turn protocol](../../spec/01-turn-protocol.md), whose rule map and properties table name each layer's definitions; the [spec README](../../spec/README.md) maps every formal artifact to the rules it covers. Every one checks a bounded instance or
random runs, except the Lean models, whose theorems are machine checked but are about hand-written models, of one node or, in the Lean package's `PqChain.Pair`, of two nodes joined by a network, not about the Go code or the design's security, and the Goose proofs, which are about the Go code: Go triples over Goose's translation of a few functions of `pqwire`, `pqscript` and `ledger`, under named hypotheses. None is a proof of the channel type's security, and the spec says so.

| Layer | Checks | What it can show | State |
|---|---|---|---|
| [TLA+ model](../implementation/tla.md) | every behaviour of a small instance, P1 to P8, six mutants and a witness | no violation within the bounds; liveness under fairness | done, rerun by `make tla` |
| [Ledger](../implementation/ledger.md) harness | random workloads with cuts, crashes and corrupted signatures, the same invariants under the same names | long runs of one node's rules | done, in `make check` |
| [State machine](../implementation/chanfsm.md) tests | every listed transition is taken, an unlisted one fails, every sync plan occurs, honest runs never fail | the machine adds no rule of its own | done, in `make check` |
| [P model](../implementation/pmodel.md) | random schedules with a crash between persist and send, a monitor per property, a profile per TLA+ mutant | the same rules with more faults and longer histories | done, rerun by `make pmodel` |
| Deterministic simulation test | both state machines with real signatures under a seeded scheduler, a crash before a write, between a write and its send and mid-send, two byzantine events | the ledger's invariants through the machine | done, in `make check` |
| Replay bridge | recorded P traces fed into the Go machine | that the model and the code agree | done, in `make check` |
| [Lean models](../../formal/lean/README.md) | machine-checked theorems over every trace of two models of the leaf-reuse rule and over every state one node's ledger model reaches, and a check of that model against 2137 recorded calls of the Go ledger | the invariants for one node without a bound on the length of a run; that the transcription matches the Go code on the recorded calls | done, rerun by `make lean`, not in `make check` |
| [Lean package on btclean](../../formal/chain/README.md) | machine-checked theorems about the message codecs, the output trees, the transactions, what an accepted spend contains and a state machine of the channel's life, against a model of the base-layer proposal; over btclean's transcription of SHRINCS, the signature sizes, the closing-leaf checks, 43 signatures from btcd reproduced byte for byte and a run of the channel with real SHRINCS signatures at successive leaves, the SHRINCS keys of KY3 to KY11, and a funding-key signer whose counter is the ledger model's height; and, since 2026-12-14, the channel's transactions in blocks that btclean's model of Bitcoin Core's consensus accepts, with the base-layer rule as a soft fork, and the version 3 relay rules; and a model of what each party holds and has received, with step-existence theorems for every output of a published commitment | what a decoder accepts, which witnesses the model's rule accepts and what they contain, and when a spend can confirm given named hypotheses about miner inclusion and which coin a spend reads; which party has a step for each output; who else can have signed a spend, only under named no-forgery hypotheses; and two ledger models joined by a network, with P2, P6 and P8 between them and P7 under a named fairness hypothesis; that the funding signer uses no SHRINCS leaf for two commitment messages in any state one ledger reaches, and that the HTLC keys reuse none under named hypotheses on the open derivations; with no model of reorganisations or of corruption on the network | done, rerun by `make chain`, not in `make check` |
| [Goose proofs of the Go code](../../formal/chain/README.md#the-go-code) | machine-checked Go triples over Goose's translation of the Go source: `pqwire.ReadBigSize`, `ReadRecord` and `DecodeStream`, `pqscript.taggedHash`, `TapBranchHash` and `Tree.Root`, and `ledger.Ledger.offerOK` with the table operations it calls | that those functions return what the Lean package's decoders, btclean's hashes and balanced-tree root, and the Lean ledger model's `offerOk` return, given that `fmt.Errorf` returns an error, `sha256.Sum256` computes SHA-256, `Tree.LeafHash` returns the given leaf hashes and, for an add to `offerOK`, the sender's balance is in [0, 2^64) and what it has locked fits in a uint64; nothing about the encoders, the leaf scripts, `pqtx`, or the ledger's steps above `offerOK` | done for those functions, rerun by `make goose`, not in `make check` or `make chain` |
| [Signature reductions in VCVio](../../formal/vcvio/README.md) | machine-checked reductions with bounds: P-521 at the channel's signing count, SHRINCS's stateful and stateless paths, and a channel game whose winner yields a forger or a SHA-256 collision | an adversary's advantage bounded by named reductions' advantages, in the random oracle model for the channel game; both SHRINCS paths in one game, built from one `pk_seed`; several independent keys of any scheme, with the key-resampling step proved; P-521 keys derived by an additive public tweak, and the revocation key as an affine tweak (meaningful after revocation), reduced to their basepoint with no loss; not the closing `Join` layout, one SHA-256 for the stateless oracles, or MuSig2 under `P_agg`, each with a named reason | done, rerun by `make vcvio`, not in `make check` |

The layers differ in kind. TLC explores all interleavings of at most two HTLC
ids per node, which suits the turn and yield rules, where the bugs are races.
P and the harness run longer, with more faults, and the recorded P traces are
what the bridge replays. A schedule count says nothing about coverage of the
state space; the simulation's random runs take 76 of the 126 table
entries, and the rest are covered by the table conformance test.

Each rule that matters has a mutant that removes it and that a check must
refute: the TLA+ configurations `MutOutOfTurnSig`, `MutSignBeforePersist`,
`MutReplayNewUpdates`, `MutNoTurnBit`, `MutRevokeBeforeVerify` and `MutNoYield`,
and one P case of each name. The simulation found one behaviour the spec does not rule on: at the last leaf
the channel neither advances nor fails (issue 3). One independent review of stage two has been done, and none of stage one. Forwarding (P9) is checked by none of them. Since 2026-12-14 the Lean package's `PqChain.Pair` proves P2, P6 and P8 between two honest nodes over every behaviour, and P7 under a named fairness hypothesis, with no corruption modelled ([Two nodes](../../formal/chain/README.md#two-nodes)). The rows above are the checks of the turn protocol and the Lean package beside them; [the formal README](../../formal/README.md) maps every layer, says how each is tied to its neighbours and lists what none covers.
