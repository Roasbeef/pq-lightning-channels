---
title: Overview
type: overview
updated: 2026-12-15
sources: [README.md, docs/design.md, docs/next.md, docs/spec/README.md, docs/formal/README.md, docs/formal/lean/README.md, docs/formal/chain/README.md]
---

# Overview

pq-lightning-channels is a Lightning channel type for a base layer with
hash-based signatures. Every output is a script tree with ECC leaves for daily
use and hybrid leaves that need a P-521 signature and a SHRINCS signature from
each signer, and both sets are signed on every update, so a channel always
holds a complete exit that does not rest on the elliptic curve alone ([the
trees](concepts/funding-tree.md)). No leaf is spent by SHRINCS signatures
alone (the owner's rulings of 2026-12-11). Updates take turns, as in BOLTs pull request
867 ([turn taking](concepts/turn-taking.md)). It is a design draft with
reference code for the core channel state machine only: no link, switch,
wallet, transaction or script. Nothing about its security is proven.

## Where it fits

The repository is one of four. pq-sphinx is the onion packet, with the KEM that
blinds each hop. pq-bolt-noise is the transport handshake. pq-lightning-gossip
is gossip and invoice signatures, including the proof that the funding keys sign
a channel announcement that reveals the hybrid leaf. This repository is the channel
itself, the layer between them: it signs commitments for the funds that the
onion routes through and the gossip announces. [`docs/stack-handoff.md`](../stack-handoff.md)
covers all four and the order of work across them.

## What exists

| Part | Page | State |
|---|---|---|
| Spec of the turn protocol | [spec 1](../spec/01-turn-protocol.md) | rules, reconnection table, properties P1 to P9, with the TLA+, P and Lean names |
| Spec of the channel | [spec README](../spec/README.md), specs [2](../spec/02-funding-and-messages.md), [3](../spec/03-transactions-and-scripts.md) and [4](../spec/04-ptlcs.md), appendices [A](../spec/appendix-sizes.md) and [B](../spec/appendix-open.md) | keys, messages and their TLVs; trees, scripts, transactions and witnesses; PTLCs as changes to the other three; sizes; provisional choices and open points. Split into these documents on 2026-12-12. Nothing built in Go; the message codecs, the trees and the transactions are stated in Lean |
| TLA+ model | [TLA+](implementation/tla.md) | three good configurations hold, a witness and six mutants refuted, at small bounds |
| Value model of a node | [ledger](implementation/ledger.md) | with a property harness; each entry has a lock kind, hash or point |
| State machine | [chanfsm](implementation/chanfsm.md) | transition table enforced by tests; a signature seam |
| SHRINCS signing | [pqsig](implementation/pqsig.md) | leaf n signs commitment n; signs through the node cache |
| Commitment signature | [chansig](implementation/chansig.md) | the spec's funding-output signatures: a P-521 MuSig2 partial signature for each of the two funding leaves, on libp521, and the SHRINCS signature; signing is deterministic and the messages are stand-ins |
| P model | [pmodel](implementation/pmodel.md) | a monitor per property, a profile per mutant |
| Lean models | [Lean README](../formal/lean/README.md) | machine-checked theorems about two models of the leaf-reuse rule and a hand-written model of one node's ledger, and a check of that model against 2137 recorded Go calls; not about the Go code, two nodes or security; the chain package's `PqChain.Pair` imports it for two nodes; `make lean`, not in `make check` |
| Lean package on btclean | [chain README](../formal/chain/README.md) | machine-checked codecs of the channel's message fields and the size and capacity figures of `commitment_signed`; every output tree with a theorem for which spends a model of the base layer accepts; the transactions; what an accepted spend contains; the channel's life as a state machine over them and the ledger model, and that life on a chain of blocks btclean's consensus model accepts, with timing theorems and the version 3 relay rules; SHRINCS signature sizes and closing-leaf checks over btclean's transcription of SHRINCS, with vectors from btcd and a run with real SHRINCS signatures at successive leaves, the SHRINCS keys of KY3 to KY11 with the open derivations as named parameters, and a funding-key signer whose counter is the ledger model's height and which uses no leaf for two commitment messages; P-521 from libp521, with the adaptor laws proved, the MuSig2 funding key and the P-521 key derivations ([page](implementation/p521-lean.md)); and, in `PqChain.Know`, what each party holds and has received, with a theorem that the right party has a step for every output of a published commitment and, under named no-forgery hypotheses, that nobody else signed a spend; and, in `PqChain.Pair`, two ledger models joined by a network, with P2, P6 and P8 over every behaviour, P7 under a named fairness hypothesis, and the funding flow, the turn, reconnection and the closing flow on the wire codecs. No model of reorganisations or of corruption on the network, unforgeability only as a named hypothesis, and nothing about security; `make chain`, not in `make check` |
| Goose proofs of the Go code | [chain README](../formal/chain/README.md#the-go-code) | Go triples, checked by the Lean package's kernel, that Goose's translation of `pqwire`'s stream decoders and encoders returns what `PqChain.Wire`'s return, and of all nine message TLV sets, and of the whole `commitment_signed`, that the encoders and strict and lenient decoders return what its schemas and message codec return, of `pqscript`'s hashes, `Leaf.Script`, `Tree.Root` and `Tree.Proof` returns btclean's hashes, a proof-local token list, balanced-tree root and Merkle proof, of `pqtx`'s serializers, `TxID`, `Weight` and `VSize` returns btclean's codecs and txid and `PqChain.Tx`'s weight and virtual size for a transaction in the SegWit form (at least one non-empty witness), with the weight modulo 2^64 and the virtual size for a weight below 2^62, of `pqtx.SigHash` returns btclean's BIP 341 signature hash for the leaf, of `ledger.Ledger.offerOK` returns the Lean model's `offerOk` while the sender's balance is in [0, 2^64), and of `ledger.New`, `Add`, `Fulfill`, `Fail`, `receiveUpdate` and `receiveRevocation` returns what the model's `execA` returns under a relation `LedgerRel` of the whole ledger, given the model's `WF` and the amount bounds, and, since 2026-12-15, of the leaf scripts and every tree builder returns `PqChain.Script`'s, and of `pqtx`'s `TxOutFor`, `SpendPlan`, `Assemble`, `SpendTx`, `FundingTx` and four `Commitment` methods returns `PqChain.Tx`'s, the spend builders under `WitnesserSpec`, under named hypotheses for `fmt.Errorf` and `sha256.Sum256`; since 2026-12-16 `LeafWitness` against `PqChain.Tx.leafWitness`, one way, on spends that meet `SpendOk`, and the second-level, PTLC-claim, closing, sweep and fee-child builders under the unproved `LeafSpendSpec`; `Commitment.Ordered`, `Outputs`, `IndexOf` and `Commitment.Tx`, and the ledger's `Sign`, `receiveSig`, `Receive` and reestablishment are not proved; `make goose`, not in `make check` |
| Simulation test, replay bridge | [verification layers](concepts/verification-layers.md) | done, in `make check` |

## Where to read next

For the idea, read [design.md](../design.md), then
[turn taking](concepts/turn-taking.md), [the commitment number is the leaf
index](concepts/commitment-number-is-leaf.md), [keys and what is
exchanged](concepts/keys-per-state.md) and [signature
modes](concepts/signature-modes.md), and [PTLCs](concepts/ptlcs.md). For the rules, the [spec README](../spec/README.md), which gives the
reading order of the four spec documents.
For what a machine checks and what none of the checks covers, [the formal README](../formal/README.md).
For what is unsettled, [open questions](open-questions.md). For where the work
stands and what to do next, [the handoff](../next.md). The [catalog](../index.md)
lists everything, and [AGENTS.md](../../AGENTS.md) says how these pages are
kept.
