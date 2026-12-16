# Index

Every document under `docs/`, one line each, grouped by kind. Start with the
[overview](wiki/overview.md). The conventions for the wiki pages are in
[AGENTS.md](../AGENTS.md), and the history of changes is in [log.md](log.md).
Code, models and package READMEs outside `docs/` are linked from the pages that
describe them.

## Start here

- [Overview](wiki/overview.md): what the channel type is, how it fits the stack, what exists, and where to read next.
- [The formal README](formal/README.md): what is specified, what a machine checks, how the layers are tied to each other, the headline results, what is not covered, and the commands that check each layer.
- [The channel format in Lean](formal/definitions.md): the Lean and LeanScript definitions of the keys, every output tree with its leaf scripts, the commitment transaction, the wire messages' TLV sets, what adding, settling and failing an HTLC does to the table and the balances, how the payment hash enters a commitment, and every on-chain step (cooperative close, second-level HTLC and PTLC transactions, sweeps and timeouts, breach handling) with its theorems, quoted, with a link to each file.
- [Open questions](wiki/open-questions.md): what is undecided, built or unverified, with the issue that tracks each, and the contradictions found.

## Handoffs and record

- [Handoff](next.md): where the tree is, the rulings, what is open, and what to do next.
- [Stack handoff](stack-handoff.md): where each of the four repositories is and the order of work across them.
- [Log](log.md): append-only record of ingests, queries, lints and changes.

## Design and spec

- [Design draft](design.md): the outputs, the keys, the two states of a channel, the turn-taking protocol, the size of every spend, and the verification plan.
- [Spec README](spec/README.md): the four documents of the spec and two appendices, how rules are numbered, the standing of each kind of evidence, and a table from each formal artifact to the rules it covers.
- [Spec 1, the turn protocol](spec/01-turn-protocol.md): the normative rules G, U, C, R, N, S and E, the reconnection table, properties P1 to P9 with the TLA+, P and Lean names, and the rule map.
- [Spec 2, funding and messages](spec/02-funding-and-messages.md): the feature bit, the keys, the funding key's leaves and reserve, the TLV fields with their Lean codecs, channel establishment, `commitment_signed`, `revoke_and_ack`, reestablish and cooperative close.
- [Spec 3, transactions and scripts](spec/03-transactions-and-scripts.md): the base-layer assumptions, every output tree and transaction, the witnesses, what each signature covers, force close, and ECC leaves enabled and disabled. Its trees and transactions are stated in Lean against a model of the base layer.
- [Spec 4, PTLCs](spec/04-ptlcs.md): PTLCs written as changes to specs 1 to 3, then the PTLC-claim transaction and a forwarding walk-through.
- [Spec appendix A, sizes](spec/appendix-sizes.md): every witness, transaction and `commitment_signed` size, with its method and the Lean theorems.
- [Spec appendix B, open](spec/appendix-open.md): the provisional choices, the open points, and what the turn protocol leaves out.
- [Turn protocol, old path](spec/turn-protocol.md) and [channel spec, old path](spec/channel.md): stubs kept so that old links resolve, each mapping old sections to new ones.

## Concepts

- [Turn taking](wiki/concepts/turn-taking.md): who may send what, why the design needs it, and how it departs from BOLTs pull request 867.
- [The commitment number is the leaf index](wiki/concepts/commitment-number-is-leaf.md): leaf n of the funding key signs commitment n, and what keeps a leaf from signing twice.
- [Keys, their derivation and what is exchanged](wiki/concepts/keys-per-state.md): the fixed and per-commitment keys of both sets, what each is derived from, which message carries it, and what the per-commitment HTLC keys cost to generate.
- [The funding tree and the output trees](wiki/concepts/funding-tree.md): the two funding leaves and the ECC and hybrid leaves of every output.
- [Closing leaves near the root](wiki/concepts/closing-leaves.md): a proposed layout of `pq_funding_key` that puts the closing leaves on a short chain under the root, the sizes it gives, and what is in `pqsig` for it.
- [Signature modes](wiki/concepts/signature-modes.md): the two states of a channel, ECC leaves enabled and disabled, and the three modes of the earlier design that the code has dropped.
- [PTLCs](wiki/concepts/ptlcs.md): the point lock held by an adaptor signature, why it is not post-quantum, the PTLC-claim transaction, and why turn taking makes it simple.
- [Reconnection](wiki/concepts/reconnection.md): the persisted records, the reestablish table, and the gaps the implementations filled.
- [The cost of signing](wiki/concepts/cost-of-signing.md): measured SHRINCS signing times by depth, before and after the node cache.
- [Verification layers](wiki/concepts/verification-layers.md): TLA+, the ledger harness, the state machine tests, the P model, the simulation test and the replay bridge.

## Implementation

- [The ledger package](wiki/implementation/ledger.md): the value model of one node's protocol state.
- [The chanfsm package](wiki/implementation/chanfsm.md): the state machine over the ledger, its transition table, its signature seam, the simulation and the replay bridge.
- [The pqsig package](wiki/implementation/pqsig.md): the SHRINCS half of `commitment_signed`.
- [The chansig package](wiki/implementation/chansig.md): the commitment signature on P-521 MuSig2: two partial signatures, one for each funding leaf, and a SHRINCS signature.
- [The pqwire package](wiki/implementation/pqwire.md): the TLV codecs of the nine messages, tested against the Lean decoders.
- [The pqscript package](wiki/implementation/pqscript.md): the output trees, their leaf scripts, proofs and roots.
- [The pqtx package](wiki/implementation/pqtx.md): the channel's transactions, the signature hash and the satisfier.
- [The chain vectors](wiki/implementation/chain-vectors.md): the vectors the Lean package computes for the three packages above, and `make vectors`.
- [The TLA+ model](wiki/implementation/tla.md): the PlusCal model, its configurations and mutants.
- [The P model](wiki/implementation/pmodel.md): the P model, its monitors and mutant profiles.
- [P-521 in the Lean package](wiki/implementation/p521-lean.md): libp521's verifier, adaptor scheme and MuSig2 in the Lean package, the P-521 key derivations, and one channel checked with real P-521 signatures.
- [The Lean models](formal/lean/README.md): two models of the leaf-reuse rule with trace theorems and mutants, a hand-written model of the ledger with one-node invariants, and a check of that model against recorded calls of the Go ledger.
- [The Lean package on btclean](formal/chain/README.md): the message fields as codecs with round-trip and canonicality laws, BOLT 1's TLV stream, and theorems about the size of `commitment_signed`; the output trees, the transactions and what every accepted spend contains; the channel's life as a state machine over those transactions and the ledger model; P-521 from libp521; two nodes joined by a network, with the turn protocol's properties between them and the message flows on the wire codecs; and the channel on a chain of blocks that btclean's consensus model accepts, with the timing theorems and the version 3 relay rules.
- [The signature reductions in VCVio](formal/vcvio/README.md): P-521 EUF-CMA at the channel's signing count from libp521, SHRINCS's stateful path reduced to tweakable-hash properties and its stateless path in the random oracle model, the binding of each path to the other's root, a channel game whose winner yields a P-521 or SHRINCS forger or a SHA-256 collision, with the bound of each, and its forms for several independent keys for P-521 keys derived from a basepoint by a public tweak, and for the revocation key, an affine tweak of its basepoint.

## Sources

- [BOLTs pull request 867](wiki/sources/bolts-pr-867.md): `option_simplified_update`, the base of the turn protocol. (2026-12-07)
- [BOLTs pull request 1330](wiki/sources/bolts-pr-1330.md): zero-fee taproot channels, the starting point. (2026-12-07)
- [Five related BOLTs pull requests](wiki/sources/bolts-prs-related.md): 1228, 995, 1340, 1324 and 1371, read only through a summary. (2026-12-07)
- [The base-layer proposal](wiki/sources/delving-3338.md): Delving topic 3338, a Merkle tree of scripts with no key path. (2026-12-07)
- [The SHRINCS specification](wiki/sources/shrincs-spec.md): the signature scheme and the figures taken from it. (2026-12-07)
- [btcd pull request 2707](wiki/sources/btcd-pr-2707.md): the SHRINCS implementation the Go code uses. (2026-12-07)
- [The lnd chanfsm stack](wiki/sources/lnd-chanfsm-stack.md): the template for the state machine and its checks. (2026-12-07)
- [Owner direction](wiki/sources/owner-direction.md): the rulings and the signature-mode direction of 2026-12-07, and the rulings of 2026-12-11 that replace two of them. (2026-12-11)
- [BIP 431 and BIP 433](wiki/sources/bip-431-433.md): the version 3 relay rules and the pay-to-anchor output. (2026-12-14)

## Raw sources

Files in `docs/raw/` are pointers and are never edited once placed.

- [BOLTs pull request 867](raw/2026-12-07-bolts-pr-867-simplified-update.md): the diff read in full, and BOLT 2's reestablish counters.
- [BOLTs pull request 1330](raw/2026-12-07-bolts-pr-1330-zero-fee-taproot.md): summarized by a research pass, not read directly.
- [Five related BOLTs pull requests](raw/2026-12-07-bolts-prs-related.md): the same record for each.
- [Delving topic 3338](raw/2026-12-07-delving-3338-base-layer.md): all seven posts as of the date recorded.
- [SHRINCS specification](raw/2026-12-07-shrincs-spec.md): four sections read, at a pinned commit.
- [btcd pull request 2707](raw/2026-12-07-btcd-pr-2707-shrincs.md): the module and commit the Go code pins.
- [lnd chanfsm stack](raw/2026-12-07-lnd-chanfsm-stack.md): pull requests 11269 to 11274 and 11229, and what was read.
- [Owner direction](raw/2026-12-07-owner-direction.md): where each ruling is recorded; not verbatim.
- [Owner rulings of 2026-12-11](raw/2026-12-11-owner-rulings.md): no pure SHRINCS leaf, the two-leaf funding tree, the reserve; not verbatim.
- [BIP 431 and BIP 433](raw/2026-12-14-bip-431-433-truc-p2a.md): the rules of both, read at a pinned commit of bitcoin/bips.
