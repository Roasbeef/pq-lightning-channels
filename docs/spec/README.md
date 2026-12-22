---
title: The channel specification
type: spec
updated: 2026-12-12
sources: [docs/spec/channel.md, docs/spec/turn-protocol.md, docs/design.md, tla/README.md, pmodel/README.md, docs/formal/README.md, docs/formal/lean/README.md, docs/formal/chain/README.md]
---

# The channel specification

This directory is the normative text of the pq-lightning-channels channel
type: a Lightning channel for a base layer with hash-based signatures, in which
every output is a script tree with an ECC half and a SHRINCS half, both signed
on every update, and updates take turns. It is written in the form of the
BOLTs and of the simple taproot channels extension BOLT. The design it
transcribes, with the reasons for each choice, is the [design
draft](../design.md).

Nothing here is a security proof, and nothing about this channel type's
security is proven. The base layer the channel needs is a proposal with no BIP
text, so every script, leaf version, hash and witness is an assumption about
that proposal.

What a machine checks about these documents, how the checked artifacts are tied
to each other and what none of them covers is on one page, [the formal
README](../formal/README.md).

## Documents

| Document | Covers | Rules | Implemented | Formal coverage |
|---|---|---|---|---|
| [1. The turn protocol](01-turn-protocol.md) | Who may send what, persistence, reconnection, properties P1 to P9 | G, U, C, R, N, S, E | `ledger`, `chanfsm` | TLA+, P, Lean (one node) |
| [2. Funding and messages](02-funding-and-messages.md) | Feature bit, keys, the funding key's leaves, TLVs, channel establishment, `commitment_signed`, `revoke_and_ack`, reestablish, cooperative close | FB, KY, LF, MO, MF, MR, MC, MV, ME, CL | no | Lean codecs and sizes; LF1 and LF2 through the turn protocol's models |
| [3. Transactions and scripts](03-transactions-and-scripts.md) | Base-layer forms, every output tree and transaction, witnesses, what each signature covers, force close, ECC leaves enabled and disabled | BL, FO, CT, HT, SG, FC, MD | no | Lean: every tree with a spend theorem, every transaction, script lengths and sizes, on a model of the base layer |
| [4. PTLCs](04-ptlcs.md) | PTLCs, as changes to documents 1 to 3 | PT | the lock kind only | the lock kind in the turn protocol's models; Lean codecs and sizes; the PTLC trees and transactions in Lean, without the point lock |
| [Appendix A. Sizes](appendix-sizes.md) | Every witness, transaction and message size, with its method | none | no | Lean theorems for `commitment_signed` and the script lengths; the witness and transaction figures reproduced in Lean by `#guard` |
| [Appendix B. Open](appendix-open.md) | The provisional choices, the open points and the resolutions of 2026-12-12 | none | | |

Every document is a draft. Documents 2 to 4 have not been built, run or tested
in any part: no code in the repository builds a transaction, a script, a tree
or a message. The packages `pqsig` and `chansig` sign and verify a 32-byte
digest and nothing more.

## Reading order

Read document 1 first: it is the protocol, and the one part with models
behind it. Then document 3, for what the signatures are over, then document 2,
for how the keys and signatures travel. Document 4 is read last and only for
PTLCs; it says what it changes in each of the others and does not restate
them. The appendices are for reference.

## Rule identifiers

Every requirement has an identifier: a prefix and a number. The tests in
`ledger/`, the TLA+ and P models and the Lean models cite rules and properties
by these identifiers. The identifiers did not change when the documents were
split on 2026-12-12, and the two older paths, `channel.md` and
`turn-protocol.md`, map their old sections to the new ones.

| Prefix | Rules about | Document |
|---|---|---|
| G | the turn in general, and failing the channel | 1 |
| U | updates | 1 |
| C | `commitment_signed` in the turn | 1 |
| R | `revoke_and_ack` in the turn | 1 |
| N | `update_noop` and `yield` | 1 |
| S | persistence | 1 |
| E | reconnection | 1 |
| P | properties (P1 to P9) | 1 |
| FB | the feature bit and channel type | 2 |
| KY | keys and nonces | 2 |
| LF | the commitment number as the leaf index, and the reserve | 2 |
| MO, MF, MR | `open_channel` and `accept_channel`, `funding_created` and `funding_signed`, `channel_ready` | 2 |
| MC, MV, ME | `commitment_signed`, `revoke_and_ack`, `channel_reestablish` | 2 |
| CL | cooperative close | 2 |
| BL | the base layer | 3 |
| FO | the funding output | 3 |
| CT | the commitment transaction | 3 |
| HT | HTLC outputs and second-level transactions | 3 |
| SG | what is signed on each update | 3 |
| FC | force close and fee bumping | 3 |
| MD | ECC leaves enabled and disabled | 3 |
| PT | PTLCs | 4 |

Open points are numbered 1 to 18 and provisional choices 1 to 34, both in
appendix B, whose last section records the resolutions of 2026-12-12.

## Conventions

The key words MUST, MUST NOT, SHOULD, SHOULD NOT and MAY are to be read as in
RFC 2119.

*Local* is the node that owns a commitment and may broadcast it, and *remote*
is the node that signs it, as in BOLT 3. *A* and *B* are the two nodes, A with
the lesser node id. "Fail the channel" is rule G4. "An owner's ruling" is a
decision of the repository's owner, recorded in `docs/raw/` and cited with its
date; it is stated as a requirement and is not provisional. **Provisional**
marks a value this text chose where the design draft and the rulings are
silent; appendix B lists each one.

BOLT text is CC-BY 4.0. Script fragments that come from PR 1330, and quoted
fragments of PR 867, are attributed where they appear. Sizes are copied from
the design draft, the READMEs, the libp521 drafts or the Lean package; where a
document computes a size by hand, it says the figure is arithmetic.

## Encodings

These are used by documents 2 to 4. The bytes of each are a codec in
[`Prim.lean`](../formal/chain/PqChain/Wire/Prim.lean), with round-trip and
canonical-decoding theorems; no key is checked to be a point and no signature
is checked.

**SHRINCS.** A public key is 48 bytes. A stateful signature needs a leaf index
that never repeats. With a balanced tree of depth *d* its size is
531 + ceil(*d*/8) + 16*d* bytes: a height byte, 16 bytes of randomness,
ceil(*d*/8) bytes of leaf index, a 2-byte counter, 32 chains of 16 bytes and 16
bytes for each level of the tree. That is 548 bytes at depth 1, 644 at depth 7
and 854 at depth 20. The formula is the encoding of btcd pull request 2707.
The test `TestSignatureSize` of `pqsig` checks it against signatures made at
depths 1, 4, 8, 9, 10 and 12, and one run on 2026-12-12 (an Apple M4 Max, Go
1.27.3, a test not kept in the repository) measured 564, 644, 789, 806 and 854
bytes at depths 2, 7, 16, 17 and 20, each as the formula gives. At depth 255,
where the implementation caps the index at 8 bytes, it gives 4,619, so its two
ends are the range the SHRINCS specification states (arithmetic; the
specification's own layout was not read). The design draft's earlier
533 + 16*d* counted two index bytes at every depth, which is exact only from
depth 9 to 16, and gave 853 and 645 where this gives 854 and 644. A stateless
signature is 5,777 bytes and needs no state. A key cannot
be tweaked and signatures do not aggregate. (Design draft, from the SHRINCS
specification, of which the algorithms and the state-management section were
not read.) The Lean codec accepts a signature of 548 to 4,619 bytes or of
5,777 (`ShrincsSig.ValidLen`).

**P-521 Schnorr.** The libp521 draft gives a 66-byte x-only public key and a
132-byte signature. This specification uses that encoding: a P-521 key in a
script is the 66-byte x coordinate, and a P-521 point on the wire is the
67-byte compressed form (one parity byte, then the x coordinate), written
`point521`. Provisional: the base-layer proposal has not fixed an encoding.

**MuSig2 over P-521.** The libp521 draft gives a 67-byte individual public key,
a 66-byte aggregate x-only key, a 134-byte public nonce pair, a 66-byte partial
signature and a 132-byte final signature that verifies as an ordinary P-521
Schnorr signature. Its algorithms carry BIP 327's names: `KeySort`, `KeyAgg`,
`NonceGen`, `NonceAgg`, `Sign`, `PartialSigVerify` and `PartialSigAgg`. The
draft omits key tweaks, which this channel type does not need, since the
aggregate key sits in a leaf and is not tweaked. The draft is experimental and
unreviewed, and makes no claim that the BIP 327 security argument carries over.
This channel type depends on that work for its whole life, since the hybrid
funding leaf checks a MuSig2 signature too (open point 3).

A partial signature with its signing nonce is the type
`partial_signature_with_nonce`: the 66-byte partial signature, then the
134-byte public nonce, 200 bytes (arithmetic from the draft's sizes; in Lean,
`PartialSigWithNonce.encode_length`).

**Tweak derivation.** The per-commitment P-521 keys are derived as in BOLT 3,
on P-521. The derivations need a hash to a 521-bit scalar, which no document
specifies (open point 3). A derived key enters a script as its 66-byte x
coordinate.

**Adaptor signatures**, for PTLCs only, are in [document
4](04-ptlcs.md#2-adaptor-signatures).

## Nonces

The terms are the simple taproot channels BOLT's. A node's *verification
nonce* for its own commitment *k* is sent ahead of time, and the peer uses it
to sign commitment *k*. A node's *signing nonce* is made when it signs the
peer's commitment and travels with the partial signature. A node completes its
own commitment's signature, with the secret half of its verification nonce,
only to broadcast.

A commitment is signed for two funding leaves, and by rule BL6 the two
signatures are over different messages. So each commitment has two MuSig2
sessions, one for `funding_ecc` and one for `funding_hybrid`, each with its own
verification nonce and its own signing nonce. Under the turn protocol one
commitment is in flight at a time, so that is two verification nonces each way
per turn. The nonce rules are KY12 and KY13.

## Evidence and its standing

Each rule or number says how it is known. The kinds, and what each can and
cannot show:

| Kind | Where | What it shows | What it does not show |
|---|---|---|---|
| Model checked | the TLA+ model, with TLC | no violation of the stated invariants in any behaviour of a bounded instance (two HTLC ids per node with one fault, or one id with six faults; the bounds of each configuration are in [`tla/README.md`](../../tla/README.md)) | anything past the bounds; that the rules are safe |
| Random schedules | the P model, the ledger harness, the simulation test | no monitor fired in the runs made (2,000 schedules per P case in the quoted run) | coverage of the state space |
| Theorem about a model | the Lean projects | the statement holds for every state or trace of a hand-written model of one node, for every encoding, or for every witness a model of the base-layer rule accepts | anything about the Go code, two nodes at once, a signature scheme, SHRINCS, or who can produce a witness; the Lean ledger model is tied to the Go ledger only by a differential check on 1,738 recorded calls |
| Arithmetic | the size tables | the figure follows from the stated assumptions | that a built transaction has that size |
| Argued in prose | marked where it appears | the argument as written | anything; it has not been checked |

A rule with no formal artifact says so at the top of its section: "no formal
model yet".

## Formal artifacts and the rules they cover

Every name below exists in the file named; the check is a `grep`, and the
standing of each kind is the table above.

| Artifact | File | Rules and properties | Names |
|---|---|---|---|
| TLA+ model of the turn protocol | [`tla/TurnProtocol.tla`](../../tla/TurnProtocol.tla), configurations in [`tla/`](../../tla/README.md) | every rule of document 1; P1 to P8; PT16 (the lock kind) | invariants `OneInFlight`, `Agreement`, `BothHalves`, `NoLeafReuse`, `ExactReplay`, `TurnExclusive`, `HonestNeverFails`, `PersistDiscipline`; the temporal property `TurnLiveness`; mutants `MutOutOfTurnSig` (C3, C6), `MutSignBeforePersist` (S2), `MutReplayNewUpdates` (E3, E8), `MutNoTurnBit` (E2, E6), `MutRevokeBeforeVerify` (C7), `MutNoYield` (N2) |
| P model of the turn protocol | [`pmodel/src/node.p`](../../pmodel/src/node.p), [`pmodel/src/spec.p`](../../pmodel/src/spec.p) | every rule of document 1; P1 to P8; PT16 | monitors of the same names as the TLA+ properties; a case per TLA+ mutant, `tcMutOutOfTurnSig` and so on |
| Lean leaf models | [`Counter.lean`](../formal/lean/PqChannels/Leaf/Counter.lean), [`Record.lean`](../formal/lean/PqChannels/Leaf/Record.lean) | S2, C4, LF1, LF2, for one node | `no_leaf_reuse`, `no_leaf_reuse_record`, `release_first_reuses`, `sign_first_reuses`, `guarded_turn` |
| Lean ledger model | [`docs/formal/lean/PqChannels/Ledger`](../formal/lean/README.md#part-two-the-ledger) | the rules of document 1 for one node; P1, P2 (one node's view), P3, P4, the digest part of P5; `PersistDiscipline`; PT16 | `wf_reachable`, `heights`, `views_agree`, `both_halves`, `ledger_no_leaf_reuse`, `persist_discipline`, `released_is_pending`, `no_settle_and_fail`, `exec_trans` |
| Lean package on btclean | [`docs/formal/chain/PqChain/Wire`](../formal/chain/README.md) | the encodings above and PT6; every TLV of document 2, section 4, and of document 4; the TLV sets of nine messages, the three closing messages and `turn_unfinished` among them; MC7 and the sizes of appendix A, sections 4 and 5 | the field codecs of `Fields.lean`; the schemas `OpenChannelTlvs.schema` and eight more; `CommitmentSigned.encode_length`, `htlc_capacity`, `stateless_capacity`, `sender_ptlc_capacity`, `csLen_zero`, `csLen_one` |

| Lean package on btclean, trees and transactions | [`PqChain/Script`](../formal/chain/README.md#the-output-trees-and-the-transactions), [`PqChain/Tx`](../formal/chain/README.md#transactions) | the trees of FO3 to FO5, CT6, CT7, HT1, HT2, HT5, PT7 and PT10, and the transactions of FO6, CT1 to CT5, CT9, HT4 to HT6, PT11, PT12, CL1, CL3 and FC3, against a model of the base layer whose assumptions include BL1 to BL8; the script lengths and the sizes of appendix A, sections 1 to 3 and 5 | the blocks of `Trees.lean`; `offeredHtlc_spend_iff`, `receivedHtlc_spend_iff`, `offeredPtlc_spend_iff`, `receivedPtlc_spend_iff` and the `_disabled_spend_iff` forms; `tx_accepted`, `secondLevelTx_accepted`, `ptlcClaimTx_accepted`, `closingTx_accepted`, `feeChild_accepted` |
| Lean package on btclean, properties | [`PqChain/Props`](../formal/chain/README.md#the-channels-on-chain-properties) | what an accepted spend of each output of document 3 and of document 4 contains; MD4 and the ECC-disabled state as a switch of the rule | `toLocal_roles`, `toLocal_delay`, `offeredHtlc_preimage`, `receivedHtlc_expiry`, `ecc_leaf_rejected`, `lockTime_of_presigned`, `offeredPtlc_claim_reveals` |
| Lean package on btclean, state machine | [`PqChain/Flow`](../formal/chain/README.md#the-channel-as-a-state-machine) | the rules its step table cites, for a machine with no message, no chain and no model of knowledge: FO6, MF1, C1, C2, R1 to R3, MV1, MV3, KY6, CL1, CL3, FC1 to FC3, FC6 and the tree and transaction rules above | `step`, `fire`, `fire_wf`, `fire_path`, `no_double_spend`, `funding_paths`, `current_unrevoked`, `mirror_ofLedger_idle` |
| Lean package on btclean, SHRINCS keys and signer | [`PqChain/Shrincs`](../formal/chain/README.md#the-shrincs-keys-and-their-counters) | KY3 to KY11 over btclean's `LayoutKey.generate`, with the open derivations as named parameters and their collision freedom as named hypotheses; LF1 and LF2 for a funding-key signer whose counter is the ledger model's height; what KY10 takes from C7, one own commitment per number, for one node | `funding_no_leaf_reuse`, `same_leaf`, `game_hypothesis`, `fixed_no_leaf_reuse`, `signer_no_leaf_reuse`, `own_unique`, `owner_no_leaf_reuse`, `one_leaf_stateless` |
| Lean package on btclean, P-521 | [`PqChain/Ecc`](../formal/chain/README.md#p-521-from-libp521-verification-adaptor-signatures-musig2-and-keys) | P-521 verification and the adaptor scheme from libp521, with the adaptor laws proved; FO1 and FO2 with libp521's MuSig2 key aggregation; KY1 to KY3 with the hash to a scalar as a parameter; KY12 and KY13 for one node; BOLT 3's shachain (KY2) | `adaptor`, `offeredPtlc_claim_reveals`, `fundingKeys`, `runSign_once`, `revocation_of_secret`, `commitKeys`, `generate_derive` |

Nothing formal covers the funding flow, the SHRINCS key derivations' own
functions (KY9 and KY10 name their inputs, and the Lean model takes the
functions as parameters), the reserve of leaves (LF3 to LF10), the closing flow, or the messages
of a turn as bytes; of closing, the lengths of the fields and the closing transaction are in
Lean. The theorems about document 3 are about a model of the base layer, which
is a proposal, and none says who can produce a signature. [The formal
README](../formal/README.md) lists what no artifact covers.

## Sources

| Source | What was read, and when |
|---|---|
| [docs/design.md](../design.md) | In full, 2026-12-11. The source of every decision transcribed here that is not a ruling. |
| The owner's rulings of 2026-12-11 | Seven rulings and their consequences, recorded in [the raw pointer](../raw/2026-12-11-owner-rulings.md): no pure SHRINCS leaf, a two-leaf funding tree, both sets of signatures on every update, only ECC leaves expected to be disabled, a reserve of funding-key leaves, two ways past the last leaf, and stateless signing after lost state. Cited as "an owner's ruling, 2026-12-11". |
| The owner's rulings of 2026-12-12 | Two rulings on PTLCs: they are an option while ECC leaves are enabled, with a point lock in both kinds of leaf that is only as strong as P-521, and the ledger records the kind of lock of each entry. Cited in document 4. |
| BOLTs PR 867, `option_simplified_update` | The diff read in full from `gh pr diff 867 -R lightning/bolts` on 2026-12-07; its review thread holds one comment, from the author, asking that it be revived. The source of document 1, with the changes the design draft makes ([raw pointer](../raw/2026-12-07-bolts-pr-867-simplified-update.md)). |
| The lnd `chanfsm` ledger (branch `chanfsm-ledger`) | Read 2026-12-07, as the model for the shape of the Go code: an immutable value per node, a separate restored type, and a reestablish function that returns a sealed plan. The content differs, because this protocol is simpler. |
| [Open questions](../wiki/open-questions.md), the concept pages, the [chansig page](../wiki/implementation/chansig.md), [`pqsig/README.md`](../../pqsig/README.md), [`chansig/README.md`](../../chansig/README.md) | The open questions, funding tree, signature modes, commitment number, reconnection and chansig pages in full. The two READMEs for their encodings, sizes and the MuSig2 section, not their test lists. 2026-12-11. |
| [BOLTs PR 1330](https://github.com/lightning/bolts/pull/1330), zero-fee taproot channels on version 3 transactions | The saved diff of `bolt-simple-taproot.md`, lines 1 to 1696 of 2464, read 2026-12-11: everything up to the JSON test vectors, which were not read. The diff holds the whole extension BOLT with the version 3 forms added, and it is the base that documents 2 and 3 change. |
| [BOLTs PR 995](https://github.com/lightning/bolts/pull/995), simple taproot channels, merged | Fetched with `gh pr diff 995` on 2026-12-11 (head `c25dc05`). Its heading list was read, and its added lines were compared with PR 1330's diff using `diff`: the two differ where PR 1330 adds the version 3 forms, their feature bits and a test vector file, and in one reworded sentence. Its text was otherwise read through PR 1330's diff. |
| libp521 drafts, `docs/wiki/specs/schnorr.md` and `musig2.md` | At commit `7dc20ce`, 2026-12-11: the abstracts, the algorithm names, the key and size statements. Not the algorithms or the Lean text. Both drafts call themselves experimental and unreviewed. The adaptor signature draft is cited in document 4. |
| BIP 431, BOLTs PR 1228, BOLT 2, BOLT 3, BIP 341, BIP 342 | Not read for this specification. Statements about them are taken from the design draft, which itself recalls BIP 431 without re-reading it, from PR 1330's text, or from recall, and each is marked where it appears. |
