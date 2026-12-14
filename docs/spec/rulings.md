---
title: "Ruling sheet for appendix B"
type: spec
updated: 2026-12-14
sources: [docs/spec/appendix-open.md, docs/spec/README.md, docs/spec/01-turn-protocol.md, docs/spec/02-funding-and-messages.md, docs/spec/03-transactions-and-scripts.md, docs/spec/04-ptlcs.md, docs/spec/appendix-sizes.md, docs/wiki/open-questions.md, docs/wiki/concepts/keys-per-state.md, docs/formal/README.md, docs/formal/chain/README.md, docs/next.md]
---

# Ruling sheet for appendix B

This sheet is for the owner to rule from. It takes every open item of
[appendix B](appendix-open.md): the 18 open points, the 34 provisional
choices and the 7 resolutions of 2026-12-12 that await review. For each it
gives a one-line statement, the options, one recommendation with its reason,
what changes if the owner rules the other way, and which other items depend
on it. Section 6 adds the items of appendix B, section 3, that carry no
number, among them amounts and the channel reserve in satoshis, which no
numbered item covers.

Nothing here is a ruling and nothing here has been applied. Every
recommendation is this sheet's judgment, argued in prose and checked by
nothing. Where an item is already an owner's ruling in part, the sheet says
which part, and does not reopen it. Nothing about this channel type's
security is proven, and no recommendation below says otherwise.

**How to read the labels.** OP *n* is open point *n* of appendix B, section
2. PC *n* is provisional choice *n* of section 1. R *n* is resolution *n* of
section 4 (section 4.*n*). Rule identifiers are those of the
[spec README](README.md#rule-identifiers). "Lean chain" is the [Lean
package on btclean](../formal/chain/README.md) and "Lean ledger" the [Lean
models of the ledger](../formal/lean/README.md). "Vectors" means test
vectors; no message, script or transaction vectors exist yet, and the only
recorded vectors in the tree are the 1,738 Go ledger calls that `make lean`
checks.

**How to record a ruling.** Write "Ruled" with the date and the option under
the item, or in a new pointer under `docs/raw/` as the rulings of 2026-12-11
are. A ruling is then applied in one change to the spec, the models and the
code together, as `AGENTS.md` requires, and the item leaves appendix B.

## 1. Items that block other workstreams

These are the items another session or repository cannot finish without.
The list follows the brief for this sheet (key derivation, MuSig2, amounts
and the channel reserve, fees and version 3 relay, the base layer) and adds
the items found blocking while writing it.

| Item | What it blocks | Recommendation in brief |
|---|---|---|
| [OP3](#op3-musig2-and-tweak-derivation-on-p-521-and-what-each-signature-signs), part (a) | The hash to a 521-bit scalar: key derivation in Lean (KY1, KY2), any Go key derivation, any key or transaction vector | BOLT 3's SHA-256, read as a 256-bit integer, which is always below the P-521 order, so no reduction and no new primitive |
| OP3, parts (b) to (f) | Wiring the MuSig2 half in Go ([handoff](../next.md), step 2); any MuSig2 model; `commitment_signed` vectors | Keep the nonces where PR 1330 puts them; derive verification nonces from a per-channel seed; persist the whole outgoing `commitment_signed` in the S2 write; retire the placeholder tag and the RFC 6979 nonce with the stand-in |
| [PC20](#pc20-a-second-musig2-session-for-funding_hybrid) | The same MuSig2 work: two sessions per commitment | Keep: BL6 makes the two leaves' messages differ |
| [PC12](#pc12-a-retransmission-is-the-stored-bytes), [PC13](#pc13-the-nonce-lists-keep-pr-1330s-list-form), [PC18](#pc18-the-per-commitment-point-is-the-secret-times-the-generator) | MuSig2 retransmission, nonce lists, per-commitment points | Keep all three |
| [OP1](#op1-the-base-layer-has-no-bip-text) | Every script, transaction and vector; the dust limit (CT4) and so amounts; the sighash byte in the size tables | Restate BL1 to BL8 as the channel's requirements of the base layer and send them to the proposal's authors; count the sighash byte as the Lean model does |
| [OP2](#op2-whether-a-pqc-leaf-can-check-both-kinds-of-key) | Every hybrid leaf script: the Lean chain's `Trees.lean` and any Go script code | Require separate checks; ask the base layer for them |
| [OP6](#op6-max_accepted_htlcs-against-the-message-size) | The channel's parameters: `max_accepted_htlcs`, the HTLC key depth (R5), the commitment's size limit (FC5) | Lower the limit so one message carries the worst case; do not split the message |
| [OP14](#op14-fee-bumping-once-ecc-leaves-are-disabled) | Fees and version 3 relay once ECC leaves are disabled | Make stateful wallet outputs a requirement of the node, and ask the base layer about the relay limit |
| [R2 / PC32](#r2-sighash-flags-for-shrincs-signatures) | Fees of second-level transactions spent through a hybrid leaf | Accept; count the sighash byte in appendix A |
| [OP11](#op11-the-cap-on-closing-signatures-and-who-pays-for-a-stateless-closee) | The cooperative close once ECC leaves are disabled; who pays which fee | A cap of 64 closing signatures over the channel's life; a closee that must sign statelessly becomes the closer when its balance allows |
| [Section 6.1](#61-amounts-fees-dust-the-channel-reserve-and-max_accepted_htlcs) | Amounts, the channel reserve in satoshis, dust: the Go ledger has no amounts, and the Lean ledger shows a negative balance reachable | BOLT 2's `channel_reserve_satoshis` and its bounds on offers, unchanged, with the dust limit left to OP1 |
| [OP4](#op4-past-the-last-usable-leaf-and-the-leaf-index-after-a-splice) | The end of the tree: the stall `TestSimulationLastLeaf` pins | Stateless signing as the fallback with no negotiation; splice as the SHOULD; an offset for the leaf index after a splice |
| [OP7](#op7-a-lost-write-before-an-unreceived-commitment_signed) | Issue 26, step 0 of the handoff | Keep the storage assumption in the spec; in Go, make signing take a record that only a completed write returns |
| [OP9](#op9-the-feature-bit-migration-and-agreeing-that-ecc-leaves-are-disabled) | Reshaping `chansig` to two states; the moment of MD3 and PT3 | Two states in `chansig`; the moment is the soft fork's activation height, accepted from the height and acted on from the height buried by a fixed depth, with no message |
| [OP12](#op12-how-a-stateful-pq_funding_key-signs-a-channel-announcement), [OP13](#op13-pq-lightning-gossips-funding-key-proof) | pq-lightning-gossip | One reserved leaf per announcement; restate the proof for two leaves |

## 2. Every item at a glance

"Keep" means rule the provisional choice as it stands. "Accept" means accept
the resolution of 2026-12-12 as written.

| Item | Statement | Recommendation | Blocks |
|---|---|---|---|
| OP1 | The base layer has no BIP text | State BL1 to BL8 as requirements and send them to the authors | yes |
| OP2 | Can a PQC leaf check a P-521 key and a SHRINCS key separately? | Require separate checks | yes |
| OP3 | MuSig2 and tweaks on P-521, the hash to a scalar, nonces, persisted bytes, tag | Six sub-rulings, section 3 | yes |
| OP4 | Past the last leaf; the leaf index after a splice; accepted depths; reserve size | Stateless fallback, splice SHOULD, offset after splice, depths 11 to 20, keep 1,024 | yes |
| OP5 | Receiver-side leaf check; tying a stateless signature to its height | State the check as a rule; the sighash already ties a stateless signature to its height | no |
| OP6 | `max_accepted_htlcs` against the message size | Lower the limit; do not split | yes |
| OP7 | A lost write before an unreceived `commitment_signed` | Keep the assumption; enforce persist-before-sign by type in Go | yes |
| OP8 | Data loss recovery and forwarding | BOLT 2's recovery fields in TLVs; forwarding rules in the ledger first | no |
| OP9 | Feature bit, migration, agreeing that ECC leaves are disabled | Own bit; splice to migrate; activation height with two thresholds | yes |
| OP10 | TLVs or new messages | TLVs | no |
| OP11 | Cap on closing signatures; who pays for a stateless closee | 64 per channel; the stateless closee becomes closer when it can pay | yes |
| OP12 | A stateful funding key signing an announcement | One reserved leaf | yes, gossip |
| OP13 | The gossip funding-key proof for two leaves | Restate it in pq-lightning-gossip | yes, gossip |
| OP14 | Fee bumping once ECC leaves are disabled | Stateful wallet outputs as a requirement; ask the base layer | yes |
| OP15 | Reusing a stateless component across HTLC keys | Do not, until the SHRINCS authors say it is safe | no |
| OP16 | Watchtowers | Out of this version; ECC-leaf towers only while ECC leaves are enabled | no |
| OP17 | Latency of a turn with real signatures | A measurement, not a ruling; keep point 5 until measured | no |
| OP18 | PTLCs: unproven adaptor draft, offers after the moment, onion, shared leaf | Keep the option as ruled; fail the channel on a PTLC offered after the agreed moment; keep two leaves | no |
| PC1 | BIP 341 forms without an internal key | Keep | under OP1 |
| PC2 | A hybrid leaf is a PQC leaf with separate checks | Keep, as OP2 | under OP2 |
| PC3 | P-521 keys: 66 bytes in scripts, 67 on the wire | Keep | no |
| PC4 | Funding SHRINCS keys ordered as byte strings | Keep | no |
| PC5 | Every tree is branch(ECC half, hybrid half) | Keep | no |
| PC6 | `per_commitment_hash` travels with the point | Keep, and record as a ruling | no |
| PC7 | `next_pq_htlc_key` sent ahead, from seed and number | Keep, and record as a ruling | no |
| PC8 | All TLV type numbers | Keep as placeholders until a BOLT proposal | no |
| PC9 | BOLT 2's secp256k1 fields zeroed and ignored | Keep | no |
| PC10 | `num_htlcs` 0, HTLC signatures in three TLVs | Keep | no |
| PC11 | `pq_funding_depth` in `pq_channel_keys` | Keep | no |
| PC12 | A retransmission is the stored bytes | Keep | yes, MuSig2 |
| PC13 | Nonce lists keep PR 1330's list form | Keep | yes, MuSig2 |
| PC14 | Rule S2 applies to the funding signatures | Keep | no |
| PC15 | Hybrid closing signatures in the closing messages | Keep, as R3 | no |
| PC16 | Obscured commitment number over 67-byte basepoints | Keep | no |
| PC17 | `announce_channel` with pq gossip; duplicate SHRINCS funding keys refused | Keep | no |
| PC18 | Per-commitment point is the secret times the generator | Keep, with OP3 (a) | yes, key derivation |
| PC19 | The hybrid leaf scripts | Keep, as OP2 | under OP2 |
| PC20 | A second MuSig2 session for `funding_hybrid` | Keep | yes, MuSig2 |
| PC21 | Reserve of 1,024 leaves, depth at least 11 | Keep | under OP4 |
| PC22 | `pq_htlc_key` from seed, number and a content hash | Keep | no |
| PC23 | Remote direct HTLC spends signed by `pq_payment_key` | Keep | no |
| PC24 | Leaf *i* signs the *i*-th HTLC's second-level transaction | Keep | no |
| PC25 | Once disabled, hybrid closing fields keep their numbers | Keep, as R3 | no |
| PC26 | Which unused reserved leaf a node takes is its own choice | Keep | no |
| PC27 | The PTLC scripts and the PTLC-claim transaction | Keep | no |
| PC28 | No owner SHRINCS key in the hybrid claim leaf | Keep | no |
| PC29 | PTLC TLV types 66 to 72 | Keep | no |
| PC30 | The libp521 adaptor encodings, which have no proof | Keep, as a condition of the option | no |
| PC31 | Stateful uses leaf *n*; stateless uses none (R1) | Accept | no |
| PC32 | SHRINCS signatures take P-521's sighash flags (R2) | Accept | yes, fees |
| PC33 | Both HTLC keys at depth 7 in the size tables (R5) | Accept if OP6 keeps the sum of limits at 128 or below | under OP6 |
| PC34 | `turn_unfinished` is type 74, a flag (R6) | Accept | no |
| R1 | Signing commitment *n* with leaf *n* | Accept | no |
| R2 | Sighash flags for SHRINCS signatures | Accept, and count the sighash byte | yes, fees |
| R3 | The fields of the closing messages | Accept | no |
| R4 | The size of a stateful SHRINCS signature | Accept | no |
| R5 | The depth of the owner's HTLC key | Accept, conditional on OP6 | under OP6 |
| R6 | The type of `turn_unfinished` | Accept | no |
| R7 | The citation in rule U4 | Accept | no |

## 3. Open points

### OP1. The base layer has no BIP text

**Statement.** Every form of [document 3](03-transactions-and-scripts.md),
section 2, is an assumption: the output script, leaf versions, opcodes, the
sighash flags of SHRINCS signatures, whether the signature message commits to
the leaf (BL6), whether a P-521 check in a PQC leaf survives the disabling of
ECC leaves (BL7), the witness program size, the dust limit, and whether a
signature can be checked against data on the stack. Issue
[#18](https://github.com/Roasbeef/pq-lightning-channels/issues/18).

**Options.** (a) Keep BL1 to BL8 as provisional assumptions and wait for the
base layer. (b) Restate BL1 to BL8 as the channel's requirements of the base
layer, and send that list to the proposal's authors as the channel's asks.
(c) Redesign around a weaker base layer now, for example assuming no sighash
flags for SHRINCS.

**Recommendation.** (b). The owner cannot settle the base layer, but can rule
what the channel needs of it, which turns an open list into a list of asks
with a reason for each. The asks that carry the most weight are the sighash
flag on SHRINCS signatures (BL6, which second-level fees need, R2), the leaf
in the signature message (BL6, which makes the two funding sessions of PC20
necessary and keeps a signature for one leaf out of another), and BL7 (which
MD3 rests on). Two smaller sub-rulings go with it. First, the size tables of
[appendix A](appendix-sizes.md) should count the sighash byte on every
SHRINCS signature and 133 bytes for a P-521 signature with a non-default
flag, as the Lean chain's base-layer model already does: BL6 assumes the
flag exists, so the byte follows, and the largest difference is 3 bytes of
witness and 2 vB (appendix A, section 1). Second, the channel should not be
designed around checking a signature against data on the stack, which the
proposal does not describe; keep the per-HTLC signatures.

**If ruled otherwise.** Under (a), nothing changes now and the asks are not
made. Under (c), document 3's BL rules, every hybrid second-level spend, and
the Lean chain's model assumptions (btclean's `BtcLean/Script/Pq/README.md`)
and `PqChain/Props/Sighash.lean` change. If the owner keeps appendix A at
132 bytes, the table and the Lean chain keep two columns, as now.

**Depends on it.** OP2, OP5, OP14, PC1, PC2, PC19, PC32 and R2; CT4's dust
limit and so section 6.1; every script and transaction vector.

### OP2. Whether a PQC leaf can check both kinds of key

**Statement.** Every hybrid leaf assumes a PQC leaf checks a P-521 key and a
SHRINCS key with separate `OP_CHECKSIG` calls (BL5), and not a base-layer
hybrid key type. Issue
[#5](https://github.com/Roasbeef/pq-lightning-channels/issues/5).

**Options.** (a) Require separate checks. (b) Adopt a base-layer hybrid key
type if one is offered, and reshape the scripts.

**Recommendation.** (a), as a requirement sent with OP1. The funding leaf
`funding_hybrid` (FO3) holds one aggregate P-521 key and two SHRINCS keys. A
hybrid key type pairs one P-521 key with one SHRINCS key, so the funding leaf
would need either the aggregate key paired twice or a different form, and
the MuSig2 key could not be shared between the two funding leaves as FO1
has it. Separate checks keep every hybrid leaf as its ECC leaf with SHRINCS
checks added, which is the form of the owner's rulings of 2026-12-11.

**If ruled otherwise.** Every hybrid leaf script in documents 3 and 4 (FO3,
the tables of sections 4 and 5, PT7 to PT10); the Lean chain's
`Trees.lean`, `HtlcLeaves.lean`, `Outputs.lean` and the script-length
theorems in `Script/Sizes.lean`; every hybrid witness size in appendix A. No
Go code builds a script, so none changes.

**Depends on it.** PC2, PC19, FO3 and FO4; OP1.

### OP3. MuSig2 and tweak derivation on P-521, and what each signature signs

**Statement.** The hash to a 521-bit scalar, where the next nonces travel,
how the nonce seed is derived, where the outgoing signature bytes are
persisted, and `chansig`'s placeholder tag and deterministic nonce. Which
leaf a partial signature serves is already answered: one for each leaf.
Issues [#8](https://github.com/Roasbeef/pq-lightning-channels/issues/8) and
[#16](https://github.com/Roasbeef/pq-lightning-channels/issues/16). This is
the item the brief names first: key derivation cannot be stated without
part (a). The sheet splits it into six sub-rulings.

**(a) The hash to a scalar** ([README, encodings](README.md#encodings), KY1,
KY2). Options: (i) BOLT 3's SHA-256 unchanged, its 32-byte output read as a
big-endian integer; (ii) a wide hash reduced modulo the P-521 order, such as
the SHAKE256 expansion the open-questions page reports the libp521 MuSig2
draft uses for its nonces and challenge; (iii) RFC 9380's `hash_to_field`
for P-521 (recalled, not re-read). Recommendation: (i). Every 256-bit integer
is below the P-521 group order, so the output is a valid scalar with no
reduction, BOLT 3's formulas carry over word for word, and no new primitive
enters the channel. KY2's per-commitment secret, 32 bytes from BOLT 3's
shachain, becomes a scalar by the same reading, with zero refused. The cost
is that a tweak ranges over 2^256 values rather than the whole group; the
tweak's purpose in BOLT 3 is that it cannot be predicted, and on this
argument (prose, not checked) the classical security of the derivation is
then what BOLT 3 has on secp256k1, not P-521's larger margin. (ii) is the
choice if the owner wants one hash-to-scalar for MuSig2 and the tweaks; the
draft's own definition was not read for this sheet and would have to be.
If ruled otherwise: the README's encodings, KY1 and KY2, and whatever Lean
statement of the derivation the key-derivation workstream writes; no Go code
derives a key today.

**(b) Where the next verification nonces travel.** Options: (i) PR 1330's
places, as the spec has them: `next_local_nonce` and `next_hybrid_nonce` in
`open_channel`, `accept_channel` and `channel_ready`, the lists of types 22
and 62 in `revoke_and_ack` and `channel_reestablish`; (ii) a message of
their own. Recommendation: (i), already in the spec and in the Lean chain's
schemas (`NextLocalNonces`, `NextHybridNonces`). If ruled otherwise:
document 2, section 4, and `Messages.lean`.

**(c) The nonce seed** (KY13). Options: (i) a per-channel secret seed,
never sent, with each verification nonce made by `NonceGen` from randomness
that is a tagged hash of the seed, the commitment number and the session
(`funding_ecc` or `funding_hybrid`), as `chansig/musig.go` does for one
session with `nonceTag`; (ii) random nonces, stored. Recommendation: (i),
which is what KY13's SHOULD already describes and what ME1's MUST (the same
nonces after a reconnection) needs unless a node stores the nonces. Keep
KY13 a SHOULD, since storing is also correct. If ruled otherwise: KY13 and
`musig.go`'s derivation.

**(d) Where the outgoing signature bytes are persisted.** Options: (i) the
whole outgoing `commitment_signed` is made before the write of rule S2,
written in it, and released after it, so a retransmission sends the stored
bytes (MC8); (ii) re-sign on retransmission, as the simple taproot channels
BOLT does. Recommendation: (i). Rules C4 and MC8 (property P5) require a retransmission to be
the bytes sent before. The SHRINCS half can be made again to the same bytes,
since `pqsig.Sign` draws no randomness on the stateful path
([`pqsig/README.md`](../../pqsig/README.md)), but the MuSig2 half cannot: its
signing nonce must be fresh (KY13), so a partial signature made again
differs from the first. Storing the message is then the one way to resend
the same bytes, and it creates no nonce reuse, since the stored partial
signature is sent again and not made again. This is the
flow on the [chansig page](../wiki/implementation/chansig.md) and the reason
for PC12. If ruled otherwise: MC8, PT20 and ME1; `chanfsm.Seal`'s order and
the ledger's in-flight record; the TLA+ and P models' replay property P5,
which compares digests and not signature bytes.

**(e) `chansig`'s placeholder tag** (`chansig.Tag`,
`pq-lightning-channels/chansig/v0`). Options: (i) retire it when Go builds
transactions, since on chain each signature is over the base layer's
signature hash (BL6, SG1); (ii) fix a tag now. Recommendation: (i). The
tagged hash is a stand-in for the transactions of SG1 and nothing on chain
will ever check it. If ruled otherwise: a fixed tag in `chansig` and a line
in document 3, section 7.

**(f) The deterministic ECC nonce** (RFC 6979 with no auxiliary randomness,
`chansig/ecc.go`). Options: (i) retire it with the single-signer stand-in:
MuSig2 signing nonces must be fresh (KY13's MUST NOT), and byte-for-byte
retransmission comes from (d); the plain P-521 HTLC signatures of MC5 then
take BIP 340's auxiliary randomness; (ii) keep deterministic nonces for the
plain signatures. Recommendation: (i). With (d) in place determinism buys
nothing and gives up BIP 340's protection, as the open-questions page notes.
If ruled otherwise: `chansig/ecc.go` keeps RFC 6979 for the plain
signatures.

**MuSig2 on P-521 itself.** The channel depends for its whole life on the
libp521 MuSig2 draft, which is experimental and unreviewed and makes no
claim that BIP 327's argument carries over ([README](README.md#encodings)).
That is not an option to rule on, but the owner may want to record that the
dependency is accepted, so that it is not reopened item by item.

**Depends on it.** PC12, PC13, PC18 and PC20; KY1, KY2, KY12, KY13, MC2, MC8
and ME1; OP5 (what a signature signs); OP7 (where bytes are written); OP17
(nothing to measure until MuSig2 is wired).

### OP4. Past the last usable leaf, and the leaf index after a splice

**Statement.** Both a splice and stateless signing are allowed past the last
usable leaf (an owner's ruling, 2026-12-11); the mechanism of each is open,
as are the depths a node must accept and whether 1,024 is the right reserve.
Issues [#3](https://github.com/Roasbeef/pq-lightning-channels/issues/3) and
[#2](https://github.com/Roasbeef/pq-lightning-channels/issues/2). Today the
channel stalls at the last leaf (`TestSimulationLastLeaf`).

**Options.** For the end of the tree: (a) stateless signing as the fallback
that needs no agreement, with a splice as the preferred way out; (b) a
negotiated switch announced by a message; (c) fail the channel at the last
leaf. For the leaf after a splice (LF9): (d) an offset fixed at the splice,
leaf = commitment number minus the number of the first commitment signed
under the new key; (e) restart commitment numbers at the splice. For depths:
(f) a node MUST accept every depth from 11 to 20 and MAY accept more, up to
`pqsig.MaxDepth` (30); (g) leave it to each node. For the reserve: (h) keep
1,024; (i) another value.

**Recommendation.** (a), (d), (f) and (h). A stateless SHRINCS signature
names itself in its first byte (`pqsig.IsStateless`), and LF8
already makes it valid at any commitment number, so the peer learns from the
signature itself and nothing needs negotiating. A node SHOULD splice before
its last commitment leaf, and MUST sign statelessly if it reaches it. Note
what stateless costs a turn: with a stateless funding signature one
`commitment_signed` holds 65 HTLCs rather than 70 (arithmetic from appendix
A's 910 bytes per HTLC and 1,424 for the rest, with 5,777 in place of 854;
and with the HTLC signatures stateful, which is a reading of LF8 this
sheet proposes as a sub-ruling: LF8's "its own keys" does not include the
per-commitment HTLC keys, which are fresh and derived from the commitment's
contents (KY9), so they have no counter to lose. If LF8 is read to include
them, the HTLC signatures are stateless too, and with the funding
signature also stateless one message holds 9, by the same arithmetic with
6,043 bytes per HTLC; `stateless_capacity`'s 10 assumes a stateful funding
signature). The
offset (d) is one number recorded at the splice; (e) is not available,
since commitment numbers continue across a splice in BOLT 2 (recalled, not
re-read, as issue 2 says). Depth 11 is the floor LF4 gives with *R* =
1,024, and depth 20 is the largest at which key generation has been measured
(8.36 s, one run, the open-questions page). Keep 1,024: it is one bottom
subtree of the SHRINCS node cache, and OP11's cap is sized against it.

**If ruled otherwise.** (b) adds a message or TLV, a turn-protocol rule and
a state to the TLA+ and P models. (c) changes LF7 and is against the ruling
of 2026-12-11, which allows both ways on. (e) changes how BOLT 2's counters
are read across a splice. Any reserve other than 1,024 changes LF3, LF4,
MO10 and the depth floor. Whichever is ruled, `pqsig.Sign` must learn the
reserve (it refuses only past the whole tree), `chanfsm` must ask for a
stateless signature, and `TestSimulationLastLeaf` changes to match, which is
step 3 of the [handoff](../next.md).

**Depends on it.** OP5, OP6 (the stateless capacity), OP11, OP12, PC21,
PC26, PC31 and R1; LF3 to LF9.

### OP5. The receiver-side leaf check, and tying a stateless signature to its height

**Statement.** Whether the spec states as a rule the check `pqsig.Verify`
already makes (a stateful signature names the fixed depth and leaf *n*), how
a stateless signature is tied to its height, and whether a receiver refuses
a commitment signature that names a reserved leaf. Issues
[#11](https://github.com/Roasbeef/pq-lightning-channels/issues/11) and
[#24](https://github.com/Roasbeef/pq-lightning-channels/issues/24).

**Options.** (a) State the leaf check as a MUST in SG3's check 6, including
that a commitment signature naming a reserved leaf fails it; (b) leave the
check to implementations. For the stateless signature: (c) rely on the
signature hash of the commitment transaction, which commits to the obscured
commitment number through the lock time and sequence (CT2); (d) add the
height to what is signed.

**Recommendation.** (a) and (c). The check costs nothing, and a peer that
signs commitment *n* with another leaf is not following LF1, which the
receiver can see. A reserved leaf at a commitment number below 2^*d* - *R*
cannot be leaf *n*, so (a) covers the reserve case without a separate rule.
For (c): on chain every signature is over the transaction (SG1), and the
commitment transaction's lock time and sequence encode its number, so a
stateless signature for commitment *n* does not verify for commitment *m*
(argued from BL6 and CT2, not checked).
`chansig`'s height in the tagged hash is the stand-in for that. The check's
form depends on the encoding of btcd pull request 2707 becoming final, so
the rule should cite the encoding.

**If ruled otherwise.** (b) leaves SG3 as it is and keeps the check as
`pqsig` policy. (d) adds a field to what is signed, which the base layer's
signature hash does not have, and would need an extra signed message.

**Depends on it.** OP1 (what a signature signs), OP3, OP4, PC26, PC31 and
R1.

### OP6. `max_accepted_htlcs` against the message size

**Statement.** One `commitment_signed` holds 70 HTLCs with stateful
signatures (`htlc_capacity`, 65,124 bytes) and the limit of PR 1330 is 114
in each direction (MO6). Either lower the limit or split the message. The
commitment transaction's own size limit (FC5) has not been recomputed. Issue
[#20](https://github.com/Roasbeef/pq-lightning-channels/issues/20).

**Options.** (a) Lower `max_accepted_htlcs` so that the sum of the two
nodes' limits fits one message in the worst case the channel allows; (b)
split `commitment_signed` into several messages; (c) keep 114 and refuse an
update that would not fit.

**Recommendation.** (a). The turn protocol has one `commitment_signed` per
turn (rules C1 to C8), and every model, mutant and Lean theorem is written
for that; splitting it reopens rules S2, E3, E4 and the replay of P5. The
limit is on the sum of both directions, since the message has one entry per
untrimmed HTLC of the receiver's commitment. The value should be the largest
sum for which the worst case fits: a stateless funding signature (65 HTLCs,
arithmetic above, or 9 if OP4's reading of LF8 is not ruled) or
sender-offered PTLCs (54, `sender_ptlc_capacity`),
stated as a Lean theorem beside `htlc_capacity`. That worst case together
was not computed for this sheet. Any sum at or below 128 also keeps both
HTLC keys at depth 7, which is R5. For FC5, recompute the commitment's
largest size from the Lean chain's builders against the version 3 size
limit (BIP 431, recalled, not re-read), once the HTLC limit is ruled.

**If ruled otherwise.** (b) changes document 1 (a turn's signature is a
sequence), the TLA+ and P models and their replay invariants, the ledger,
`chanfsm`, MC7 and `CommitmentSigned.lean`. (c) adds a refusal rule and a
failure case to the turn, with a model change.

**Depends on it.** MO6, MO8, MC7 and FC5; PC33 and R5; section 6.1; OP4 (the
stateless capacity); OP18 (the PTLC capacity).

### OP7. A lost write before an unreceived `commitment_signed`

**Statement.** If a node loses only the write made before a
`commitment_signed` its peer never received, both nodes agree on the
counters and the node can sign the same commitment number over other
updates, reusing a leaf. No production code enforces persist-before-sign.
Issues [#6](https://github.com/Roasbeef/pq-lightning-channels/issues/6) and
[#26](https://github.com/Roasbeef/pq-lightning-channels/issues/26).

**Options.** (a) Keep the spec's assumption that a completed write is never
lost (LF2, S2), and enforce the order in Go by type: the signer takes a
record that only the store returns after a completed write; (b) require a
write-ahead marker on separate storage; (c) leave persistence a duty of the
driver, as now.

**Recommendation.** (a). A lost completed write is a storage fault, and LF8
already says what a node does when it may have lost its record: sign
statelessly. Making the signer take a record of the write removes the other
failure, a driver that signs before it writes, rather than checking for it;
the Lean model shows that failure (`release_first_reuses`). (b) adds a
second store and a rule for when the two disagree.

**If ruled otherwise.** (b) adds a rule to S2, a storage model to the TLA+
and P models, and a second write to `chanfsm`. (c) leaves issue 26 closed
with a note in the spec and no code. Under (a), `pqsig.Signer` or `chansig`
changes signature, with a test that fails when the check is removed, which
is step 0 of the [handoff](../next.md); `make lean` is rerun if `ledger`
changes.

**Depends on it.** OP3 (d); PC12, PC14; LF2, LF5 and LF8.

### OP8. Data loss recovery and forwarding

**Statement.** The spec has no data loss recovery (BOLT 2's
`your_last_per_commitment_secret` and `my_current_per_commitment_point`); a
node behind its peer fails the channel (E7). Forwarding (P9) is not
specified. Issue
[#13](https://github.com/Roasbeef/pq-lightning-channels/issues/13).

**Options.** For recovery: (a) BOLT 2's fields, with the point as a
`point521` in a TLV, and a node that learns it is behind signing nothing
statefully under `pq_funding_key` (LF8) and asking the peer to close; (b)
keep failing the channel. For forwarding: (c) state where each update is
locked in for each node, in the ledger first and then the models; (d) leave
it to implementations.

**Recommendation.** (a) and (c). A node that lost state needs its peer's
help to recover funds, and BOLT 2's mechanism is the one implementations
know. (a) fits LF8 without a new rule. (c) is step 4 of the
[handoff](../next.md); under turn taking the non-holder learns that the
holder's updates are locked in on the final `revoke_and_ack` (the
open-questions page).

**If ruled otherwise.** Under (b) nothing changes. Under (a), document 2
section 8 gains two TLVs, the Lean chain's `ChannelReestablishTlvs` two
fields, and `ledger`'s restore path a recovery plan. Under (c), `ledger`,
the TLA+ and P models and the Lean ledger model gain P9.

**Depends on it.** Section 6.3; P9.

### OP9. The feature bit, migration, and agreeing that ECC leaves are disabled

**Statement.** The feature bit and its dependencies, the migration of
existing channels, how the two nodes agree on the moment ECC leaves are
disabled, and `chansig`'s three modes. Issues
[#21](https://github.com/Roasbeef/pq-lightning-channels/issues/21) and
[#15](https://github.com/Roasbeef/pq-lightning-channels/issues/15).

**Options.** For the bit: (a) a bit of its own, depending on
`option_channel_type`, `option_simple_close` and the turn protocol, and not
on bits 82 and 83; (b) depend on 82 and 83. For migration: (c) a splice that
changes the channel type (PR 1340). For the moment: (d) the soft fork's
activation height, with no message, and two thresholds: from the
activation height itself a receiver accepts the ECC-leaf fields' absence,
and only from that height buried by a fixed number of blocks does a sender
omit them; (e) a message
or TLV by which the nodes agree. For the code: (f) reshape `chansig` to the
two states; (g) keep three modes.

**Recommendation.** (a), (c), (d) and (f). Bits 82 and 83 are PR 1330's
channels over secp256k1 outputs, and this channel type has none; the number
itself is for the BOLT issue. (d) adds nothing to the turn protocol: MD2
already makes the state unsigned, so the only difference between the states
is which fields travel. One threshold would not do: a node whose view of
the chain lags by a block would still require both sets under MD1 and fail
an honest peer that had passed the height. With two, a sender acts only once
the height is buried, by which time a receiver that is less than the burial
depth behind already accepts. (f) drops the PQC-only mode, which matches no leaf of the
design.

**If ruled otherwise.** (b) changes FB1 and the bit's table. (e) adds a
message, a turn-protocol rule and a state to the TLA+ and P models and to
`PqChain.Flow`. (g) leaves document 3, section 9's note in place.

**Depends on it.** FB1, FB2, MD3 and CL3; OP1 (BL7); OP18 and PT3 (the
moment); R3 and PC25.

### OP10. Where the P-521 and SHRINCS keys travel

**Statement.** In TLVs beside BOLT 2's zeroed secp256k1 fields, as now, or
in new messages. No issue.

**Options.** (a) TLVs; (b) new messages.

**Recommendation.** (a). The simple taproot channels BOLT does the same with
its `signature` field, every field already has a Lean codec and schema
(`Fields.lean`, `Messages.lean`), and new messages would repeat BOLT 2's
flows for no new behaviour.

**If ruled otherwise.** Document 2, sections 4 to 9; every schema of
`Messages.lean` and `CommitmentSigned.lean`; the size theorems of
`Wire/Sizes.lean`.

**Depends on it.** PC8, PC9, PC10, PC29 and PC34.

### OP11. The cap on closing signatures, and who pays for a stateless closee

**Statement.** Every SHRINCS closing signature spends a reserved leaf (CL4),
so a node needs a cap on closing signatures in one close (CL6, an owner's
ruling that a cap is needed); its value and what happens at the cap are
open, as is who pays for the larger witness of a closee that signs
statelessly (CL5). No issue.

**Options.** For the cap: (a) a fixed number per channel, counted across
every close and every reconnection, after which the node refuses further
closing signatures and force closes; (b) a number
negotiated in `shutdown`. For the stateless closee: (c) the closee that must
sign statelessly does not sign as closee, and sends its own
`closing_complete` as closer, paying its own fee; (d) the closer pays, as in
PR 1330; (e) a new rule debiting the closee's output.

**Recommendation.** (a) with 64, and (c), falling back to (d) when the
closee's own output cannot pay a closer's fee. The cap counts closing
signatures over the life of the channel and not per close: a close starts
again after a reconnection, so a cap per close would let a peer that
reconnects drain the reserve 64 leaves at a time. 64 of 1,024 leaves the
rest of the reserve for the node's own commitment at broadcast (FC2) and an
announcement (OP12); the number is a proposal, not derived from any
measurement. (c) follows the owner's ruling that the node that lost state
bears the cost, using the simple close's own two roles rather than a new
rule. The fallback is for a node whose balance is too small to act as
closer: without it the only way out for that node is a force close.

**If ruled otherwise.** (b) adds a TLV to `shutdown` and its schema. (d)
changes CL5's sentence only. (e) changes how closing outputs are computed,
which CL7 leaves open.

**Depends on it.** OP4 and PC21 (the reserve); PC15, PC25 and R3; CL4 to
CL6.

### OP12. How a stateful `pq_funding_key` signs a channel announcement

**Statement.** An announcement has no commitment number, so a stateful
funding key has no leaf for it, and no reserved leaf is assigned (LF10).
Issue [#1](https://github.com/Roasbeef/pq-lightning-channels/issues/1).

**Options.** (a) One reserved leaf per announcement; (b) a stateless
signature (14,083 bytes for `channel_announcement_2` against 4,107 with
stateful funding signatures, by the gossip size script, as the
open-questions page reports); (c) P-521 funding signatures only on
announcements for now.

**Recommendation.** (a). An announcement is made once per funding output,
so it costs one leaf of 1,024, and keeps the stateful size. (c) leaves the
announcement as weak as P-521.

**If ruled otherwise.** (b) changes nothing here and the size in
pq-lightning-gossip. (c) changes pq-lightning-gossip's proof. (a) changes
LF3 and LF10 here, and pq-lightning-gossip.

**Depends on it.** OP4, OP11 and PC21 (the reserve); OP13; PC17.

### OP13. pq-lightning-gossip's funding-key proof

**Statement.** The proof recomputes the funding root from the funding keys
against the earlier three-leaf tree; the tree now has two leaves (FO5). It
is another repository. No issue here.

**Options.** (a) Restate the proof in pq-lightning-gossip against FO5; (b)
nothing else is consistent with the owner's two-leaf ruling.

**Recommendation.** (a). There is nothing to choose here beyond scheduling
it in that repository.

**If ruled otherwise.** Not applicable.

**Depends on it.** OP12; PC4 (the order of the SHRINCS keys in the root).

### OP14. Fee bumping once ECC leaves are disabled

**Statement.** A child that spends the anchor is limited to 1,000 virtual
bytes (BIP 431 as the design draft recalls it, not re-read), and a wallet
input with a stateless SHRINCS signature is about 1,444 vB, so a node cannot
bump its commitment with one (FC4). Issue
[#19](https://github.com/Roasbeef/pq-lightning-channels/issues/19).

**Options.** (a) Make it a MUST that a node keeps wallet outputs it can
spend with stateful signatures while it has channels open, in place of FC4's
SHOULD; (b) ask the base layer's authors to change the child's limit or the
witness discount; (c) both.

**Recommendation.** (c). (a) is in the node's power today; (b) is the
owner's to raise, as the open-questions page records. Note that a restored
node sweeping `to_remote` statelessly is over 1,000 vB too (appendix A,
section 2), so a node that lost state cannot use `to_remote` as the child
either; (a) covers that case only if the wallet outputs survive the loss.

**If ruled otherwise.** FC4 stays a SHOULD under (b) alone.

**Depends on it.** OP1; section 6.1; R2 and PC32 (the second level's fees).

### OP15. Whether a per-commitment HTLC key may reuse one stateless component

**Statement.** Most of a SHRINCS key's generation cost is the stateless
component (309,054 compressions at the cheapest, from the SHRINCS
specification; 15.5 ms of 19.0 ms at depth 7 in one run on 2026-12-13,
[keys page](../wiki/concepts/keys-per-state.md)). Reusing it across the
per-commitment HTLC keys would save that. Issue
[#17](https://github.com/Roasbeef/pq-lightning-channels/issues/17).

**Options.** (a) Do not reuse until the SHRINCS authors confirm it is safe;
(b) reuse now.

**Recommendation.** (a). The part of the SHRINCS specification that would
answer it was not read, and a stateless component shared by many keys is
used by every one of them if any signs statelessly. The cost is a key
generation per commitment, about 19 ms in that one run.

**If ruled otherwise.** KY8 to KY10 and the key derivation of `pqsig`.

**Depends on it.** PC7 and PC22; OP17 (the latency of a turn).

### OP16. Watchtowers

**Statement.** A tower needs a justice transaction signed in advance for
each revoked state, so `pq_revocation_key` would sign once per update
(design draft, "Watchtowers"). Not specified. No issue.

**Options.** (a) Leave towers out of this version, and note that the ECC
revocation leaves need no SHRINCS signature, so a tower of today's shape
could serve them while ECC leaves are enabled (argued, not checked); (b)
specify hybrid-leaf towers now, with a stateful `pq_revocation_key` sized
for every update.

**Recommendation.** (a). (b) changes KY5, under which the fixed keys sign
only when a commitment is on chain, and needs a tree sized like the funding
key's for a key that otherwise signs rarely.

**If ruled otherwise.** KY3, KY5, KY6 and the reserve rules, and a tower
protocol outside this repository.

**Depends on it.** OP9 (when ECC leaves stop serving).

### OP17. The latency of a turn with real signatures

**Statement.** A turn now carries two MuSig2 sessions and three signatures
per HTLC; nothing has measured its latency. Issues
[#4](https://github.com/Roasbeef/pq-lightning-channels/issues/4) and
[#12](https://github.com/Roasbeef/pq-lightning-channels/issues/12).

**Options.** (a) Treat it as a measurement to make, and keep the interim
ruling of document 1, section 9, point 5 (no unsolicited `yield`) until it
is made; (b) revise point 5 now.

**Recommendation.** (a). There is nothing to rule until MuSig2 is wired
(OP3) and a turn can be timed with real signatures.

**If ruled otherwise.** Point 5, rules N4 and N5, the models' `yield`
handling; the mutant `MutNoYield` removes N2 and need not change.

**Depends on it.** OP3, OP15.

### OP18. PTLCs

**Statement.** The P-521 adaptor signature is a libp521 draft with no
security proof; what a node does with a PTLC offered after it holds ECC
leaves to be disabled; whether pending PTLCs must be resolved before that
moment; how the point and tweak travel in the onion; whether one shared
two-key leaf should replace the timeout and claim leaves of an offered PTLC.
No issue. That PTLCs are an option while ECC leaves are enabled, with a
point lock only as strong as P-521, is the owner's ruling of 2026-12-12 and
is not reopened here.

**Options and recommendation, part by part.** The unproven draft: accept it
as a stated condition of the option, as PC30 does. A PTLC offered after the
moment: once the moment is fixed by OP9 (d), with the same two thresholds
(the thresholds run the other way from OP9's: a node stops offering PTLCs
from the activation height itself, and a receiver fails the channel on an
offer only from that height buried, so that an offerer less than the burial
depth behind is not punished), an offer after it breaks PT3, and the receiver
fails the channel, as it does for any other violation of
the holder's rules (G4); the alternative, failing the PTLC back, needs a new
update path. Pending PTLCs: do not require resolution, as PT3 already says
they keep their outputs. The onion: out of this specification (document 4,
section 9). The shared leaf: keep two leaves (PT8), which keep the HTLC
tree's shape at a cost of 32 bytes of proof.

**If ruled otherwise.** A failed-back PTLC adds an update rule to documents
1 and 4 and to the models. Requiring resolution adds a quiescence step
before the moment. A shared leaf changes PT7, PT8, the Lean chain's PTLC
trees and appendix A, section 5.

**Depends on it.** OP9; PC27 to PC30; OP6 (the PTLC capacity).

## 4. Resolutions of 2026-12-12

Each resolution is provisional until reviewed. Appendix B, section 4, gives
each one's reasons, alternatives and what undoing it takes; this section
gives the recommendation and what it touches.

### R1. Signing commitment *n* with leaf *n*

**Statement.** C4 and MC3 bind a stateful signature to leaf *n*; LF7 and LF8
are the two cases in which a commitment signature is stateless and uses no
leaf. Provisional choice 31.

**Options.** (a) Accept; (b) keep C4 without exception and limit LF7 and LF8
to the other keys; (c) "any unused leaf".

**Recommendation.** (a). The rulings of 2026-12-07 and 2026-12-11 cannot
both hold otherwise, a signature with no leaf cannot break P4, and (c)
brings back the counter the first ruling removed.

**If ruled otherwise.** Wording in C4, MC3, LF7, LF8 and SG2 (appendix B
calls undoing it easy). (b) makes a node that lost its record stop or reuse
a leaf.

**Depends on it.** OP4, OP5 and PC31. Modelling the stateless case, a
signature kind in the TLA+, P and Lean models, would follow from (a) and is
not done.

### R2. Sighash flags for SHRINCS signatures

**Statement.** BL6 assumes a SHRINCS signature takes a sighash flag as a
P-521 signature does; MC5 and HT6 cite it for the remote node's SHRINCS
signature on a second-level transaction. Provisional choice 32.

**Options.** (a) Accept; (b) the SHRINCS signature signs the whole
transaction, and the second level gets an anchor; (c) leave MC5 silent.

**Recommendation.** (a), with the sub-ruling of OP1: appendix A counts the
sighash byte, as the Lean chain's model does. A second-level transaction
pays no fee (HT4), so whoever broadcasts it adds an input, which a
signature over the whole transaction forbids. This is an assumption about
the base layer and goes in OP1's list of asks.

**If ruled otherwise.** (b) adds an anchor output to HT4, PT11 and PT12, and
changes the Lean chain's second-level transactions and appendix A. (c)
leaves MC5 without a statement of what it signs.

**Depends on it.** OP1, OP14, PC32; HT6, PT13.

### R3. The fields of the closing messages

**Statement.** Type numbers are scoped to one message's stream; each hybrid
closing field is its ECC-leaf field's number plus 40; a hybrid set is one
TLV value; once ECC leaves are disabled the ECC-leaf fields are absent.
Provisional choices 8, 15 and 25.

**Options.** (a) Accept; (b) carry the hybrid set inside types 5 to 7; (c)
two fields per transaction.

**Recommendation.** (a). One value per set makes a half-sent set
unencodable, and separate numbers let MD3 read the same in every message.

**If ruled otherwise.** Document 2, section 4.1 and CL1 to CL3; the Lean
chain's `HybridCloserSig`, `HybridCloseeSig` and the schemas `ShutdownTlvs`,
`ClosingCompleteTlvs` and `ClosingSigTlvs` (appendix B calls this moderate).

**Depends on it.** PC8, PC15, PC25; OP9 and OP11.

### R4. The size of a stateful SHRINCS signature

**Statement.** 531 + ceil(*d*/8) + 16*d* bytes: 854 at depth 20 and 644 at
depth 7, the encoding of btcd pull request 2707, checked by
`TestSignatureSize` at six depths and measured at five more in one run.

**Options.** (a) Accept; (b) keep 853, the earlier formula.

**Recommendation.** (a). No signature has 853 bytes. If pull request 2707's
encoding changes before it merges, the formula follows it.

**If ruled otherwise.** Two constants in the Lean theorems and in the
script that makes the witness tables, and every figure after them.

**Depends on it.** Every size in appendix A; OP6; PC33.

### R5. The depth of the owner's HTLC key

**Statement.** The size tables take both per-commitment HTLC keys at depth
7 (128 leaves, 644 bytes a signature); KY10 states that limits of 114 each
way need 228 leaves and depth 8. Provisional choice 33.

**Options.** (a) Accept depth 7; (b) depth 8, 660 bytes, which the limit of
MO6 gives.

**Recommendation.** (a), if OP6 is ruled so that the sum of the two limits
is at most 128; (b) otherwise. The depth follows from the limit, so the two
should be ruled together.

**If ruled otherwise.** One constant in the table script, six rows of
appendix A and the design draft, and one sentence of KY10. No Lean theorem
depends on the owner's key.

**Depends on it.** OP6 and PC33.

### R6. The type of `turn_unfinished`

**Statement.** Type 74 of `channel_reestablish`, a flag with an empty value,
present when set; a value that is not empty fails the channel (ME2).
Provisional choice 34.

**Options.** (a) Accept; (b) a one-byte boolean; (c) an odd type; (d) a
fixed field.

**Recommendation.** (a). The field must be even: without it both nodes can
hold the turn (`MutNoTurnBit`), so a peer must not ignore it.

**If ruled otherwise.** One number and one field of the Lean chain's
`ChannelReestablishTlvs`.

**Depends on it.** PC34; E2 and ME2.

### R7. The citation in rule U4

**Statement.** U4 cites section 1 and point 2 of section 9 of document 1,
and states PR 867's rule in full.

**Options.** (a) Accept; (b) drop the reference to PR 867.

**Recommendation.** (a). The rule departs from its source and should say
so; nothing in the behaviour changed.

**If ruled otherwise.** Three sentences.

**Depends on it.** Nothing.

## 5. Provisional choices

Each choice is in appendix B's table with the rule it sits in. Choices 31 to
34 are the resolutions of section 4 and are given there. An entry with no
"Depends on it" line has nothing that depends on it, and an entry that
points to another item takes that item's options, consequences and
dependencies.

### PC1. BIP 341's forms without an internal key

**Statement.** The output script, leaf and branch hashing and the proof are
BIP 341's, without an internal key (BL1 to BL3, BL8). **Options.** Keep, or
take whatever the base layer specifies. **Recommendation.** Keep, as one of
OP1's asks: it is the form the design draft's sizes assume and the form the
Lean chain's trees are written in. **If otherwise.** `Trees.lean`, the proof
lengths in `Outputs.lean` and every witness size. **Depends on it.** OP1,
PC5.

### PC2. A hybrid leaf is a PQC leaf with separate checks

**Statement.** A hybrid leaf is a PQC leaf in which `OP_CHECKSIG` takes
either kind of key (BL5, FO4). **Recommendation.** Keep; this is OP2, and
the reasons and consequences are there.

### PC3. P-521 keys: 66-byte x-only in scripts, 67-byte compressed on the wire

**Statement.** The libp521 drafts' sizes, taken as the encoding.
**Options.** Keep; or one encoding everywhere. **Recommendation.** Keep. The
MuSig2 draft's `KeyAgg` takes 67-byte individual keys and gives a 66-byte
aggregate, so both forms are needed. **If otherwise.** `Prim.lean`
(`point521`), every key field and script length. **Depends on it.** PC16.

### PC4. The two `pq_funding_key`s are ordered as byte strings

**Statement.** FO2 orders `pq_funding_1` and `pq_funding_2` lesser first, as
BOLT 3 orders its funding keys. **Options.** Keep; or order by node id.
**Recommendation.** Keep: it needs no other input, and MO9's refusal of
equal keys makes it total. **If otherwise.** FO2, `Trees.lean`'s funding
block, and pq-lightning-gossip's root. **Depends on it.** OP13, PC17.

### PC5. Every tree is the branch of its ECC half and its hybrid half

**Statement.** Every commitment tree is `branch(ecc_half, hybrid_half)`,
with the HTLC revocation leaves at depth 2 (CT6, HT1). **Options.** Keep;
or another grouping, such as the ECC leaves the nodes expect to publish
nearer the root. **Recommendation.** Keep. Revocation spends, the ones
under time pressure, get the shorter proof, and the shape is the same in
every tree. **If otherwise.** Every tree in documents 3 and 4, `Trees.lean`
and every proof length. **Depends on it.** PC27.

### PC6. `per_commitment_hash` travels where the per-commitment point travels

**Statement.** KY7. Kept by the owner on 2026-12-11. **Recommendation.**
Keep, and record it as a ruling so that it leaves appendix B.

### PC7. The owner's `local_pq_htlc_key` is sent ahead as `next_pq_htlc_key`

**Statement.** KY10: sent ahead, derived from a seed and the commitment
number. Kept by the owner on 2026-12-11. **Recommendation.** Keep, and
record it as a ruling. Its depth is R5.

### PC8. All TLV type numbers

**Statement.** The numbers of document 2, section 4, and section 4.1, and
of document 4. **Options.** Keep as placeholders until a BOLT proposal; fix
them now. **Recommendation.** Keep as placeholders; numbers are assigned
when a BOLT proposal is written, and changing one costs one constant in
`Fields.lean`. **If otherwise.** Nothing until then. **Depends on it.**
OP10, R3, R6, PC29.

### PC9. BOLT 2's secp256k1 fields are zero and ignored

**Statement.** The P-521 and SHRINCS values travel in TLVs, and the fixed
secp256k1 fields are set to zero. **Options.** Keep; new messages (OP10).
**Recommendation.** Keep, as the simple taproot channels BOLT does with its
`signature` field. The Lean chain reads "zero bytes" as 64 bytes of value
zero (MC1); the spec should say so. **If otherwise.** As OP10.

### PC10. `num_htlcs` is 0 and HTLC signatures travel in three TLVs

**Statement.** MC1, MC5. **Options.** Keep; or reuse BOLT 2's list.
**Recommendation.** Keep: BOLT 2's 64-byte `htlc_signature` cannot hold a
132-byte P-521 signature or a SHRINCS signature. **If otherwise.**
`CommitmentSigned.lean` and the capacity theorems. **Depends on it.** OP6.

### PC11. `pq_funding_depth` is sent in `pq_channel_keys`

**Statement.** MO2. **Options.** Keep; or read the depth from the first
signature. **Recommendation.** Keep: MO10 must refuse a bad depth at open,
before any signature exists. **If otherwise.** MO2, MO10 and
`PqChannelKeysTlv`. **Depends on it.** OP4, OP5.

### PC12. A retransmission is the stored bytes

**Statement.** A retransmitted `commitment_signed` is the stored bytes, and
the verification nonces for a height do not change (MC8, ME1, KY13).
**Options.** Keep; re-sign as the simple taproot channels BOLT does.
**Recommendation.** Keep. This is OP3 (d): a stateful SHRINCS leaf must not
sign a second time. Blocks the MuSig2 wiring. **If otherwise.** As OP3 (d).

### PC13. The nonce lists keep PR 1330's list form

**Statement.** Types 22 and 62 are lists with one entry per active funding
transaction (MV2). **Options.** Keep; a single nonce. **Recommendation.**
Keep: the list carries the nonces of a splice's second funding transaction
without a new field. Whether a list may be empty is a choice the Lean chain
made (allowed) and the spec should state. **If otherwise.** `NextLocalNonces`
and `NextHybridNonces`. **Depends on it.** OP3 (b), OP4 (splicing).

### PC14. Rule S2 applies to the funding signatures

**Statement.** MF4. **Options.** Keep; or exempt funding. **Recommendation.**
Keep: leaf 0 signs once like any other leaf, and LF1 starts at commitment
0 during funding. **If otherwise.** MF4 only, and a hole in LF2 at leaf 0.

### PC15. The hybrid-leaf closing signatures travel in the closing messages

**Statement.** That both sets are exchanged on close is the owner's ruling;
the fields are R3. **Recommendation.** Keep, as R3.

### PC16. The obscured commitment number uses the 67-byte `payment_basepoint`s

**Statement.** CT2. **Options.** Keep; the 66-byte x-only form.
**Recommendation.** Keep: it is the encoding the points have on the wire
(PC3), which both nodes already hold byte for byte. **If otherwise.** CT2;
the Lean chain takes the factor as an input, so nothing there.

### PC17. `announce_channel` with pq-lightning-gossip; duplicate SHRINCS funding keys refused

**Statement.** MO5 allows the bit when pq-lightning-gossip's gossip is in
use; MO9 refuses equal `pq_funding_key`s. **Options.** Keep; forbid the bit
as PR 1330 does. **Recommendation.** Keep both: the gossip repository exists
to announce these channels, and refusing equal keys defines FO2's order.
**If otherwise.** MO5. **Depends on it.** OP12, OP13.

### PC18. The per-commitment point is the secret times the generator

**Statement.** KY2. **Options.** Keep; or another derivation.
**Recommendation.** Keep, with OP3 (a)'s reading of the 32-byte secret as a
scalar. Blocks key derivation until OP3 (a) is ruled. **If otherwise.** KY2
and BOLT 3's shachain check in MV3.

### PC19. The hybrid leaf scripts

**Statement.** Each key check followed by the matching SHRINCS key check
(KY6, document 3, sections 4.1 to 4.5), in the forms given with the rulings
of 2026-12-11. **Recommendation.** Keep; this rests on OP2.

### PC20. A second MuSig2 session for `funding_hybrid`

**Statement.** Each commitment has two MuSig2 sessions, with nonces in types
58 to 64 ([README, nonces](README.md#nonces)). **Options.** Keep; one
session. **Recommendation.** Keep: under BL6 a signature for `funding_ecc`
is not valid in `funding_hybrid`, so one session cannot serve both leaves.
If the base layer's signature message did not commit to the leaf, one
session would do, and this choice goes with OP1. Blocks the MuSig2 wiring.
**If otherwise.** Types 58 to 64, MC2, MF2, CL2, and the schemas of
`Messages.lean`. **Depends on it.** OP1, OP3.

### PC21. The reserve is 1,024 leaves, and a depth below 11 is refused

**Statement.** LF3, LF4, MO10. **Recommendation.** Keep; this is OP4 (h).

### PC22. `pq_htlc_key` is derived from the seed, the number and a content hash

**Statement.** KY9, the owner's direction to close the gap. **Options.**
Keep; or a random key, stored. **Recommendation.** Keep: a retransmission
gives the same key, and a different commitment at the same number gives a
different key, so no leaf of a per-commitment key signs twice. PT21 extends
the hash to payment points. **If otherwise.** KY9, PT21.

### PC23. The remote node's direct HTLC spends are signed by `pq_payment_key`

**Statement.** KY11, HT3, the owner's direction. **Options.** Keep; a
per-commitment key. **Recommendation.** Keep: these spends happen only on
chain, which is when KY5's fixed keys sign. **If otherwise.** KY11, the
hybrid leaves of HT3 and PT9, `Trees.lean`.

### PC24. Leaf *i* signs the *i*-th HTLC output's second-level transaction

**Statement.** KY8, KY10, MC5. **Options.** Keep; any order.
**Recommendation.** Keep: it is BOLT 2's order of `htlc_signature`, and it
fixes the leaf with no counter. **If otherwise.** KY8, KY10, MC5.

### PC25. Once ECC leaves are disabled, the hybrid closing fields keep their numbers

**Statement.** CL3. **Recommendation.** Keep, as R3.

### PC26. Which unused reserved leaf a node takes is its own choice

**Statement.** LF5. **Options.** Keep; a fixed order. **Recommendation.**
Keep: the peer cannot tell a reserved leaf's use from the signature, so a
rule would not be checkable. **If otherwise.** LF5.

### PC27. The PTLC scripts, the PTLC-claim transaction and the claim leaf

**Statement.** PT7 to PT13. **Recommendation.** Keep; the shared-leaf
question is OP18. **If otherwise.** Document 4, the Lean chain's PTLC
trees and transactions, appendix A, section 5.

### PC28. The hybrid claim leaf holds no SHRINCS key of the owner

**Statement.** PT9. **Options.** Keep; add the owner's key.
**Recommendation.** Keep: under PT1 the owner's SHRINCS signature would
bind nothing, and it would make the owner's per-commitment key sign a second
transaction for the same output. **If otherwise.** PT9 and the claim leaf.

### PC29. PTLC TLV types 66 to 72

**Statement.** PT15, PT18. **Recommendation.** Keep, as placeholders (PC8).

### PC30. The libp521 adaptor encodings, which have no security proof

**Statement.** PT6. **Options.** Keep, with the option conditional on it;
drop PTLCs until a proof exists. **Recommendation.** Keep. The owner's
ruling already makes PTLCs an option, and the option is where the risk is
taken. **If otherwise.** Document 4 as a whole.

### PC31 to PC34

PC31 is R1, PC32 is R2, PC33 is R5 and PC34 is R6, in section 4.

## 6. The items of appendix B, section 3, that carry no number

### 6.1 Amounts, fees, dust, the channel reserve and `max_accepted_htlcs`

**Statement.** The turn protocol leaves these out, and the Go ledger has no
amounts. The Lean ledger model's extension proves `conservation` and also
`negative_balance_reachable`, since no rule bounds what a node offers
([Lean README](../formal/lean/README.md)). The channel reserve in satoshis,
BOLT 2's `channel_reserve_satoshis`, is not the reserve of leaves (LF3), and
no numbered item covers it. The brief for this sheet names it as a blocker.

**Options.** (a) Adopt BOLT 2's and PR 1330's amount rules unchanged: the
channel reserve, the bounds on what a node may offer, and trimming (CT4),
with the dust limit left to OP1 and the parts that act on `update_fee`
dropped, since G3 removes it; (b) write amount rules of this channel
type's own.

**Recommendation.** (a). Nothing in this channel type changes how value
moves; only the scripts and signatures change. The turn protocol makes one
difference that helps: only the holder adds, so the bound on an offer is
checked against one fixed state (argued, not checked). Fees stay as G3 and CT5 have them: no
`update_fee`, zero-fee version 3 transactions, and fees paid by a child
(FC3). `max_accepted_htlcs` is OP6.

**If ruled otherwise.** (b) is new text in document 2 and a new rule in the
ledger. Under (a), the ledger gains amounts and a bound on offers, the TLA+
and P models gain whatever of it they abstract, and the Lean ledger model's
`negative_balance_reachable` should become unreachable under the new rule.

**Depends on it.** OP1 (the dust limit), OP6, OP14.

### 6.2 Shutdown, splicing and the quiescence they need

**Statement.** Appendix B, section 3, lists shutdown, splicing and the
quiescence they need as outside the turn protocol. Cooperative close is
specified in document 2, section 9; splicing is not specified anywhere here,
though OP4 and OP9 lean on it.

**Options.** (a) Take quiescence from the turn itself: a node may start
shutdown or a splice only as the holder of the turn in a resting phase, so
nothing is in flight; (b) adopt BOLT 2's quiescence protocol (`stfu`,
recalled, not re-read) beside the turn.

**Recommendation.** (a). Under the turn protocol one node proposes at a
time, and a holder at rest already has what quiescence gives: no update and
no signature in flight. A second mechanism for the same state would need
its own rules for how it interacts with `yield` and reconnection (argued,
not checked).

**If ruled otherwise.** (b) adds messages and rules to document 1 and a
state to the TLA+ and P models, the ledger and `chanfsm`.

**Depends on it.** OP4 (a splice past the last leaf), OP9 (migration by
splice), OP11 (shutdown).

### 6.3 Two reconnection gaps

**Statement.** What a node does with a command from its owner after it
reconnects and before the peer's `channel_reestablish`, and what it does if
the peer's first message is not `channel_reestablish`. Issues
[#9](https://github.com/Roasbeef/pq-lightning-channels/issues/9) and
[#10](https://github.com/Roasbeef/pq-lightning-channels/issues/10).

**Options.** For the first: (a) refuse the command; (b) queue it. For the
second: (c) fail the channel; (d) ignore the message.

**Recommendation.** (a) and (c), which `chanfsm` and the P model already do:
`chanfsm` refuses the command in its transition table ("No ledger until
reestablished.") and fails the channel on any other first message with
`ErrReestablishFirst`. A restored ledger has nothing to apply a command to
until the peer's message arrives, and BOLT 2 requires `channel_reestablish`
first. Ruling this way is spec text only.

**If ruled otherwise.** (b) adds a queue to `chanfsm`, the P model and the
replay bridge. (d) changes `chanfsm`'s reestablishing state and the P model.

**Depends on it.** Nothing.

## 7. A suggested order

Several items move together, and ruling them in this order avoids ruling one
twice:

1. OP1 and OP2, with PC1, PC2, PC19, PC20 and R2: what the channel asks of
   the base layer. Everything on chain sits on them.
2. OP3 (a) with PC18: the hash to a scalar, which the key-derivation work is
   waiting on.
3. OP3 (b) to (f) with PC12, PC13 and OP7: the MuSig2 flow and where bytes
   are written, which the Go wiring is waiting on.
4. OP6 with R5 and PC33, then section 6.1: the HTLC limit, the HTLC key
   depth and amounts.
5. OP4 with PC21, PC26, R1 and OP5, then OP11 and OP12: the leaves, the
   reserve and what spends them.
6. OP9, then OP18 and OP14: the two states and what changes at the moment.
7. Everything else: R3, R4, R6, R7, the remaining provisional choices, OP8,
   OP10, OP13, OP15 to OP17 and sections 6.2 and 6.3.
