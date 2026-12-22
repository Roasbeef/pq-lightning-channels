---
title: "Spec appendix B: provisional choices and open points"
type: spec
updated: 2026-12-21
sources: [docs/spec/channel.md, docs/spec/turn-protocol.md, docs/wiki/open-questions.md]
---

# Appendix B. Provisional choices and open points

Where the design draft and the rulings are silent and a value is needed, the
specification picks the form nearest to BOLTs pull request 1330 or the simple
taproot channels BOLT and marks it provisional (section 1). What is not settled
is in section 2, and what the turn protocol leaves out in section 3. Section
4 records seven contradictions resolved on 2026-12-12, each provisional until
the owner reviews it. Open point *n* was cited as "open point 17.*n*" before
the split of 2026-12-12.

## 1. Provisional choices

None is a ruling unless the row says so. In the last column, D2, D3 and D4
are documents 2, 3 and 4.

| No. | Choice | Nearest form | Where |
|---:|---|---|---|
| 1 | The output script, leaf hashing, branch hashing and proof are BIP 341's forms without an internal key | simple taproot channels BOLT, and the design draft's size assumptions | BL1 to BL3, BL8 |
| 2 | A hybrid leaf is a PQC leaf in which `OP_CHECKSIG` takes either kind of key, with separate checks | the forms given with the rulings | BL5, FO4 |
| 3 | P-521 keys are 66-byte x-only in scripts and 67-byte compressed on the wire | libp521 drafts | [README, encodings](README.md#encodings) |
| 4 | The two `pq_funding_key`s are ordered as byte strings | BOLT 3's funding key order | FO2 |
| 5 | Every commitment tree is the branch of its ECC half and its hybrid half, with the HTLC revocation leaves at depth 2 | none | CT6, HT1 |
| 6 | `per_commitment_hash` travels where the per-commitment point travels (kept by the owner, 2026-12-11) | BOLT 2 | KY7 |
| 7 | The owner's `local_pq_htlc_key` is sent ahead as `next_pq_htlc_key` (kept by the owner, 2026-12-11), and is derived from a seed and the commitment number alone | BOLT 2's next per-commitment point | KY10 |
| 8 | All TLV type numbers, the reuse of 2, 4 and 22, and in the closing messages of 5, 6, 7, 8 and 22 | simple taproot channels BOLT and PR 1330 | D2 sections 4 and 4.1 |
| 9 | BOLT 2's secp256k1 fields are zero and ignored, and the P-521 and SHRINCS values travel in TLVs | the taproot BOLT's zeroed `signature` | D2 section 4 |
| 10 | `num_htlcs` is 0 and HTLC signatures travel in three TLVs | none | MC1, MC5 |
| 11 | `pq_funding_depth` is sent in `pq_channel_keys` | `pqsig/README.md`, which calls the depth a channel parameter | MO2 |
| 12 | A retransmitted `commitment_signed` is the stored bytes, and the verification nonces for a height do not change | the chansig page's proposed flow | MC8, ME1, KY13 |
| 13 | The nonce lists keep PR 1330's list form | PR 1330 | MV2 |
| 14 | Rule S2 applies to the funding signatures | turn protocol | MF4 |
| 15 | The hybrid-leaf signatures for a closing transaction travel in the closing messages beside the ECC-leaf ones, each transaction's hybrid set as one value in type 45, 46 or 47, with the second session's nonces in types 48 and 62 (that both sets are exchanged is the owner's ruling, not provisional; the fields are resolution 3 of section 4) | the two sessions of `commitment_signed` | CL2 |
| 16 | The obscured commitment number uses the 67-byte `payment_basepoint`s | BOLT 3 | CT2 |
| 17 | `announce_channel` is allowed when pq-lightning-gossip is in use, and duplicate `pq_funding_key`s are refused | none | MO5, MO9 |
| 18 | The per-commitment point is the secret times the P-521 generator | BOLT 3 | KY2 |
| 19 | The hybrid leaf scripts, each key check followed by the matching SHRINCS key check (forms given with the rulings of 2026-12-11; that `funding_hybrid` holds `SHA256(P_agg)` in place of `P_agg` is the owner's ruling of 2026-12-21, not provisional) | PR 1330's version 3 scripts | KY6, D3 sections 4.1 to 4.5 |
| 20 | A second MuSig2 session for `funding_hybrid`, with its own nonces and TLV types 58 to 64 | types 2, 4, 22 and 54 | [README, nonces](README.md#nonces), D2 section 4 |
| 21 | The reserve is 1,024 leaves, and a depth below 11 is refused (the value given with the ruling) | one bottom subtree of the SHRINCS node cache | LF3, LF4, MO10 |
| 22 | `pq_htlc_key` is derived from the seed, the commitment number and a hash of the commitment's contents other than the SHRINCS HTLC keys (the owner's direction to close the gap) | none | KY9 |
| 23 | The remote node's direct HTLC spends are signed by its fixed `pq_payment_key` (the owner's direction) | none | KY11, HT3 |
| 24 | Leaf *i* of each per-commitment HTLC key signs the *i*-th HTLC output's second-level transaction | BOLT 2's order of `htlc_signature` | KY8, KY10, MC5 |
| 25 | Once ECC leaves are disabled, a close carries the hybrid fields of row 15 under the same type numbers and the ECC-leaf fields are absent (until 2026-12-12 this row had the hybrid session take over PR 1330's fields) | the ECC-leaf fields of `commitment_signed`, document 3 rule MD3 | CL3 |
| 26 | Which unused reserved leaf a node takes is its own choice | none | LF5 |
| 27 | The PTLC scripts, the PTLC-claim transaction and its output, and the claim leaf with the two keys in the other order | the HTLC leaves of D3 sections 4.4 and 4.5 | PT7 to PT13 |
| 28 | The hybrid claim leaf holds no SHRINCS key of the owner | none | PT9 |
| 29 | A PTLC travels in `update_add_htlc` and `update_fulfill_htlc` with TLV types 66 and 68, and its claim pre-signatures in types 70 and 72 of `commitment_signed` | row 9 | PT15, PT18 |
| 30 | The pre-signature, adaptor point and adaptor secret encodings are those of the libp521 adaptor draft, which has no security proof | libp521 pull request 2 | PT6 |
| 31 | A stateful commitment signature for commitment *n* uses leaf *n* and no other, and a stateless one, in the cases of LF7 and LF8, uses no leaf (resolution 1 of section 4) | the rulings of 2026-12-07 and 2026-12-11, read together | C4, MC3 |
| 32 | A SHRINCS signature takes the sighash flags of a P-521 signature, so the remote node's SHRINCS signature on a second-level transaction is `SIGHASH_SINGLE\|SIGHASH_ANYONECANPAY` (resolution 2 of section 4) | PR 1330's flags for its HTLC signatures | BL6, HT6, MC5 |
| 33 | The size tables take both per-commitment HTLC keys at depth 7, 128 leaves and 644 bytes a signature (resolution 5 of section 4) | rule KY10, and the 70 HTLCs that fit one message | KY10, appendix A section 1 |
| 34 | `turn_unfinished` is TLV type 74 of `channel_reestablish`, a flag with no value, present when set (resolution 6 of section 4) | BOLT 2's `require_confirmed_inputs`, a TLV with no value (recalled, not re-read) | E2, ME2 |

## 2. Open points

Each entry names the issue that tracks it in
[open questions](../wiki/open-questions.md). An entry with no issue was found
while writing or revising the specification and has not been filed.

1. **The base layer has no BIP text.** Every form in document 3, section 2,
   the opcodes, the sighash flags for SHRINCS signatures (rule BL6 assumes
   they are those of P-521 signatures, and says what fails if they are not),
   whether the signature message commits to the leaf (rule BL6), whether a P-521 check in
   a PQC leaf survives the disabling of ECC leaves (rule BL7), the witness
   program size, the dust limit, and whether a signature can be checked
   against data on the stack, which would remove the per-HTLC signatures.
   Issue [#18](https://github.com/Roasbeef/pq-lightning-channels/issues/18).
2. **Whether a PQC leaf can check both kinds of key.** Every hybrid leaf
   assumes separate checks of a P-521 key and a SHRINCS key in one PQC leaf,
   or else the base layer's own hybrid key type. With a hybrid key type the
   funding leaf, which has one aggregate P-521 key and two SHRINCS keys, would
   need another form. Issue
   [#5](https://github.com/Roasbeef/pq-lightning-channels/issues/5), narrowed
   to this by the two-leaf ruling.
3. **MuSig2 and tweak derivation on P-521, the MuSig2 signatures of
   `commitment_signed`, and the message each signature signs.** The hash to a
   521-bit scalar, where the next nonces travel, how the nonce seed is
   derived, where the outgoing signature bytes are persisted, and `chansig`'s
   placeholder tag and deterministic nonce. The earlier question of which leaf
   one partial signature serves is answered: there is one for each leaf.
   Issues [#8](https://github.com/Roasbeef/pq-lightning-channels/issues/8) and
   [#16](https://github.com/Roasbeef/pq-lightning-channels/issues/16).
4. **Past the last usable leaf, and the leaf index after a splice.** Both a
   splice and stateless signing are allowed. The mechanism of each is open.
   Issues [#3](https://github.com/Roasbeef/pq-lightning-channels/issues/3) and
   [#2](https://github.com/Roasbeef/pq-lightning-channels/issues/2). Which
   depths a node must accept, and whether 1,024 is the right reserve, have no
   issue.
5. **The receiver-side leaf check** as a rule, how a stateless signature is
   tied to its height, and whether a receiver should refuse a commitment
   signature that names a reserved leaf. Issue
   [#11](https://github.com/Roasbeef/pq-lightning-channels/issues/11). The
   stateless path is unreachable in the reference code: issue
   [#24](https://github.com/Roasbeef/pq-lightning-channels/issues/24).
6. **`max_accepted_htlcs` against the message size**, or splitting
   `commitment_signed`. Issue
   [#20](https://github.com/Roasbeef/pq-lightning-channels/issues/20). The
   size limit of the commitment transaction itself (rule FC5) has no issue.
7. **A lost write before an unreceived `commitment_signed`**, and that nothing
   in production code enforces persist-before-sign. The reasoning in the design
   draft's ["Leaf reuse and the hybrid
   leaf"](../design.md#leaf-reuse-and-the-hybrid-leaf) bears on how much a
   reused leaf costs, and does not close either. Issues
   [#6](https://github.com/Roasbeef/pq-lightning-channels/issues/6) and
   [#26](https://github.com/Roasbeef/pq-lightning-channels/issues/26).
8. **Data loss recovery and forwarding.** Issue
   [#13](https://github.com/Roasbeef/pq-lightning-channels/issues/13).
9. **The feature bit, the migration of existing channels, and how the two
   nodes agree that ECC leaves are disabled.** Splicing is not specified here.
   Issues [#21](https://github.com/Roasbeef/pq-lightning-channels/issues/21)
   and [#15](https://github.com/Roasbeef/pq-lightning-channels/issues/15),
   whose question about modes is now this one about the two states.
   `chansig` implements only the state with ECC leaves enabled.
10. **Where the P-521 and SHRINCS keys travel**: TLVs beside zeroed BOLT 2
    fields, as here, or new messages. No issue.
11. **The cap on closing signatures in one close**, what a node does when it
    is reached, and who pays for a closee's stateless signature. No issue.
12. **How a stateful `pq_funding_key` signs a channel announcement.** The
    reserve is not assigned to it here. Issue
    [#1](https://github.com/Roasbeef/pq-lightning-channels/issues/1).
13. **pq-lightning-gossip's funding-key proof** is stated against three
    funding leaves and needs revising for two. Since the owner's ruling of
    2026-12-21 FO3 gives it what gossip's ADR-004 needs: `funding_hybrid`
    commits to `SHA256(P_agg)`, so the root can be rebuilt without a P-521
    funding key ([document 3, section
    3](03-transactions-and-scripts.md#3-the-funding-output)). Two parts of
    issue [#83](https://github.com/Roasbeef/pq-lightning-channels/issues/83)
    are open here: which reserved leaves of `pq_funding_key` sign an
    announcement (point 12), and whether every splice must use fresh
    `funding_pubkey`s. Gossip's proof needs it, since a splice spends the old
    funding output and either leaf publishes `P_agg`; the issue as filed names
    only a spend through `funding_ecc`.
14. **Fee bumping once ECC leaves are disabled.** Issue
    [#19](https://github.com/Roasbeef/pq-lightning-channels/issues/19).
15. **Whether a per-commitment HTLC key may reuse one stateless component**
    across commitments. Issue
    [#17](https://github.com/Roasbeef/pq-lightning-channels/issues/17).
16. **Watchtowers.** A tower needs a justice transaction signed in advance for
    each revoked state, so `pq_revocation_key` would sign once per update
    (design draft, "Watchtowers"). Not specified here. No issue.
17. **The latency of a turn with real signatures**, which now include two
    MuSig2 sessions and three signatures for each HTLC. Issues
    [#4](https://github.com/Roasbeef/pq-lightning-channels/issues/4) and
    [#12](https://github.com/Roasbeef/pq-lightning-channels/issues/12).
18. **PTLCs.** The adaptor signature on P-521 is a libp521 draft with no
    security proof. What a node does with a PTLC offered after it holds ECC
    leaves to be disabled, whether pending PTLCs must be resolved before that
    moment, how the point and the per-hop tweak travel in the onion, and
    whether one shared two-key leaf should replace the timeout and claim
    leaves of an offered PTLC. No issue.

## 3. Not specified by the turn protocol

[Document 1](01-turn-protocol.md), section 11, leaves these out.

- Fees, amounts, dust, reserve and `max_accepted_htlcs`. The ledger has no
  amounts.
- The contents and sizes of the two sets of signatures in `commitment_signed`,
  and the per-commitment `pq_htlc_key`. [Document
  2](02-funding-and-messages.md#6-commitment_signed) specifies them.
- Data loss recovery: BOLT 2's `your_last_per_commitment_secret` and
  `my_current_per_commitment_point`. A node that finds its state behind the
  peer's fails the channel under rule E7 (open point 8).
- Shutdown, splicing and the quiescence they need.
- The end of a `pq_funding_key` tree, after which the channel splices to
  fresh keys or signs statelessly (design doc, "The funding key's budget";
  rules LF7 to LF9; open point 4).
- Forwarding (P9).
- The receiver-side leaf check. `pqsig.Verify` now checks that the leaf
  named in a stateful signature is the leaf for the commitment number: the
  depth and the leaf index must equal the expected depth and the height, in
  the form the SHRINCS encoding of btcd pull request 2707 allows (see
  `pqsig/README.md`). What stays open is whether the specification states the
  check as a rule, which depends on the encoding becoming final, and how a
  stateless signature, which names no leaf, is tied to its height (open point
  5). There is no index to track: rule C7 accepts only the receiver's next
  height, so it never accepts two messages under one leaf of the peer's key.
- **Open point, not a rule: a local command during reconnection.** What a
  node does with a command from its owner (add, fulfill, fail, sign or
  request the turn) given after it reconnects and before it receives the
  peer's `channel_reestablish`. The state machine (`chanfsm`) and the P model
  both refuse it. The ledger has no state for it, since a restored node has
  no ledger to ask until the peer's message arrives.
- **Open point, not a rule: a first message that is not
  `channel_reestablish`.** What a node does if, after reconnecting, the
  peer's first message is anything else. BOLT 2 requires
  `channel_reestablish` first. The state machine (`chanfsm`, with
  `ErrReestablishFirst`) and the P model both fail the channel.
- The latency cost of turn taking, and whether an idle holder should hand
  the turn back unasked (document 1, section 9, point 5; open point 17). Not
  measured.

## 4. Resolutions of 2026-12-12

Seven contradictions in the specification were resolved on 2026-12-12, at the
owner's request that they be resolved and the reasons written down for
review. None of the seven is an owner's ruling. Each is provisional until the
owner has reviewed it, and each entry says what undoing it would take. Where a
resolution reads two rulings together, the rulings are cited and the reading
is this document's.

The rule identifiers did not change: a script compared the identifiers of the
specification before and after and found the same 181. Against the text
before the split of 2026-12-12 it reports fifteen more rule bodies as
changed: BL6, C4, CL1, CL2, CL3, E2, HT6, KY10, LF6, LF8, MC3, MC5, ME2, SG2
and U4. LF7 changed too; the script already counted it, for a
cross-reference the split had changed. No Go code and no TLA+, P or Lean ledger model
changed. The Lean package on btclean changed with resolutions 3 to 6, and
`make chain` passes.

### 4.1 Signing commitment *n* with leaf *n*

**The contradiction.** Rules C4 and MC3 said a node MUST sign commitment *n*
with leaf *n* of its `pq_funding_key`, with no exception. Rule LF8 says a
node that has lost its counter MUST sign statelessly, and rule LF7 allows
stateless signing past the last usable leaf. A stateless SHRINCS signature
has no leaf, so a node under LF8 could not obey C4.

**The resolution.** C4 and MC3 bind a stateful signature: a stateful
signature for commitment *n* uses leaf *n* and no other leaf. They name LF7
and LF8 as the two cases in which the signature is stateless and so uses no
leaf. LF7 and LF8 point back, and LF8 says that the counter of
`pq_funding_key` is the node's record of the leaves it has released, which
is the commitments it has signed and the reserve. Provisional choice 31.

**The reasons.** Both sides are owner's rulings: the leaf index of
2026-12-07, and stateless signing after lost state and past the last leaf of
2026-12-11. The later rulings speak of the funding key by name, so they
cannot be read as leaving C4 untouched. The purpose of C4 is that no leaf
signs twice (property P4), and a signature with no leaf cannot break that.
The exact-replay half of C4 applies to a stateless signature unchanged.

**The alternatives.** Keeping C4 without exception and limiting LF7 and LF8
to the other keys and the reserve was rejected: the ruling allows stateless
signing past the last leaf of the funding key, and a node that cannot trust
its record would otherwise have to stop or reuse a leaf. Dropping the leaf
rule in favour of "any unused leaf" was rejected: it would bring back the
separate counter that the ruling of 2026-12-07 removed.

**What it changed.** C4, the message table and the term "leaf" in document
1; MC3, LF7 and LF8 in document 2; SG2 and the signed-fields table in
document 3; the wiki page on the commitment number. No number changed. The
models take every signature to be stateful, so they are still models of the
stateful case, and that P4 and P5 hold with a stateless signature is argued
in prose only. To implement it, `chanfsm` would have to ask `pqsig` for a
stateless signature in the two cases, `pqsig.Sign` would have to know the
reserve, and a verifier would have to tie a stateless signature to its
height (open point 5). To model it, the TLA+, P and Lean models would need a
signature kind, and `NoLeafReuse` would count stateful signatures only.

**Undoing it.** Easy. It is wording in five rules, with no wire format, size
or code behind it.

### 4.2 Sighash flags for SHRINCS signatures

**The contradiction.** Rule MC5 put `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` on
the SHRINCS signature of a second-level transaction. Rule BL6 said the
sighash flags of SHRINCS signatures are unknown.

**The resolution.** BL6 assumes that a SHRINCS signature takes a sighash
flag as a P-521 signature does, with the same meaning. MC5 and HT6 cite that
assumption for the SHRINCS signature. Open point 1 keeps the question open,
and BL6 says what fails if the base layer decides otherwise. Provisional
choice 32.

**The reasons.** The base layer has no BIP text, so every form in document
3, section 2, is an assumption, and this adds one more in the same place. The
channel needs the flag: a second-level transaction pays no fee (rule HT4), so
the node that broadcasts it adds an input, and a signature of the remote node
over the whole transaction would forbid that. The remote node's P-521
signature in the same leaf already has the flag by PR 1330, and the SHRINCS
signature beside it has to allow the same additions to the transaction, or
the pair cannot be used.

**The alternatives.** Leaving MC5 silent on the SHRINCS signature was
rejected, since the rule would then not say what the signature signs. Having
the SHRINCS signature sign the whole transaction was rejected, since nothing
in the specification then pays the fee of a second-level transaction spent
through a hybrid leaf; that would need an anchor on the second-level
transaction, which is a larger change than an assumption.

**What it changed.** BL6 and HT6 in document 3, MC5 in document 2, open
point 1, the design draft's open questions, the wiki's open questions. No
number, no wire format, no code.

**Undoing it.** Easy as text. If the base layer gives SHRINCS signatures no
such flag, the consequence is not wording: the second level needs another way
to pay fees.

### 4.3 The fields of the closing messages

**The contradiction.** Rule CL1 put the signature of `closing_complete` in PR
1330's types 5 to 7 and `next_closee_nonce` in type 22. The TLV table listed
22 only as `next_local_nonces`, 6 only as a `partial_signature` of
`closing_sig`, had no 5 or 7, and never named `closing_complete`. Rule CL2,
from the owner's ruling of 2026-12-11 that hybrid-leaf signatures are
exchanged on close, said its fields had no type numbers.

**The resolution.** A type number is scoped to one message's stream, as it is
in PR 1330, where 22 is one field in `revoke_and_ack` and another in
`closing_sig`. Document 2 has a new section 4.1 with a table for each of
`shutdown`, `closing_complete` and `closing_sig`. The ECC-leaf fields keep PR
1330's numbers, and each hybrid field is the number of its ECC-leaf field
plus 40: `shutdown_hybrid_nonce` (48), a hybrid set for each of the three
closing transactions (45, 46, 47) and `next_closee_hybrid_nonce` (62). A
hybrid set is one TLV value: the MuSig2 partial signature for
`funding_hybrid`, the closer's nonce when the closer sends it, and then the
SHRINCS signature to the end of the value. Row 6 of the main table is gone.
Once ECC leaves are disabled the ECC-leaf fields are absent and the hybrid
fields keep their numbers. Provisional choices 8, 15 and 25.

**The reasons.** The ruling fixes that both sets are exchanged; only the
bytes were missing. A separate number for each hybrid field follows
`commitment_signed`, whose hybrid fields are types 58 to 64 beside 2 to 54,
so rule MD3 reads the same for every message: when ECC leaves are disabled
the ECC-leaf fields are absent. One value for the set makes it impossible to
send a partial signature without its SHRINCS signature. A fixed offset keeps
the three transactions of PR 1330 recognisable.

**The alternatives.** Carrying the hybrid set inside types 5 to 7, as a
longer value, was rejected: the ECC-leaf fields could then not be dropped
without changing the meaning of a type. Two fields for each transaction, one
for the partial signature and one for the SHRINCS signature, was rejected: it
doubles the fields and admits a half-sent set. The earlier provisional choice
25, in which the hybrid session takes over PR 1330's fields once ECC leaves
are disabled, was replaced: the same number would then mean a 200-byte value
before and a longer one after. PR 1330's general type 6, `partial_signature`, is
named in no message of its diff (searched on 2026-12-12) and was dropped
from the table.

**What it changed.** Section 4 and the new section 4.1 of document 2, rules
CL1 to CL3, the rule map, provisional choices 8, 15 and 25. With an 854-byte
SHRINCS signature a closer's hybrid set is 1,054 bytes and a closee's 920;
stateless, 5,977 and 5,843. In the Lean package: `HybridCloserSig` and
`HybridCloseeSig` with both laws and their lengths, the schemas
`ShutdownTlvs`, `ClosingCompleteTlvs` and `ClosingSigTlvs`, examples, the
axiom audit and the README. The Lean field `PartialSignature` (type 6) was
removed. In the Lean schemas each signature field of a closing message is
optional on its own; that a transaction's two sets come together is a rule
of CL2 that the codec does not check. No Go code builds a message, so none
changed.

**Undoing it.** Moderate. The numbers are placeholders and cost nothing to
change. The layout, one value for the set, is in three Lean schemas and two
value codecs, which would be rewritten.

### 4.4 The size of a stateful SHRINCS signature

**The contradiction.** The commitment signature was "about 855" bytes in the
signed-fields table and rule LF6, 853 in the size tables and the Lean
theorems, and 854 as `pqsig` measured it at depth 20.

**The resolution.** One formula, stated in the README under "Encodings": a
stateful signature of a balanced tree of depth *d* is 531 + ceil(*d*/8) +
16*d* bytes. Every document uses 854 at depth 20 and 644 at depth 7.

**The reasons.** The three figures had one cause. The signature holds its
leaf index in ceil(*d*/8) bytes. The design draft's 533 + 16*d* counted two
index bytes at every depth, which is exact only from depth 9 to 16, and gave
853 at depth 20, where the index takes three, and 645 at depth 7, where it
takes one. "About 855" was that figure rounded. The formula is the encoding
of btcd pull request 2707: `TestSignatureSize` in `pqsig` checks it at depths
1, 4, 8, 9, 10 and 12, a run on 2026-12-12 measured it at depths 2, 7, 16, 17
and 20 (one run, an Apple M4 Max, a test not kept in the repository), and its
values at depths 1 and 255 are the 548 and 4,619 of the SHRINCS
specification's range. The measurement includes every byte of the signature
and no length prefix. The copy of the SHRINCS specification that was to be
consulted was not found, so its own statement of the layout was not read.

**The alternatives.** Keeping 853 because the Lean theorems used it was
rejected: no signature has that size. Keeping "about" was rejected: the size
tables add these figures to the byte.

**What it changed.** The README's encodings; LF6; the signed-fields table of
document 3 and the sentence under it; appendix A throughout; the design
draft; two wiki pages. The funding spend through the hybrid leaf went from
2,049 to 2,051 bytes of witness, a cooperative close through it from 650 to
651 vB, and the commitment from 663 to 664. (The ruling of 2026-12-21 on
`funding_hybrid` has since made them 2,087, 660 and 673.) In `commitment_signed` each HTLC adds 910
bytes, was 911, and the rest is 1,424, was 1,423; 70 HTLCs still fit, in
65,124 bytes, and 54 PTLCs the sender offered, in 65,044. The Lean theorems
of `Sizes.lean` are restated for 854 and 644, and `csLen_htlcs_855` and
`htlc_capacity_855`, which carried 855 beside 853, are removed, since
`csLen_htlcs_general` holds for any size. `pqsig` already had 854.

**Undoing it.** Easy but wide: two constants in the Lean theorems and in the
script that makes the witness tables, then the figures that follow.

### 4.5 The depth of the owner's HTLC key

**The contradiction.** Rule KY10 sizes the owner's per-commitment HTLC key
for `max_accepted_htlcs`. The witness tables took the owner's signature as
565 bytes, which by the old formula is a tree of depth 2 and four leaves.

**The resolution.** The tables take both per-commitment HTLC keys, the
owner's and the remote node's, at depth 7: 128 leaves, and 644 bytes a
signature. KY10 now states the leaf count it implies, the sum of the two
nodes' limits, and that at 114 in each direction this is 228 leaves and
depth 8. Appendix A says which case its tables take and why. Provisional
choice 33.

**The reasons.** The 565 came from an earlier edition and no rule gives it.
The owner fixes its key before it knows the commitment's contents, so it
cannot use a tree smaller than its limits require. Depth 7 is what the
remote node's signature already used, it covers the 70 HTLCs that fit one
`commitment_signed`, and a larger figure errs on the safe side for a fee
estimate.

**The alternatives.** Depth 8 for the owner's key, 660 bytes, is what the
upper limit of rule MO6 gives, and it was the runner-up. It lost because the
tables would then assume more HTLCs than one message carries while open point
6 has not settled the limit, and because the remote node's key, sized by the
same commitment, would need depth 8 too. Keeping 565 with a note was
rejected: the appendix and KY10 would still disagree.

**What it changed.** KY10; appendix A, sections 1, 2 and 5; the design
draft's tables; the wiki's PTLC page. A second-level transaction through the
hybrid leaf carries 1,552 bytes of signatures, was 1,474: the HTLC-timeout
witness is 1,896 bytes, was 1,818, and the HTLC-success witness 1,970, was
1,892; the PTLC-timeout and PTLC-success witnesses are 1,896, were 1,818.
These were recomputed by the script, which was first checked to give every
figure of the earlier tables from the earlier sizes. The script is still not
in the repository. No Lean theorem depends on the owner's key.

**Undoing it.** Easy. One constant in the script, six table rows in two
documents, and one sentence of KY10.

### 4.6 The type of `turn_unfinished`

**The contradiction.** Rule E2 has `channel_reestablish` carry a TLV
`turn_unfinished`, and it had no type number and was not in the TLV table,
so the Lean codec left it out.

**The resolution.** `turn_unfinished` is type 74 of `channel_reestablish`, a
flag: a record with a value of no bytes, present when the flag is set and
absent when it is not. A receiver fails the channel if it is present with a
value (rule ME2). Provisional choice 34.

**The reasons.** The field is one bit. A TLV with no value is how BOLT 2
carries `require_confirmed_inputs` (recalled, not re-read), and it has one
encoding for each state, where a one-byte value would need a rule for the
other 254 values. The number is the next free even number after document 4's
72. It is even because a node that does not know the field cannot apply
rules E3 to E6: without it both nodes can hold the turn (mutant
`MutNoTurnBit`).

**The alternatives.** A one-byte boolean was rejected for the extra rule it
needs. An odd type was rejected because a peer could then ignore it. A new
fixed field of the message was rejected because every other value this
channel type adds is a TLV (open point 10 asks whether that should change).

**What it changed.** E2 and the message table of document 1; the TLV table,
section 8 and ME2 of document 2; the wiki's reconnection page. In the Lean
package, a flag value with both laws, the field `TurnUnfinished`, and
`ChannelReestablishTlvs` with the flag, two bytes on the wire when set. The
ledger, `chanfsm` and the models hold the flag as a boolean and did not
change.

**Undoing it.** Easy. One number and one field of one Lean schema.

### 4.7 The citation in rule U4

**The contradiction.** Rule U4 cited section 9 of document 1 for the
statement that PR 867 would have a holder ignore an update it receives.
Nothing in section 9 covered that.

**The resolution.** Section 1 quotes the fragment of PR 867 that U4 replaces,
point 2 of section 9 states the receiver's side and lists U4, and U4 cites
both. U4 also states PR 867's rule in full: the holder ignores the update if
it has started its own turn, and otherwise yields and processes it.

**The reasons.** The rule was right and the citation was wrong. PR 867's
diff, read again on 2026-12-12, has both cases, and U4 named one.

**The alternatives.** Dropping the reference to PR 867 from U4 was rejected:
the rule is a departure from the source and should say so. Adding a tenth
point to section 9 was rejected: point 2 already settles the sender's side
of the same question.

**What it changed.** Section 1, rule U4 and row 2 of section 9 in document
1, and point 2 of the design draft's "Points the turn protocol settles". No
behaviour: the ledger, `chanfsm` and the models already fail the channel.

**Undoing it.** Easy. It is three sentences.
