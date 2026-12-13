---
title: "Spec appendix B: provisional choices and open points"
type: spec
updated: 2026-12-12
sources: [docs/spec/channel.md, docs/spec/turn-protocol.md, docs/wiki/open-questions.md]
---

# Appendix B. Provisional choices and open points

Where the design draft and the rulings are silent and a value is needed, the
specification picks the form nearest to BOLTs pull request 1330 or the simple
taproot channels BOLT and marks it provisional (section 1). What is not settled
is in section 2, and what the turn protocol leaves out in section 3. Open
point *n* was cited as "open point 17.*n*" before the split of 2026-12-12.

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
| 19 | The hybrid leaf scripts, each key check followed by the matching SHRINCS key check (forms given with the rulings of 2026-12-11) | PR 1330's version 3 scripts | KY6, D3 sections 4.1 to 4.5 |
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
   whose question about modes is now this one about the two states and about
   the three modes `chansig` still has.
10. **Where the P-521 and SHRINCS keys travel**: TLVs beside zeroed BOLT 2
    fields, as here, or new messages. No issue.
11. **The cap on closing signatures in one close**, what a node does when it
    is reached, and who pays for a closee's stateless signature. No issue.
12. **How a stateful `pq_funding_key` signs a channel announcement.** The
    reserve is not assigned to it here. Issue
    [#1](https://github.com/Roasbeef/pq-lightning-channels/issues/1).
13. **pq-lightning-gossip's funding-key proof** is stated against three
    funding leaves and needs revising for two. It is another repository. No
    issue here.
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
