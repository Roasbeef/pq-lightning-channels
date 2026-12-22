---
title: Open questions
type: questions
updated: 2026-12-21
sources: [docs/formal/chain/README.md, docs/formal/lean/README.md, docs/design.md, docs/spec/README.md, docs/next.md, docs/stack-handoff.md, docs/spec/01-turn-protocol.md, chanfsm/README.md, chansig/README.md, pqsig/README.md, pmodel/README.md, pqsig/closing.go]
---

# Open questions

What has not been decided, built or verified, each entry self-contained so it
can be filed as an issue. For what has, start at the [overview](overview.md).
An entry says what it blocks, where it is discussed and which issue tracks it. When one is settled, move the answer to the page it belongs on and
delete the entry here.

## Tracked as issues

**How does a stateful pq_funding_key sign a channel announcement?**

Leaf n signs commitment number n and there is no separate counter, so an announcement signed by the SHRINCS funding key has no commitment number to sign under, and so no leaf. Three options have been seen and none chosen: sign the announcement statelessly (14,083 bytes for `channel_announcement_2` against 4,107 with stateful funding signatures, by the gossip size script), use P-521 funding signatures only for announcements until a later phase, or reserve leaves for signatures that are not commitments. The owner's ruling of 2026-12-11 makes a reserve of the top leaves of each funding key for closing signatures and for a node's own commitment at broadcast; it is not assigned to announcements.

Blocks: SHRINCS funding signatures on announcements in pq-lightning-gossip. Discussed in: the issue; [the commitment number is the leaf](concepts/commitment-number-is-leaf.md); [funding tree](concepts/funding-tree.md). Tracked in [#1](https://github.com/Roasbeef/pq-lightning-channels/issues/1).

**Leaf index after a splice to fresh funding keys**

Commitment numbers continue across a splice while a fresh tree starts at leaf 0, so the mapping needs an offset fixed at the splice or another rule. That commitment numbers continue was recalled, not re-read from the splicing text.

Blocks: any text on splicing as the way out of an exhausted tree. Discussed in: [design.md](../design.md) (open questions), [next.md](../next.md) (open points). Tracked in [#2](https://github.com/Roasbeef/pq-lightning-channels/issues/2).

**The end of a funding key's tree is unspecified**

A balanced tree of depth d has 2^d leaves, about a million at depth 20, and by the owner's ruling of 2026-12-11 the top R of them (provisionally 1,024) are a reserve, so commitment numbers stop at 2^d - R. The same ruling allows both ways on: a splice to fresh funding keys, or stateless signing. The mechanism of each is open: nothing in the turn protocol, the TLA+ model or the ledger bounds the commitment number or says who decides or how the peer learns of it, and the code has no reserve. `pqsig` refuses to sign past the last leaf and makes the stateless path an explicit call, so for now the choice is the caller's.

The deterministic simulation test found what the code does today (`TestSimulationLastLeaf` pins it): the holder signs the last leaf, and at the next height the signer returns its error before anything is sent. The machine has already persisted the turn, so it stays in `Signed`, and after a reconnection it replays the turn and fails to sign again. The channel neither advances nor fails, and the peer waits. That is a record of behaviour, not a ruling.

Blocks: a channel that lives past 2^d commitments. Discussed in: [spec](../spec/01-turn-protocol.md) section 11; [design.md](../design.md). Tracked in [#3](https://github.com/Roasbeef/pq-lightning-channels/issues/3).

**Stateful SHRINCS signing recomputes the tree on every signature**

The implementation in btcd pull request 2707 computed the authentication path from scratch on each stateful signature: 7.1 ms at depth 8, 28 ms at depth 10 and 127 ms at depth 12 in `pqsig`, and 55.2 s for one signature at depth 20 in a separate single run. The issue's first option, cached tree nodes in the library, is done in that pull request, and `pqsig` generates every key with the cache. A signature then takes tens of microseconds, except the first in each 1,024-leaf bottom subtree, which rebuilds the subtree (52 ms at worst at depth 20, one run). What remains open is what the cache costs a node to hold across a restart and at depth 20 (key generation took 8.36 s there), and the other options in the issue. See [cost of signing](concepts/cost-of-signing.md).

Blocks: a latency figure for turn taking with real signatures at depth 20. Discussed in: [cost of signing](concepts/cost-of-signing.md). Tracked in [#4](https://github.com/Roasbeef/pq-lightning-channels/issues/4).

**Can a PQC leaf check both kinds of key?**

The owner's rulings of 2026-12-11 answered the earlier form of this question, when a channel spends through the leaf that needs both kinds of signature: the SHRINCS-only leaf is gone, the funding tree has a P-521 MuSig2 leaf and a hybrid leaf, and every other output has ECC leaves and hybrid leaves. What remains is the assumption every hybrid leaf makes, that one PQC leaf can check a P-521 key and a SHRINCS key with separate checks, which the base layer has not specified. If the base layer gives its own hybrid key type instead, the scripts take that form, and the funding leaf, with one aggregate P-521 key and two SHRINCS keys, needs another shape.

Blocks: every hybrid leaf script. Discussed in: [design.md](../design.md) (the funding output, open questions); [funding tree](concepts/funding-tree.md); [signature modes](concepts/signature-modes.md). Tracked in [#5](https://github.com/Roasbeef/pq-lightning-channels/issues/5).

**A lost write before an unreceived commitment_signed is not detected**

Dropping the separate leaf counter relied on `channel_reestablish` stopping a node that is behind its peer from signing. That does not cover losing only the write made just before a `commitment_signed` the peer never received: both nodes agree on the counters, and the node can sign the same commitment number again over different updates, which reuses a one-time leaf. The spec states the assumption that a completed write is never lost (rule S2). The question is whether that is acceptable for a one-time signature or whether something cheap, such as a write-ahead marker on separate storage, should be required.

The rulings of 2026-12-11 lower what a reused leaf costs, by an argument and not a proof: with no leaf spent by SHRINCS signatures alone, a reused SHRINCS leaf does not by itself let the peer spend, because the hybrid leaf also needs a P-521 signature the peer cannot make alone. That holds only while P-521 is unbroken, so the persist rules stay and the question stands.

Blocks: relying on stateful signing without a storage assumption. Discussed in: [spec](../spec/01-turn-protocol.md) rule S2 and its explanation. Tracked in [#6](https://github.com/Roasbeef/pq-lightning-channels/issues/6).

**Fold P4 (NoLeafReuse) into P5 (ExactReplay)?**

With the leaf index equal to the commitment number, P4 is implied by P5 in the TLA+ model, the ledger harness and the P model, since every signature is by the peer of the commitment's owner. Both names are kept because the rule map and the mutant tables name `NoLeafReuse`. Decide whether to keep two names for one property.

Blocks: nothing; it is a cleanup of the spec, the model and the harness. Discussed in: [spec](../spec/01-turn-protocol.md) properties; `tla/TurnProtocol.tla`; `ledger/harness_test.go`. Tracked in [#7](https://github.com/Roasbeef/pq-lightning-channels/issues/7).

**What a node does with a local command between reconnecting and the peer's channel_reestablish**

The spec does not say. `chanfsm` refuses add, fulfill, fail, sign and request while disconnected and while reestablishing ("no ledger until reestablished"), and the P model refuses them too. Whether the spec should require a refusal, or queue the command, is open.

Blocks: a complete reconnection section in the spec. Discussed in: [spec](../spec/01-turn-protocol.md) section 11; [chanfsm README](../../chanfsm/README.md); [reconnection](concepts/reconnection.md). The replay bridge maps the two sides' refusals and counts 44 of them in its recorded traces ([P model](implementation/pmodel.md)). Tracked in [#9](https://github.com/Roasbeef/pq-lightning-channels/issues/9).

**What a node does if the peer's first message is not channel_reestablish**

BOLT 2 requires `channel_reestablish` first, and a restored ledger has no way to take any other message. `chanfsm` fails the channel with `ErrReestablishFirst` and the P model does the same, but the spec is silent.

Blocks: the same section. Discussed in: [spec](../spec/01-turn-protocol.md) section 11; [chanfsm README](../../chanfsm/README.md) (what is not covered). Tracked in [#10](https://github.com/Roasbeef/pq-lightning-channels/issues/10).

**What remains of the receiver-side leaf check**

`pqsig.Verify` now checks that the leaf named in a stateful signature equals the commitment's height, in the form the SHRINCS encoding of btcd pull request 2707 allows. That check is in `pqsig`, not in the ledger or the state machine, and no spec rule requires it. A stateless signature has no leaf, so it is tied to its height only by the message `chansig` signs. Whether the spec should state both as rules is open.

Blocks: a spec rule for the check; any change of SHRINCS encoding. Discussed in: [spec](../spec/01-turn-protocol.md) section 11; [pqsig](implementation/pqsig.md). Tracked in [#11](https://github.com/Roasbeef/pq-lightning-channels/issues/11).

**The latency of turn taking, and whether an idle holder should yield unasked**

An idle holder keeps the turn until asked (an interim ruling, turn protocol section 9, point 5), so a node that does not hold the turn pays one round trip before it can send. Nothing has measured this, and real signing times add to every turn ([cost of signing](concepts/cost-of-signing.md)).

Blocks: fixing the spec's point 5. Discussed in: [spec](../spec/01-turn-protocol.md) sections 9 and 11; [next.md](../next.md). Tracked in [#12](https://github.com/Roasbeef/pq-lightning-channels/issues/12).

**Forwarding (P9) and data loss recovery**

The ledger does not say which updates are locked in on which transition; under turn taking the non-holder learns that the holder's updates are locked in on the final `revoke_and_ack`. Data loss recovery, BOLT 2's `your_last_per_commitment_secret`, is not implemented: the ledger fails the channel where BOLT 2 would recover. The `Failed` state is not persisted, so a restarted node forgets that its channel failed.

Blocks: any use of the machine in a real node. Discussed in: [next.md](../next.md); [spec](../spec/01-turn-protocol.md) section 11; [chanfsm](implementation/chanfsm.md). Tracked in [#13](https://github.com/Roasbeef/pq-lightning-channels/issues/13).

**Liveness is checked only with one HTLC id per node**

TLC checks liveness with one id and three faults. A run at two ids was not attempted; the safety run at that bound has 16,515,010 distinct states and took 452 seconds in the last recorded run. The P model checks liveness only as a drain at the end of each bounded run.

Blocks: confidence in turn liveness (P7) beyond one HTLC per node. Discussed in: [tla/README.md](../../tla/README.md); [verification layers](concepts/verification-layers.md). Tracked in [#14](https://github.com/Roasbeef/pq-lightning-channels/issues/14).

**The ECC half as a MuSig2 partial signature, and MuSig2 on P-521**

`chansig` now makes the spec's two MuSig2 partial signatures on P-521, one for each funding leaf with its own nonces, over an untweaked aggregate key, with libp521 (pinned at commit b14f9b7) doing the arithmetic. What is still open: the messages are stand-ins for the BIP 341 signature hashes; the nonce exchange is in the spec's `channel_ready`, `revoke_and_ack` and `channel_reestablish` but not in the state machine's messages, so the simulation passes nonces outside them; how the nonce seed is derived; and whether a guard for the owner's one-completion-per-height rule (KY12) is worth durable state. `chansig` derives the signing nonce deterministically from the message and the peer's nonce, which departs from KY13 and MC2 as worded and is not ruled on. MuSig2 on P-521 is libp521's experimental, unreviewed draft; the 521-bit group order is awkward for nonce and challenge derivation, which the draft handles by expanding SHAKE256 output. The Lean package builds the funding key with libp521's key aggregation and states the nonce flow over its session functions for one node, with the nonce seed derivation as a parameter ([P-521 in the Lean package](implementation/p521-lean.md)).

Blocks: real signature hashes and the nonce fields in the state machine's messages. Discussed in: [design.md](../design.md); [chansig](implementation/chansig.md); [signature modes](concepts/signature-modes.md). Tracked in [#8](https://github.com/Roasbeef/pq-lightning-channels/issues/8).

**How the two nodes agree that ECC leaves are disabled**

The owner's rulings of 2026-12-11 replaced the three signature modes with two states of one channel: ECC leaves enabled, when both sets of signatures are exchanged, and ECC leaves disabled, when only the hybrid-leaf signatures are. No document says how the two nodes agree on the moment of the change or what they do on disagreement. Since 2026-12-14 `chansig` has no modes: it always makes and checks both partial signatures and the SHRINCS signature, which is the enabled state, and has no way to leave out the `funding_ecc` signature.

Blocks: stating the change of state as rules; the disabled state in `chansig`. Discussed in: [signature modes](concepts/signature-modes.md); [chansig README](../../chansig/README.md). Tracked in [#15](https://github.com/Roasbeef/pq-lightning-channels/issues/15).

**The nonce tags and the deterministic signing nonce**

`chansig` signs the caller's two messages as given, and the tags of its two nonce hashes (`pq-lightning-channels/chansig/verification-nonce/v0` and `.../signing-nonce/v0`) are placeholders. Its signing nonce is derived from the signer's secret key, its seed, the height, the leaf, the message and the peer's verification nonce, as BIP 327's deterministic signing does for the last signer to contribute a nonce, so a retransmission is byte for byte the original. Rule KY13 says a signing nonce must not be derived from a secret, *k* and the leaf, and MC2 asks for a fresh one; whether this derivation, which also takes the message and the peer's nonce, satisfies them is a choice to confirm.

Blocks: a wire format for `commitment_signed`. Discussed in: [chansig README](../../chansig/README.md). Tracked in [#16](https://github.com/Roasbeef/pq-lightning-channels/issues/16).

**Whether a per-commitment HTLC key may reuse one stateless component**

The SHRINCS specification's cheapest key generation is 309,054 compressions, most of it the stateless component. Reusing that component across the fresh per-commitment HTLC keys would avoid regenerating it each time. Answering it needs the part of the specification that was not read, and probably its authors.

Blocks: the cost of the per-commitment HTLC key. Discussed in: [design.md](../design.md) (open questions); [SHRINCS source](sources/shrincs-spec.md). Tracked in [#17](https://github.com/Roasbeef/pq-lightning-channels/issues/17).

**The base layer has no BIP text**

Every script, leaf version, leaf hash, opcode and sighash flag in this repository is an assumption about a proposal with no BIP text. Two further assumptions came with the rulings of 2026-12-11: that a signature commits to the leaf it is in, as BIP 342's does, and that a P-521 check inside a PQC leaf stays valid after ECC leaves are disabled. Since 2026-12-12 the spec also assumes, in rule BL6, that a SHRINCS signature takes the sighash flags of a P-521 signature, which the remote node's SHRINCS signature on a zero-fee second-level transaction needs. It is also unknown whether a signature can be checked against data on the stack; a way to verify one signature over a Merkle root of several transactions would remove the per-HTLC signatures.

Blocks: anything on chain: scripts, transactions, vectors. Discussed in: [design.md](../design.md); [Delving source](sources/delving-3338.md). Tracked in [#18](https://github.com/Roasbeef/pq-lightning-channels/issues/18).

**Fee bumping once ECC leaves are disabled**

The commitment pays no fee; a child that spends the anchor does, and version 3 rules limit it to 1,000 virtual bytes ([BIP 431](sources/bip-431-433.md), rule 5, read 2026-12-14). A wallet input signed with a stateless SHRINCS signature is 5,777 witness bytes, about 1,444 virtual bytes, so a node cannot bump with one. Since 2026-12-14 this is a Lean theorem, `stateless_input_over_child_limit`, in the [chain layer](../formal/chain/README.md#the-channel-on-a-chain), and the fee-paying child the builder returns for a stateless wallet input is 1,653 virtual bytes there. It needs wallet outputs spendable with stateful signatures, unless the relay limit or the witness discount changes. The owner is to raise it with the authors of the base-layer proposal.

Blocks: a channel that works once ECC leaves are disabled. Discussed in: [design.md](../design.md) (force close); [stack handoff](../stack-handoff.md). Tracked in [#19](https://github.com/Roasbeef/pq-lightning-channels/issues/19).

**max_accepted_htlcs against message size**

A Lightning message is at most 65,535 bytes. Each HTLC adds two P-521 signatures of 132 bytes, one for each kind of leaf, and a stateful SHRINCS signature of 644 at depth 7, so one `commitment_signed` holds 70 HTLCs, and 10 with stateless ones (arithmetic on the channel spec's provisional fields, 2026-12-11; before the rulings of that date the figures were roughly 80 and 11). The channel type either lowers `max_accepted_htlcs` from the 114 of pull request 1330 or splits the message.

Blocks: the channel type's parameters. Discussed in: [design.md](../design.md); [stack handoff](../stack-handoff.md). Tracked in [#20](https://github.com/Roasbeef/pq-lightning-channels/issues/20).

**The feature bit, and the migration of existing channels**

The channel type needs a feature bit, and whether it depends on 82 and 83 is for the BOLT issue. Moving an existing channel is a splice that changes the channel type (pull request 1340), which also renews an exhausted funding key.

Blocks: a BOLT proposal. Discussed in: [design.md](../design.md) (moving existing channels); [related pull requests](sources/bolts-prs-related.md). Tracked in [#21](https://github.com/Roasbeef/pq-lightning-channels/issues/21).

**Which protofsm API, and the unmerged btcd dependency**

The state machine builds on lnd pull request 11229, still open, pinned at one commit in `go.mod`. `pqsig` uses btcd pull request 2707 through a `replace` to the author's fork, to be dropped on merge. Either pull request changing shape changes this code.

Blocks: a dependency on released modules. Discussed in: [chanfsm README](../../chanfsm/README.md); [btcd source](sources/btcd-pr-2707.md). Tracked in [#22](https://github.com/Roasbeef/pq-lightning-channels/issues/22).

**The stateless path is unreachable, and the verifier's depth parameter**

The state machine never asks for a stateless signature: `AllowStateless` in `chansig` and `SignStateless` in `pqsig` are used only by their own tests, and at the end of the tree the channel stalls. The channel spec now gives the stateless signature two roles, past the last usable leaf and after a lost counter, and the code reaches neither. Separately, the `depth` argument of `pqsig.Verify` adds no security, since a stateful signature encodes its depth and the path is checked against the key's root; keeping it pins the peer's tree size as policy. Both were raised by the independent review of stage two as possible simplifications, and neither is a defect.

Blocks: nothing. Discussed in: [pqsig](implementation/pqsig.md); [chansig](implementation/chansig.md). Tracked in [#24](https://github.com/Roasbeef/pq-lightning-channels/issues/24).

**Nothing in production code enforces persist-before-sign**

`pqsig.Signer` holds no state: the leaf index is the `height` argument, and `Sign` checks only that it is within the tree. Neither `pqsig`, `chansig` nor `chanfsm.Seal` reads the disk when it signs. Persisting the in-flight commitment before the signature is released is a duty of the driver, stated in the comments on `Seal` and `Persist`, and the only code that checks it at the moment of signing is the simulation's test signer. The Lean models show why the duty matters (`release_first_reuses` signs one commitment number with two digests when the check is dropped, and `no_leaf_reuse_record` holds when it is kept), and they are machine checked in Lean, but they model the rule and do not enforce it in the Go tree. Whether the signer should take a proof of persistence, such as a record the caller must pass, is open. See the [Lean README](../../docs/formal/lean/README.md).

Blocks: nothing today, since there is no driver. Discussed in: [Lean README](../../docs/formal/lean/README.md); [pqsig](implementation/pqsig.md). Tracked in [#26](https://github.com/Roasbeef/pq-lightning-channels/issues/26).

**The values of the bound on offers**

The spec leaves amounts out ([appendix B, section 3](../spec/appendix-open.md#3-not-specified-by-the-turn-protocol)). The Lean model adds them: `Amounts.lean` fixes an accounting in millisatoshis with `conservation` for every table, and `Bounds.lean` adds BOLT 2's bound on what a node offers (a positive amount, the minimum, the reserve, the count and the value in flight) as a layer over the ledger's steps, with `nonneg_reachableA` and `conserved_reachableA` for every state reachable with it. The bound's five values are parameters, since the spec gives none except MO6's cap of 114 HTLCs. `negative_balance_reachable` is now the mutant with the bound removed. Since 2026-12-14 the Go ledger carries an amount on each add, writes it into the digest, and applies the same bound in `Add` and `receiveUpdate` with the limits as configuration, and the recorded calls are replayed against `execA` with the balances compared ([ledger](implementation/ledger.md)); the theorems are still about the model, and the replay is evidence on the recorded calls. The chain package rounds the model's amounts to satoshis and ties commitment and closing amounts to the balances ([chain README](../formal/chain/README.md#the-ledger)). What stays open is the values of the bound, which are owner calls; the Go code takes them as given.

Blocks: forwarding (P9) and any statement about funds in the Go code. Discussed in: [Lean README](../formal/lean/README.md#amounts). Tracked in [#26](https://github.com/Roasbeef/pq-lightning-channels/issues/26), which covers both findings from the Lean work.

**Closing signatures are as large as commitment signatures**

Rule LF3 takes closing signatures from the top of a balanced tree, so each is 854 bytes at depth 20. A layout that puts a few closing leaves on a short chain under the root would make the first one 564 bytes, at a cost of 16 bytes on each commitment signature. `pqsig` can generate and verify such a key, and nothing else uses it. Open: whether to adopt it, how many closing leaves, whether the node's own signature on a hybrid force close takes one, and how the peer learns the number. The SHRINCS specification prescribes only its two shapes. See [closing leaves](concepts/closing-leaves.md).

Blocks: nothing. Discussed in: [closing leaves](concepts/closing-leaves.md). Tracked in [#37](https://github.com/Roasbeef/pq-lightning-channels/issues/37).

## Not yet filed as issues

These came out of writing and revising the channel spec on 2026-12-11.
[Appendix B](../spec/appendix-open.md#2-open-points) of the spec lists them with the rest.

**The size of the reserve, and the cap on closing signatures**

The reserve of funding-key leaves is provisional at 1,024, one bottom subtree of the SHRINCS node cache. Each closing signature a node makes, as closer or closee and for each fee it signs, spends one reserved leaf, so a node needs a cap on closing signatures in one close or a peer can spend its reserve with fee bumps. The value of the cap, what a node does when it is reached, and who pays when the closee is the node that signs statelessly are open.

Blocks: the cooperative close once ECC leaves are disabled. Discussed in: [spec document 2](../spec/02-funding-and-messages.md) sections 3 and 9; [design.md](../design.md) (the funding key's budget).

**pq-lightning-gossip's funding-key proof is stated against three leaves**

The proof recomputes the funding root from the four funding keys with the channel type's own function. That function now has two leaves, and gossip's text needs revising for it. Gossip's ADR-004, accepted 2026-12-18, publishes no P-521 funding key. Since the owner's ruling of 2026-12-21 this repository allows that: `funding_hybrid` holds `SHA256(P_agg)`, so a verifier rebuilds the root from that hash, both `pq_funding_key`s and the leaf hash of `funding_ecc`. Still open in the same issue: the reserved leaves that sign an announcement ([#1](https://github.com/Roasbeef/pq-lightning-channels/issues/1)), and whether every splice must use fresh `funding_pubkey`s, which gossip's proof needs, since a splice spends the old funding output and either leaf publishes `P_agg`.

Blocks: a channel announcement that verifies against the funding output. Discussed in: [spec document 3](../spec/03-transactions-and-scripts.md) rules FO3 and FO5; [funding tree](concepts/funding-tree.md). Tracked in [#83](https://github.com/Roasbeef/pq-lightning-channels/issues/83).

**Where the P-521 and SHRINCS values travel**

The channel spec carries them in TLVs beside zeroed BOLT 2 fields, with placeholder type numbers, and has not decided against new messages. The size limit of the commitment transaction for this channel type has not been recomputed either.

Blocks: a wire format. Discussed in: [spec document 2](../spec/02-funding-and-messages.md) section 4 and [appendix B](../spec/appendix-open.md) section 1.

## Contradictions and stale statements found

These are recorded and not resolved here, except where a document was
updated to match the tree.

- `docs/design.md` said the state machine, the simulation test and the P models
  were not started, and that signing time was not measured. The first is now
  false (the simulation test and the replay bridge are built) and the second
  measured, including with the node cache.
  The design text was updated in the same change as this page.
- `docs/stack-handoff.md` lists C2 as work to do and says channels has no
  signatures. It is dated 2026-12-07 as a baseline; a note on its channels row
  points at the current handoff.
- The Go packages have not fully followed the owner's rulings of 2026-12-11.
  `chansig` follows the two-leaf funding tree since 2026-12-14, but
  `pqsig` has no reserve of leaves, and the TLA+ README still speaks
  of the ECC half and the PQC half of `commitment_signed`, which spec
  document 2 maps to the ECC-leaf fields and the hybrid-leaf fields. The code
  was left as it is on purpose.
- Seven contradictions inside the channel spec were resolved on 2026-12-12,
  provisionally and pending the owner's review: [appendix B, section
  4](../spec/appendix-open.md#4-resolutions-of-2026-12-12) of the spec records
  each with its reasons. One of them leaves a question open: rule KY10 sizes
  the owner's HTLC key for both nodes' `max_accepted_htlcs`, which at 114
  each is 228 leaves and depth 8, while the size tables take depth 7, which
  holds 128 and covers the 70 HTLCs that fit one message. Which the tables
  should use follows the HTLC limit, tracked in
  [#20](https://github.com/Roasbeef/pq-lightning-channels/issues/20).
- The Delving topic is recorded as read "as of 2026-12-08 00:47 UTC" in a
  document dated 2026-12-07. Presumably a UTC time against a local date; the
  repository does not say.

**PTLCs**

Added to the channel spec as section 19 on 2026-12-12, now [spec document 4](../spec/04-ptlcs.md), and described on the [PTLCs](concepts/ptlcs.md) page. Open: the adaptor signature on P-521 is a libp521 draft with no security proof; what a node does with a PTLC offered after it holds ECC leaves to be disabled, and whether pending PTLCs must be resolved first; how the payment point and the per-hop tweak travel in the onion, which is pq-sphinx's subject; and whether one shared two-key leaf should replace the timeout and claim leaves of an offered PTLC.
