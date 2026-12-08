---
title: Open questions
type: questions
updated: 2026-12-07
sources: [docs/design.md, docs/next.md, docs/stack-handoff.md, docs/spec/turn-protocol.md, chanfsm/README.md, chansig/README.md, pqsig/README.md, pmodel/README.md]
---

# Open questions

What has not been decided, built or verified, each entry self-contained so it
can be filed as an issue. For what has, start at the [overview](overview.md).
An entry says what it blocks and where it is discussed; one with an issue says
which. When one is settled, move the answer to the page it belongs on and
delete the entry here.

## Tracked as issues

**How does a stateful pq_funding_key sign a channel announcement?**

Leaf n signs commitment number n and there is no separate counter, so an announcement signed by the SHRINCS funding key has no commitment number to sign under, and so no leaf. Three options have been seen and none chosen: sign the announcement statelessly (14,083 bytes for `channel_announcement_2` against 4,107 with stateful funding signatures, by the gossip size script), use P-521 funding signatures only for announcements until a later phase, or reserve leaves for signatures that are not commitments.

Blocks: SHRINCS funding signatures on announcements in pq-lightning-gossip. Discussed in: the issue; [the commitment number is the leaf](concepts/commitment-number-is-leaf.md); [funding tree](concepts/funding-tree.md). Tracked in [#1](https://github.com/Roasbeef/pq-lightning-channels/issues/1).

**Leaf index after a splice to fresh funding keys**

Commitment numbers continue across a splice while a fresh tree starts at leaf 0, so the mapping needs an offset fixed at the splice or another rule. That commitment numbers continue was recalled, not re-read from the splicing text.

Blocks: any text on splicing as the way out of an exhausted tree. Discussed in: [design.md](../design.md) (open questions), [next.md](../next.md) (open points). Tracked in [#2](https://github.com/Roasbeef/pq-lightning-channels/issues/2).

**The end of a funding key's tree is unspecified**

A balanced tree of depth d covers commitment numbers 0 to 2^d - 1, about a million at depth 20. The design says the channel then splices or signs statelessly, but nothing in the spec, the TLA+ model or the ledger bounds the commitment number or says which happens, who decides, or how the peer learns of it. `pqsig` refuses to sign past the last leaf and makes the stateless path an explicit call, so for now the choice is the caller's.

Blocks: a channel that lives past 2^d commitments. Discussed in: [spec](../spec/turn-protocol.md) section 11; [design.md](../design.md). Tracked in [#3](https://github.com/Roasbeef/pq-lightning-channels/issues/3).

**Stateful SHRINCS signing recomputes the tree on every signature**

The implementation in btcd pull request 2707 computes the authentication path from scratch on each stateful signature. Measured in `pqsig` on one machine, one run: 7.1 ms at depth 8, 28 ms at depth 10 and 127 ms at depth 12, and a separate single run at depth 20 took 55.2 s for one signature, above the roughly 30 s that `pqsig/README.md` extrapolated, which is therefore low and not updated. A signer at depth 20 needs cached tree nodes or a traversal algorithm, in the library or a wrapper, and that changes what a node must store and protect.

Blocks: using depth 20 in practice, and any latency figure for turn taking with real signatures. Discussed in: [cost of signing](concepts/cost-of-signing.md). Tracked in [#4](https://github.com/Roasbeef/pq-lightning-channels/issues/4).

**When does a channel spend through the combined funding leaf?**

The funding tree has a P-521 MuSig2 leaf, a SHRINCS two-of-two leaf and a combined leaf that needs both. While the SHRINCS-only leaf exists, the combined leaf does not raise the bar for an attacker who can spend through either of the others, and nothing says when a channel uses it. It also assumes one script can check a P-521 signature and SHRINCS signatures together, which the base layer has not specified.

Blocks: stating what hybrid mode means on chain. Discussed in: [design.md](../design.md) (the funding output, open questions); [funding tree](concepts/funding-tree.md); [signature modes](concepts/signature-modes.md). Tracked in [#5](https://github.com/Roasbeef/pq-lightning-channels/issues/5).

**A lost write before an unreceived commitment_signed is not detected**

Dropping the separate leaf counter relied on `channel_reestablish` stopping a node that is behind its peer from signing. That does not cover losing only the write made just before a `commitment_signed` the peer never received: both nodes agree on the counters, and the node can sign the same commitment number again over different updates, which reuses a one-time leaf. The spec states the assumption that a completed write is never lost (rule S2). The question is whether that is acceptable for a one-time signature or whether something cheap, such as a write-ahead marker on separate storage, should be required.

Blocks: relying on stateful signing without a storage assumption. Discussed in: [spec](../spec/turn-protocol.md) rule S2 and its explanation. Tracked in [#6](https://github.com/Roasbeef/pq-lightning-channels/issues/6).

**Fold P4 (NoLeafReuse) into P5 (ExactReplay)?**

With the leaf index equal to the commitment number, P4 is implied by P5 in the TLA+ model, the ledger harness and the P model, since every signature is by the peer of the commitment's owner. Both names are kept because the rule map and the mutant tables name `NoLeafReuse`. Decide whether to keep two names for one property.

Blocks: nothing; it is a cleanup of the spec, the model and the harness. Discussed in: [spec](../spec/turn-protocol.md) properties; `tla/TurnProtocol.tla`; `ledger/harness_test.go`. Tracked in [#7](https://github.com/Roasbeef/pq-lightning-channels/issues/7).

## Not yet tracked

### The state machine and the spec

**What a node does with a local command between reconnecting and the peer's channel_reestablish**

The spec does not say. `chanfsm` refuses add, fulfill, fail, sign and request while disconnected and while reestablishing ("no ledger until reestablished"), and the P model refuses them too. Whether the spec should require a refusal, or queue the command, is open.

Blocks: a complete reconnection section in the spec. Discussed in: [spec](../spec/turn-protocol.md) section 11; [chanfsm README](../../chanfsm/README.md); [reconnection](concepts/reconnection.md).

**What a node does if the peer's first message is not channel_reestablish**

BOLT 2 requires `channel_reestablish` first, and a restored ledger has no way to take any other message. `chanfsm` fails the channel with `ErrReestablishFirst` and the P model does the same, but the spec is silent.

Blocks: the same section. Discussed in: [spec](../spec/turn-protocol.md) section 11; [chanfsm README](../../chanfsm/README.md) (what is not covered).

**What remains of the receiver-side leaf check**

`pqsig.Verify` now checks that the leaf named in a stateful signature equals the commitment's height, in the form the SHRINCS encoding of btcd pull request 2707 allows. That check is in `pqsig`, not in the ledger or the state machine, and no spec rule requires it. A stateless signature has no leaf, so it is tied to its height only by the message `chansig` signs. Whether the spec should state both as rules is open.

Blocks: a spec rule for the check; any change of SHRINCS encoding. Discussed in: [spec](../spec/turn-protocol.md) section 11; [pqsig](implementation/pqsig.md).

**The latency of turn taking, and whether an idle holder should yield unasked**

An idle holder keeps the turn until asked (an interim ruling, spec section 9 point 5), so a node that does not hold the turn pays one round trip before it can send. Nothing has measured this, and real signing times add to every turn ([cost of signing](concepts/cost-of-signing.md)).

Blocks: fixing the spec's point 5. Discussed in: [spec](../spec/turn-protocol.md) sections 9 and 11; [next.md](../next.md).

**Forwarding (P9) and data loss recovery**

The ledger does not say which updates are locked in on which transition; under turn taking the non-holder learns that the holder's updates are locked in on the final `revoke_and_ack`. Data loss recovery, BOLT 2's `your_last_per_commitment_secret`, is not implemented: the ledger fails the channel where BOLT 2 would recover. The `Failed` state is not persisted, so a restarted node forgets that its channel failed.

Blocks: any use of the machine in a real node. Discussed in: [next.md](../next.md); [spec](../spec/turn-protocol.md) section 11; [chanfsm](implementation/chanfsm.md).

**Liveness is checked only with one HTLC id per node**

TLC checks liveness with one id and three faults. A run at two ids was not attempted; the safety run at that bound has 16,515,010 distinct states and took 452 seconds in the last recorded run. The P model checks liveness only as a drain at the end of each bounded run.

Blocks: confidence in turn liveness (P7) beyond one HTLC per node. Discussed in: [tla/README.md](../../tla/README.md); [verification layers](concepts/verification-layers.md).

### The signature

**The ECC half as a MuSig2 partial signature, and MuSig2 on P-521**

The ECC leaf is a MuSig2 key, so the real ECC half of `commitment_signed` is a partial signature. That needs a nonce exchange, a place in the ledger for the nonces and a rule for retransmission (the same partial signature needs the same nonce, which must never sign a different message). MuSig2 on P-521 is itself unspecified; the 521-bit group order is awkward for nonce and challenge derivation. Today `chansig` signs with single-signer secp256k1 Schnorr as a stand-in.

Blocks: the real ECC half; the P-521 swap changes only `chansig/ecc.go`. Discussed in: [design.md](../design.md); [chansig](implementation/chansig.md).

**How a channel names, negotiates and changes its signature mode**

`chansig` names a mode with one byte and a channel type is meant to fix it, matching the three funding leaves. No document says how the mode is negotiated, whether it can change during a channel's life (for example falling back to PQC when ECC leaves are disabled), or what the peers do on disagreement. `chansig` only ensures a change of mode never makes a leaf sign two messages.

Blocks: stating the fallback the hybrid mode exists for. Discussed in: [signature modes](concepts/signature-modes.md); [chansig README](../../chansig/README.md).

**The signed message tag and the deterministic ECC nonce**

The tag `pq-lightning-channels/chansig/v0` is a placeholder until the spec fixes the message each half signs. The ECC half uses RFC 6979 nonces with no auxiliary randomness so that a retransmission is byte for byte the original, which gives up BIP 340's protection against fault and side-channel attacks. Both are choices to confirm.

Blocks: a wire format for `commitment_signed`. Discussed in: [chansig README](../../chansig/README.md).

**Whether a per-commitment HTLC key may reuse one stateless component**

The SHRINCS specification's cheapest key generation is 309,054 compressions, most of it the stateless component. Reusing that component across the fresh per-commitment HTLC keys would avoid regenerating it each time. Answering it needs the part of the specification that was not read, and probably its authors.

Blocks: the cost of the per-commitment HTLC key. Discussed in: [design.md](../design.md) (open questions); [SHRINCS source](sources/shrincs-spec.md).

### The base layer and the channel type

**The base layer has no BIP text**

Every script, leaf version, leaf hash, opcode and sighash flag in this repository is an assumption about a proposal with no BIP text. In particular it is unknown whether a signature can be checked against data on the stack; a way to verify one signature over a Merkle root of several transactions would remove the per-HTLC signatures.

Blocks: anything on chain: scripts, transactions, vectors. Discussed in: [design.md](../design.md); [Delving source](sources/delving-3338.md).

**Fee bumping in PQC-only mode**

The commitment pays no fee; a child that spends the anchor does, and version 3 rules limit it to 1,000 virtual bytes (recalled, not re-read). A wallet input signed with a stateless SHRINCS signature is 5,777 witness bytes, about 1,444 virtual bytes, so a node cannot bump with one. It needs wallet outputs spendable with stateful signatures, unless the relay limit or the witness discount changes. The owner is to raise it with the authors of the base-layer proposal.

Blocks: a channel that works once only PQC leaves do. Discussed in: [design.md](../design.md) (force close); [stack handoff](../stack-handoff.md).

**max_accepted_htlcs against message size**

A Lightning message is at most 65,535 bytes. With stateful HTLC signatures of about 645 bytes plus 132 for the ECC signature, one `commitment_signed` holds roughly 80 HTLCs, and 11 with stateless ones (arithmetic). The channel type either lowers `max_accepted_htlcs` from the 114 of pull request 1330 or splits the message.

Blocks: the channel type's parameters. Discussed in: [design.md](../design.md); [stack handoff](../stack-handoff.md).

**The feature bit, and the migration of existing channels**

The channel type needs a feature bit, and whether it depends on 82 and 83 is for the BOLT issue. Moving an existing channel is a splice that changes the channel type (pull request 1340), which also renews an exhausted funding key.

Blocks: a BOLT proposal. Discussed in: [design.md](../design.md) (moving existing channels); [related pull requests](sources/bolts-prs-related.md).

**Which protofsm API, and the unmerged btcd dependency**

The state machine builds on lnd pull request 11229, still open, pinned at one commit in `go.mod`. `pqsig` uses btcd pull request 2707 through a `replace` to the author's fork, to be dropped on merge. Either pull request changing shape changes this code.

Blocks: a dependency on released modules. Discussed in: [chanfsm README](../../chanfsm/README.md); [btcd source](sources/btcd-pr-2707.md).

## Contradictions and stale statements found

These are recorded and not resolved here, except where a document was
updated to match the tree.

- The depth-20 signing time. `pqsig/README.md` extrapolates about 30 seconds
  and says depth 20 was not run; a later single run measured 55.2 s. The README
  is outside the documentation's ownership and still carries the estimate, and
  [cost of signing](concepts/cost-of-signing.md) states the measurement.
- `docs/design.md` said the state machine, the simulation test and the P models
  were not started, and that signing time was not measured. The first is now
  half true (the simulation test is not built) and the second partly measured.
  The design text was updated in the same change as this page.
- `docs/stack-handoff.md` lists C2 as work to do and says channels has no
  signatures. It is dated 2026-12-07 as a baseline; a note on its channels row
  points at the current handoff.
- The Delving topic is recorded as read "as of 2026-12-08 00:47 UTC" in a
  document dated 2026-12-07. Presumably a UTC time against a local date; the
  repository does not say.
