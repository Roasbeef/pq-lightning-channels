---
title: The chansig package
type: implementation
updated: 2026-12-14
sources: [chansig/README.md, chansig/chansig.go, chansig/musig.go, chansig/encoding.go, chansig/chansig_test.go, docs/spec/02-funding-and-messages.md, docs/spec/03-transactions-and-scripts.md]
---

# The chansig package

`chansig` makes and checks the three signatures `commitment_signed` carries
for the funding output, as the [spec](../../spec/03-transactions-and-scripts.md)
describes them: a MuSig2 partial signature with the signer's nonce for the
ECC leaf `funding_ecc`, the same for the hybrid leaf `funding_hybrid`, and a
SHRINCS signature of the signer's `pq_funding_key` with leaf *n* over the
`funding_hybrid` message. The two partial signatures are 200 bytes each (66
and a 134-byte nonce). Both leaves check a signature under `P_agg`, the
untweaked MuSig2 aggregate of the two nodes' P-521 funding keys, sorted;
`funding_hybrid` holds only its SHA-256. It replaced, on
2026-12-14, the earlier package of three signature modes with a secp256k1
stand-in for the ECC half ([signature modes](../concepts/signature-modes.md)).

The P-521 arithmetic is libp521's (`github.com/roasbeef/libp521`, pinned at
commit b14f9b7), and the SHRINCS half is [`pqsig`](pqsig.md). `New` takes the
node's own funding key, nonce seed and `pq_funding_key` and the peer's public
keys, and checks every key. A `Node` gives `AggregateKey`, its own
`VerificationNonces(h)`, `Sign(h, msgs, peerNonces)`, `Verify` and `Complete`.
The caller supplies two messages, one per leaf, which stand in for the BIP 341
signature hashes; [`chanfsm`](chanfsm.md) derives them from the ledger's
digest. A flat encoding of the three parts, which `ParseSignature` checks
strictly, crosses the state machine's seam; on the wire they are three TLV
records.

**Nonces.** The owner's verification nonce for commitment *k* and a leaf is
derived from a secret seed, *k* and the leaf (rule KY13), so it is the same
after a restart. The signer's signing nonce is derived from its secret key,
the seed, *k*, the leaf, the message and the owner's nonce, the pattern of
BIP 327's deterministic signing for the last signer to contribute a nonce, so
`Sign` is deterministic and a retransmission re-signs to the same bytes. This
departs from KY13's "MUST NOT be derived that way" and MC2's "fresh signing
nonce"; the package README argues why the reason behind them does not apply,
and it is not ruled on ([open questions](../open-questions.md)).

**Checking, and the hazard.** libp521 has no check of one partial signature.
The owner checks the peer's by making its own share with its verification
nonce and combining the two, which checks both shares and the final
signature. The completed 132-byte signature reveals the owner's share to the
peer, so a node may release it only for the one commitment it persisted at
that height (rule KY12); `Verify` discards the shares. The package keeps no
state and cannot enforce this.

**Cost and tests.** One run of the package's benchmarks on an Apple M4 Max
gave about 6 ms to sign and 12 ms to verify, at a depth-4 tree; the numbers
and the command are in the README. The tests cover the round trip, the
completed signatures under `P_agg`, determinism, tampering with each part,
binding to height and leaf messages, hostile nonces, the parser's rejections,
the stateless opt-in and every construction error, at 98.3% of statements.
Each rejecting check named in the README was removed in turn and a test
failed. [Cost of signing](../concepts/cost-of-signing.md) has the SHRINCS side.

**Open points:** the messages are stand-ins; the nonce exchange is in the
spec's `channel_ready`, `revoke_and_ack` and `channel_reestablish` but not in
the state machine's messages; the nonce tags are placeholders; `Sign` knows no
reserve of leaves (rule LF3); and MuSig2 on P-521 is libp521's draft. The
README is [here](../../../chansig/README.md).
