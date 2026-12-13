---
title: The chansig package
type: implementation
updated: 2026-12-12
sources: [chansig/README.md, chansig/chansig.go, chansig/ecc.go, chansig/musig.go, chansig/pqc.go, chansig/hybrid.go]
---

# The chansig package

`chansig` is the commitment signature in three modes behind one abstraction
([signature modes](../concepts/signature-modes.md)). `NewSigner(mode, keys)`
signs the peer's commitment number over the caller's 32-byte digest;
`NewVerifier(mode, keys)` is the object [`chanfsm`](chanfsm.md) calls through
its `Verifier` interface. The package imports neither `chanfsm` nor `ledger`.

The three modes come from the three-leaf funding tree of 2026-12-07. The
owner's rulings of 2026-12-11 removed that tree and the modes with it: the
design now has two funding leaves and two states of one channel, and no leaf a
SHRINCS signature spends alone. The package was not changed. Its PQC mode
matches no leaf of the design, and its Hybrid mode has one ECC signature where
the design needs a MuSig2 partial signature for each of the two funding
leaves.

Each half signs a tagged hash of the half's number, the height and the digest,
with a placeholder tag until the spec fixes one. The mode is not signed, so a
half stands alone. A hybrid signature is the ECC half and the PQC half, each
with a two-byte length, and a truncated or padded one is rejected before either
half is checked. The ECC half derives its nonce deterministically (RFC 6979),
so every signature is a pure function of key, height and digest, as rule C4
requires; the cost is losing the protection BIP 340's auxiliary randomness
gives against fault and side-channel attacks.

Stand-ins: the ECC half in `Signer` and `Verifier` is single-signer Schnorr on
secp256k1 where the design has a P-521 MuSig2 partial signature; P-521 is not
built. Each rejecting check was removed in turn and a test failed, with one
exception the README records.

**The MuSig2 half.** `musig.go` builds the two-party MuSig2 form of the ECC half
on secp256k1, the way lnd makes it for simple taproot channels, with the btcec
`musig2` package doing the arithmetic. `NewMuSig2` takes the node's funding
scalar, the peer's funding key, a per-channel nonce seed and an optional script
root. The owner of commitment *h* has a verification nonce for *h*, derived from
the seed and *h* so that no secret nonce is stored (`VerificationNonce`); the
peer signs with a fresh signing nonce and sends it with the partial signature, 98
bytes (`SignRemote`); the owner checks it on receipt (`VerifyRemote`) and
completes it with its own partial signature only to broadcast (`Complete`). Its
tests pass, and each rejecting check was removed in turn with a test failing.
It is not wired into `Signer` or `Verifier`, and no benchmark was run for it.

**Nonce flow, as proposed.** The design note behind this section was written
from lnd's code and this repository's spec; what it says about the turn protocol
is argued from the rules, and nothing here was run against the TLA+ or P model.
The proposal is that a node's verification nonce for commitment *k* travels in
the message by which it accepts commitment *k* - 1: `channel_ready` for *k* = 1,
and otherwise the `revoke_and_ack` that revokes *k* - 2, so each
`revoke_and_ack` carries the nonce for height *h* + 2. `channel_reestablish`
carries the nonce for `next_commitment_number`, so nothing a node receives
needs persisting. A retransmitted `commitment_signed` resends the stored bytes
and never signs again, unlike lnd, which signs afresh on reconnection; that keeps
rule C4 and property P5 true of the ECC half. It also means the signature must
be made before the write of rule S2 and stored in it, which changes
`chanfsm.Seal` and the ledger's in-flight record. The owner must keep exactly one
partial signature per height and complete only with that one, since completing
two different signatures with one secret nonce can leak its key; the turn
protocol's rules S2, C6 and E3 to E4 already give this for an honest peer, and
the spec would state it.

**Open points** (issue [#8](https://github.com/Roasbeef/pq-lightning-channels/issues/8)):
which funding-tree leaf one partial signature serves, which the
[spec](../../spec/02-funding-and-messages.md) now answers with one partial signature for
each of the two leaves, since the aggregate key is in both and a signature for
one is not valid in the other; whether the aggregate key is tweaked by a script root or left
untweaked inside a script leaf; where the outgoing signature bytes are
persisted; whether the next nonce rides in `revoke_and_ack` or
`commitment_signed`; how the nonce seed is derived; whether a store that refuses
a second completion at a height is worth durable state; and MuSig2 on P-521,
which is unspecified. Costs per mode are on the [cost of signing](../concepts/cost-of-signing.md)
page, and the README is [here](../../../chansig/README.md).
