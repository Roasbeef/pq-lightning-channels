# The channel format in Lean: where each definition is

This page collects, in one place, the Lean definitions of the channel's keys,
output scripts, transactions and wire messages, and of what adding, settling
and failing an HTLC does, how the payment hash enters, and every on-chain
step: the cooperative close, the second-level HTLC and PTLC transactions,
the sweeps and timeouts, and breach handling, with the definitions themselves quoted and a link to each file.
Quotes leave out `deriving` clauses and some doc comments. It is a map for readers who want
to point at the formal form of a part of the channel. What is proved about
these definitions is in [the formal README](README.md#headline-results), and
what no layer covers is in
[What is not covered](README.md#what-is-not-covered).

**The base layer is a proposal with no BIP text**, and nothing here says the
channel is secure. The definitions are the specification's rules written in
Lean; the theorems about them take named hypotheses.

The scripts are written in LeanScript, the script language of
[btclean](https://github.com/Roasbeef/btclean). Its `merkleroot` block
declares an output as a tree of named leaves, each a list of requirements:
`sig k` (a signature under key `k`), `older d` and `after t` (a relative or
absolute lock), `sha256 h` and `sha256Unsized h` (a preimage of `h`, sized to
32 bytes or not). The block generates the output, its branch type and its
spend theorems. An `ecc` leaf is spent by P-521 signatures only; a `hybrid`
leaf follows each P-521 check with a SHRINCS check. Three of the outputs are
worked examples in btclean, at the revision this repository pins
(`79d6c2a`); the other four are written in this repository with the same
block.

## The files

| Part | Lean file | Main names |
|---|---|---|
| Key bundles | [`PqChain/Script/Keys.lean`](chain/PqChain/Script/Keys.lean) | `FundingKeys`, `CommitKeys`, `PaymentKeys` |
| Key derivation (P-521 and the shachain) | [`PqChain/Ecc/Derive.lean`](chain/PqChain/Ecc/Derive.lean) | `derivePub`, `revocationPub`, `commitKeys`, `deriveSecret` |
| Funding output | [`PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean) | `funding` |
| `to_local` and the second-level output | btclean [`LeanScript/Examples/PqToLocal.lean`](https://github.com/Roasbeef/btclean/blob/79d6c2a6864491799cf9309040c455bb70215169/LeanScript/Examples/PqToLocal.lean#L49) | `toLocal` |
| Offered HTLC output | btclean [`LeanScript/Examples/PqOfferedHtlc.lean`](https://github.com/Roasbeef/btclean/blob/79d6c2a6864491799cf9309040c455bb70215169/LeanScript/Examples/PqOfferedHtlc.lean#L60) | `offeredHtlc` |
| `to_remote`, received HTLC, offered and received PTLC outputs | [`PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean) | `toRemote`, `receivedHtlc`, `offeredPtlc`, `receivedPtlc` |
| Every output over a commitment's keys, one table | [`PqChain/Script/Core.lean`](chain/PqChain/Script/Core.lean) | `FundingKeys.output`, `CommitKeys.toLocalOutput`, `CommitKeys.offeredHtlc`, ... |
| The HTLC and PTLC leaves, with lengths | [`PqChain/Script/HtlcLeaves.lean`](chain/PqChain/Script/HtlcLeaves.lean) | `timeoutEcc`, `claimHybrid`, ... |
| Who can spend each output | [`PqChain/Script/Outputs.lean`](chain/PqChain/Script/Outputs.lean) | `offeredHtlc_spend_iff` and the others |
| Script and witness sizes | [`PqChain/Script/Sizes.lean`](chain/PqChain/Script/Sizes.lean), with each output's script lengths in [`Outputs.lean`](chain/PqChain/Script/Outputs.lean) | `witnessSize`, `FundingKeys.script_lengths` and the others |
| Commitment, second-level, claim, closing and sweep transactions | [`PqChain/Tx/Channel.lean`](chain/PqChain/Tx/Channel.lean), [`PqChain/Tx/Build.lean`](chain/PqChain/Tx/Build.lean) | `Commitment`, `Entry`, `secondLevelTx`, `ptlcClaimTx`, `closingTx` |
| TLV fields and value codecs | [`PqChain/Wire/Fields.lean`](chain/PqChain/Wire/Fields.lean) | `Field`, the type numbers |
| The TLV sets of the messages | [`PqChain/Wire/Messages.lean`](chain/PqChain/Wire/Messages.lean), [`PqChain/Wire/CommitmentSigned.lean`](chain/PqChain/Wire/CommitmentSigned.lean) | `OpenChannelTlvs` to `CommitmentSignedTlvs` |
| TLV streams and schemas | [`PqChain/Wire/Tlv.lean`](chain/PqChain/Wire/Tlv.lean), [`PqChain/Wire/BigSize.lean`](chain/PqChain/Wire/BigSize.lean) | `Schema.encode`, `Schema.decode`, `Schema.decodeLenient` |

The file links are to the current tree; the btclean links are to the pinned
revision, so their line numbers hold.

## Keys

A commitment's trees are built from one bundle of keys, named from the side
of the commitment's owner. From
[`PqChain/Script/Keys.lean`](chain/PqChain/Script/Keys.lean):

```lean4
structure FundingKeys where
  /-- `P_agg`, the MuSig2 aggregate of the two `funding_pubkey`s (FO1). The
  model does not know it is an aggregate. -/
  pAgg : P521Key
  /-- `pq_funding_1`, the lesser of the two `pq_funding_key`s (FO2). -/
  pq1 : ShrincsKey
  /-- `pq_funding_2`, the greater of the two `pq_funding_key`s (FO2). -/
  pq2 : ShrincsKey

structure CommitKeys where
  /-- `local_delayedpubkey` (KY1). -/
  localDelayed : P521Key
  /-- `revocation_pubkey` (KY1). -/
  revocation : P521Key
  /-- `remotepubkey`, the remote node's `payment_basepoint` (KY1). -/
  remotePayment : P521Key
  /-- `local_htlcpubkey` (KY1). -/
  localHtlc : P521Key
  /-- `remote_htlcpubkey` (KY1). -/
  remoteHtlc : P521Key
  /-- `local_pq_delayed_key`, the owner's `pq_delayed_key` (KY3). -/
  localPqDelayed : ShrincsKey
  /-- `remote_pq_revocation_key`, the remote node's `pq_revocation_key`
  (KY6). -/
  remotePqRevocation : ShrincsKey
  /-- `remote_pq_payment_key`, the remote node's `pq_payment_key` (KY11). -/
  remotePqPayment : ShrincsKey
  /-- `local_pq_htlc_key`, the owner's per-commitment key (KY10). -/
  localPqHtlc : ShrincsKey
  /-- `remote_pq_htlc_key`, the signer's per-commitment key (KY8). -/
  remotePqHtlc : ShrincsKey
  /-- `per_commitment_hash` (KY6). -/
  perCommitmentHash : Hash256
  /-- `to_self_delay`. -/
  toSelfDelay : LockValue

structure PaymentKeys where
  /-- The P-521 key. -/
  key : P521Key
  /-- The SHRINCS key. -/
  pqKey : ShrincsKey
```

The bundle is derived from the two nodes' fixed keys and the owner's
per-commitment point, as BOLT 3 derives its keys, in
[`PqChain/Ecc/Derive.lean`](chain/PqChain/Ecc/Derive.lean). The hash to a
scalar is a parameter `H`, since the specification does not choose it, and
the per-commitment SHRINCS HTLC keys are inputs, since SHRINCS key generation
is not modelled there:

```lean4
def commitKeys (owner signer : NodeKeys) (point : J) (hash : Hash256)
    (localPqHtlc remotePqHtlc : ShrincsKey) (toSelfDelay : LockValue) : CommitKeys where
  localDelayed := xonlyJ (derivePubJ H owner.basepoints.delayed point)
  revocation := xonlyJ (revocationPubJ H signer.basepoints.revocation point)
  remotePayment := xonlyJ signer.basepoints.payment
  localHtlc := xonlyJ (derivePubJ H owner.basepoints.htlc point)
  remoteHtlc := xonlyJ (derivePubJ H signer.basepoints.htlc point)
  localPqDelayed := owner.pqDelayed
  remotePqRevocation := signer.pqRevocation
  remotePqPayment := signer.pqPayment
  localPqHtlc := localPqHtlc
  remotePqHtlc := remotePqHtlc
  perCommitmentHash := hash
  toSelfDelay := toSelfDelay
```

## The outputs

Each block below is quoted from its file. Under each is the script of every
leaf, as LeanScript's `#script` command prints it. Those listings are not
written by hand: [`PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean)
checks all seven with `#guard_msgs`, btclean's two included, so the build
fails if a leaf's script changes.

### Funding

From [`PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean):

```lean4
merkleroot funding (pAgg : P521Key) (pq1 pq2 : ShrincsKey) where
  | ecc funding_ecc    => sig pAgg
  | pqc funding_hybrid => sigByHash pAgg, sig pq1, sig pq2
```

```text
leaf funding_ecc (ECC): <pAgg> OP_CHECKSIG
leaf funding_hybrid (PQC): OP_UNKNOWN_118 OP_SHA256 <Sha256.sha256 ↑pAgg> OP_EQUALVERIFY OP_CHECKSIGVERIFY <pq1> OP_CHECKSIGVERIFY <pq2> OP_CHECKSIG
```

`sigByHash` is a word this package adds: the script holds the SHA-256 of the
key, and the witness gives the key. The `hybrid` word counts the keys of `sig`
alone, so the leaf is written `pqc`, which is the same kind of leaf.
`OP_UNKNOWN_118` is `OP_DUP`, opcode 118, which btclean's printer has no name
for.

### `to_local` and the second-level output

From btclean
[`LeanScript/Examples/PqToLocal.lean`](https://github.com/Roasbeef/btclean/blob/79d6c2a6864491799cf9309040c455bb70215169/LeanScript/Examples/PqToLocal.lean#L49).
The output of an HTLC-timeout or HTLC-success transaction is this tree over
the same keys (`CommitKeys.secondLevel`).

```lean4
merkleroot toLocal (delayed revocation : P521Key) (pqDelayed pqRevocation : ShrincsKey)
    (delay : LockValue) (revHash : Hash256) where
  | ecc    delay_ecc     => sig delayed, older delay
  | ecc    revoke_ecc    => sig revocation
  | hybrid delay_hybrid  => sig delayed, sig pqDelayed, older delay
  | hybrid revoke_hybrid => sig revocation, sha256Unsized revHash, sig pqRevocation
```

```text
leaf delay_ecc (ECC): <delayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf delay_hybrid (PQC): <delayed> OP_CHECKSIGVERIFY <pqDelayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <pqRevocation> OP_CHECKSIG
```

### `to_remote`

From [`PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean). The
output of a PTLC-claim transaction is this tree over the same keys.

```lean4
merkleroot toRemote (remote : P521Key) (remotePqPayment : ShrincsKey) where
  | ecc    to_remote_ecc    => sig remote
  | hybrid to_remote_hybrid => sig remote, sig remotePqPayment
```

```text
leaf to_remote_ecc (ECC): <remote> OP_CHECKSIG
leaf to_remote_hybrid (PQC): <remote> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIG
```

### Offered HTLC

From btclean
[`LeanScript/Examples/PqOfferedHtlc.lean`](https://github.com/Roasbeef/btclean/blob/79d6c2a6864491799cf9309040c455bb70215169/LeanScript/Examples/PqOfferedHtlc.lean#L60):

```lean4
merkleroot offeredHtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (paymentHash revHash : Hash256) where
  | ecc    revoke_ecc     => sig revocation
  | ecc    timeout_ecc    => sig localHtlc, sig remoteHtlc
  | ecc    success_ecc    => sig remoteHtlc, sha256 paymentHash
  | hybrid revoke_hybrid  => sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid timeout_hybrid => sig localHtlc, sig localPqHtlc, sig remoteHtlc, sig remotePqHtlc
  | hybrid success_hybrid => sig remoteHtlc, sig remotePqPayment, sha256 paymentHash
```

```text
leaf revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf timeout_ecc (ECC): <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf success_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUAL
leaf revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf timeout_hybrid (PQC): <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
leaf success_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUAL
```

### Received HTLC

From [`PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean).
`sha256EqualVerify` is the sized preimage check ending in `OP_EQUALVERIFY`,
which the same file defines because the success leaves check the preimage
first.

```lean4
merkleroot receivedHtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (paymentHash revHash : Hash256) (cltvExpiry : LockValue) where
  | ecc    htlc_revoke_ecc         => sig revocation
  | ecc    received_timeout_ecc    => sig remoteHtlc, after cltvExpiry
  | ecc    received_success_ecc    => sha256EqualVerify paymentHash, sig localHtlc, sig remoteHtlc
  | hybrid htlc_revoke_hybrid      => sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid received_timeout_hybrid => sig remoteHtlc, sig remotePqPayment, after cltvExpiry
  | hybrid received_success_hybrid =>
      sha256EqualVerify paymentHash, sig localHtlc, sig localPqHtlc, sig remoteHtlc,
      sig remotePqHtlc
```

```text
leaf htlc_revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf received_timeout_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY <cltvExpiry> OP_CHECKLOCKTIMEVERIFY
leaf received_success_ecc (ECC): OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUALVERIFY <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf htlc_revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf received_timeout_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY <cltvExpiry> OP_CHECKLOCKTIMEVERIFY
leaf received_success_hybrid (PQC): OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUALVERIFY <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
```

### Offered PTLC

From [`PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean). To the
script rule a completed adaptor signature is an ordinary P-521 signature, so
no leaf holds the point.

```lean4
merkleroot offeredPtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (revHash : Hash256) where
  | ecc    htlc_revoke_ecc             => sig revocation
  | ecc    offered_ptlc_timeout_ecc    => sig localHtlc, sig remoteHtlc
  | ecc    offered_ptlc_claim_ecc      => sig remoteHtlc, sig localHtlc
  | hybrid htlc_revoke_hybrid          =>
      sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid offered_ptlc_timeout_hybrid =>
      sig localHtlc, sig localPqHtlc, sig remoteHtlc, sig remotePqHtlc
  | hybrid offered_ptlc_claim_hybrid   => sig remoteHtlc, sig remotePqPayment, sig localHtlc
```

```text
leaf htlc_revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf offered_ptlc_timeout_ecc (ECC): <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf offered_ptlc_claim_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY <localHtlc> OP_CHECKSIG
leaf htlc_revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf offered_ptlc_timeout_hybrid (PQC): <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
leaf offered_ptlc_claim_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY <localHtlc> OP_CHECKSIG
```

### Received PTLC

From [`PqChain/Script/Trees.lean`](chain/PqChain/Script/Trees.lean):

```lean4
merkleroot receivedPtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (revHash : Hash256) (cltvExpiry : LockValue) where
  | ecc    htlc_revoke_ecc              => sig revocation
  | ecc    received_ptlc_timeout_ecc    => sig remoteHtlc, after cltvExpiry
  | ecc    received_ptlc_success_ecc    => sig localHtlc, sig remoteHtlc
  | hybrid htlc_revoke_hybrid           =>
      sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid received_ptlc_timeout_hybrid => sig remoteHtlc, sig remotePqPayment, after cltvExpiry
  | hybrid received_ptlc_success_hybrid =>
      sig localHtlc, sig localPqHtlc, sig remoteHtlc, sig remotePqHtlc
```

```text
leaf htlc_revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf received_ptlc_timeout_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY <cltvExpiry> OP_CHECKLOCKTIMEVERIFY
leaf received_ptlc_success_ecc (ECC): <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf htlc_revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf received_ptlc_timeout_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY <cltvExpiry> OP_CHECKLOCKTIMEVERIFY
leaf received_ptlc_success_hybrid (PQC): <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
```

### The blocks over a commitment's keys

[`PqChain/Script/Core.lean`](chain/PqChain/Script/Core.lean) applies each
block to a key bundle and names the result, so that theorems can be stated
over one bundle. Each name has an `_eq_core` lemma, proved by `rfl`, giving
its term in LeanScript's core constructors.

| Output | Name | Block |
|---|---|---|
| Funding | `FundingKeys.output` | `funding` |
| `to_local` | `CommitKeys.toLocalOutput` | `toLocal` |
| `to_remote`, a wallet output, the PTLC-claim output | `PaymentKeys.output` | `toRemote` |
| Offered HTLC | `CommitKeys.offeredHtlc` | `offeredHtlc` |
| Received HTLC | `CommitKeys.receivedHtlc` | `receivedHtlc` |
| Second-level output | `CommitKeys.secondLevel` | `toLocal` |
| Offered PTLC | `CommitKeys.offeredPtlc` | `offeredPtlc` |
| Received PTLC | `CommitKeys.receivedPtlc` | `receivedPtlc` |

## The commitment transaction

From [`PqChain/Tx/Channel.lean`](chain/PqChain/Tx/Channel.lean). A commitment
is built from this state, and each HTLC or PTLC entry gets the tree of its
kind:

```lean4
inductive Lock where
  /-- An HTLC, with its `payment_hash`. -/
  | hash (paymentHash : Hash256)
  /-- A PTLC. -/
  | point

structure Entry where
  /-- Whether the commitment's owner offered it. -/
  offered : Bool
  /-- Its lock. -/
  lock : Lock
  /-- Its amount in satoshis. -/
  amount : UInt64
  /-- Its `cltv_expiry`. -/
  expiry : LockValue

def Entry.tree (k : CommitKeys) (e : Entry) : Output :=
  match e.offered, e.lock with
  | true, .hash h => k.offeredHtlc h
  | false, .hash h => k.receivedHtlc h e.expiry
  | true, .point => k.offeredPtlc
  | false, .point => k.receivedPtlc e.expiry

/-- The pay-to-anchor script `OP_1 <0x4e73>` (CT9). -/
def anchorScript : BtcLean.Script := scriptOf [0x51, 0x02, 0x4e, 0x73] (by decide)

structure Commitment where
  /-- The keys of the commitment's trees. -/
  keys : CommitKeys
  /-- The keys of the funding tree. -/
  fundingKeys : FundingKeys
  /-- The funding outpoint. -/
  funding : OutPoint
  /-- The amount of the funding output. -/
  fundingValue : UInt64
  /-- The owner's balance. -/
  toLocal : UInt64
  /-- The remote node's balance. -/
  toRemote : UInt64
  /-- The owner's `dust_limit_satoshis`. -/
  dustLimit : UInt64
  /-- The pending HTLCs and PTLCs. -/
  entries : List Entry
  /-- The obscured commitment number, 48 bits (CT2). -/
  obscured : Nat
```

The same file defines the commitment's output order (`Commitment.ordered`),
trimming (`trimmed`), the anchor's value, the lock time and sequence that
carry the obscured number, and `Commitment.tx`, and then `secondLevelTx`,
`ptlcClaimTx`, `closingTx` and the sweeps. [`PqChain/Tx/Build.lean`](chain/PqChain/Tx/Build.lean)
holds the general pieces: `txOut`, `leafWitness`, `spendPlan` and the
weight and virtual size.

## The wire messages

Each message the channel adds or changes carries a TLV set. Each set is a
structure with a schema, from which `Schema.encode`, `Schema.decode` and
`Schema.decodeLenient` of [`PqChain/Wire/Tlv.lean`](chain/PqChain/Wire/Tlv.lean)
give its codec.

| Message | Structure | File |
|---|---|---|
| `open_channel` and `accept_channel` | `OpenChannelTlvs` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean) |
| `funding_created` and `funding_signed` | `FundingCreatedTlvs` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean) |
| `channel_ready` | `ChannelReadyTlvs` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean) |
| `revoke_and_ack` | `RevokeAndAckTlvs` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean) |
| `channel_reestablish` | `ChannelReestablishTlvs` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean) |
| `shutdown` | `ShutdownTlvs` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean) |
| `closing_complete` | `ClosingCompleteTlvs` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean) |
| `closing_sig` | `ClosingSigTlvs` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean) |
| `commitment_signed` | `CommitmentSignedTlvs`, and the whole message `CommitmentSigned` | [`Messages.lean`](chain/PqChain/Wire/Messages.lean), [`CommitmentSigned.lean`](chain/PqChain/Wire/CommitmentSigned.lean) |

The fields and their TLV types are in
[`PqChain/Wire/Fields.lean`](chain/PqChain/Wire/Fields.lean). For example,
`shutdown` is:

```lean4
structure ShutdownTlvs where
  /-- Type 8. -/
  shutdownNonce : ShutdownNonce
  /-- Type 48. -/
  shutdownHybridNonce : ShutdownHybridNonce
  deriving DecidableEq
```

## Adding, settling and failing HTLCs

The off-chain updates are defined by the ledger model in
[`lean/PqChannels/Ledger`](lean/PqChannels/Ledger), which mirrors the Go
`ledger` package. This section quotes what an update does to a commitment's
table and to the balances. How the turn protocol orders and signs the
updates (`Ledger.sign`, `Ledger.receiveSig`, `Ledger.receiveRevocation`,
`Trans`) is in [`Ledger/Model.lean`](lean/PqChannels/Ledger/Model.lean) and
[`Ledger/Trans.lean`](lean/PqChannels/Ledger/Trans.lean) and is not quoted.

A commitment's table holds, for each party, the status of every HTLC or PTLC
it offered, by id. From [`Ledger/Types.lean`](lean/PqChannels/Ledger/Types.lean):

```lean4
inductive Status
  | absent
  | live
  | fulfilled
  | failed

structure HtlcKey where
  offerer : Party
  id : Nat

inductive LockKind
  | hash
  | point

inductive UpdateKind
  | add
  | fulfill
  | fail
```

An update applies to the table as follows. An add makes a new entry of the
sender's live; a fulfill or a fail settles an entry the other party offered:

```lean4
def Table.apply1 (sender : Party) (t : Table) (u : Update) : Table :=
  match u.kind with
  | .add => (t.set ⟨sender, u.id⟩ .live).setLock ⟨sender, u.id⟩ u.lock
  | .fulfill => t.set ⟨sender.other, u.id⟩ .fulfilled
  | .fail => t.set ⟨sender.other, u.id⟩ .failed

def Table.apply (t : Table) (sender : Party) (us : List Update) : Table :=
  us.foldl (Table.apply1 sender) t
```

A node adds with the next id of its own sequence, and may remove only an
entry the peer offered that is live in both commitments and not already
removed this turn (rules U1 to U3 and U6 of the turn protocol). From
[`Ledger/Model.lean`](lean/PqChannels/Ledger/Model.lean):

```lean4
def Ledger.removable (l : Ledger) (k : HtlcKey) (us : List Update) :
    Except Reason Unit :=
  if l.loc.table.status k ≠ .live ∨ l.rem.table.status k ≠ .live then
    .error .notRemovable
  else if removedIn us k.id then .error .alreadyRemoved
  else .ok ()

def Ledger.add (l : Ledger) (lock : LockKind) : Result :=
  match l.holderUpdates with
  | .error e => .error e
  | .ok us =>
    let u : Update :=
      ⟨.add, (l.loc.table.apply .local us).nextId .local, lock⟩
    .ok ({ l with turn := .building (us ++ [u]) }, ⟨none, [.update u]⟩)

def Ledger.remove (l : Ledger) (kind : UpdateKind) (id : Nat) : Result :=
  match l.holderUpdates with
  | .error e => .error e
  | .ok us =>
    match l.removable ⟨.remote, id⟩ us with
    | .error r => .error (.refuse r)
    | .ok () =>
      let u : Update := ⟨kind, id, .hash⟩
      .ok ({ l with turn := .building (us ++ [u]) }, ⟨none, [.update u]⟩)
```

The balances follow from the table. An offered entry leaves the offerer's
balance while it is live or fulfilled, returns when it is failed, and is
paid to the other party when it is fulfilled. From
[`Ledger/Amounts.lean`](lean/PqChannels/Ledger/Amounts.lean):

```lean4
structure Funding where
  amt : HtlcKey → Nat
  initLocal : Nat
  initRemote : Nat

/-- What has left the offerer's balance: its live and fulfilled HTLCs. -/
def Funding.out (f : Funding) (t : Table) (p : Party) : Nat :=
  sumFrom (fun i => f.amt ⟨p, i⟩) (fun s => s == .live || s == .fulfilled) 0
    (t.col p)

/-- What the offerer's fulfilled HTLCs paid to the other party. -/
def Funding.paid (f : Funding) (t : Table) (p : Party) : Nat :=
  sumFrom (fun i => f.amt ⟨p, i⟩) (fun s => s == .fulfilled) 0 (t.col p)

def Funding.balance (f : Funding) (t : Table) (p : Party) : Int :=
  (f.init p : Int) - f.out t p + f.paid t p.other
```

The theorems about these are listed in
[the formal README](README.md#headline-results). Among them, in every state
reachable within the channel's limits, the two balances and the amount
locked in live HTLCs add up to the two opening balances
(`conserved_reachableA`), and no balance is negative (`nonneg_reachableA`),
both in [`Ledger/Bounds.lean`](lean/PqChannels/Ledger/Bounds.lean).

## The payment hash

The ledger holds no payment hashes, amounts or expiries, and off chain a
fulfill carries no preimage: the pair model's frame for
`update_fulfill_htlc` has only `channel_id` and `id`
([`PqChain/Pair/Frame.lean`](chain/PqChain/Pair/Frame.lean)). So no Lean
definition checks a preimage when an HTLC is settled off chain.

The payment hash enters when a ledger commitment becomes a commitment
transaction. `Terms` supplies each entry's payment hash, amount and expiry,
and `entryOf` makes the commitment's entry, whose tree is then the offered
or received HTLC tree over that hash. From
[`PqChain/Flow/Ledger.lean`](chain/PqChain/Flow/Ledger.lean):

```lean4
structure Terms where
  /-- The ledger model's amounts: each entry's amount and the two opening
  balances, in satoshis. `local` is the node the ledger belongs to. -/
  funding : Ledger.Funding
  /-- The payment hash of an entry locked by a hash. -/
  paymentHash : Ledger.HtlcKey → Hash256
  /-- The `cltv_expiry` of an entry. -/
  expiry : Ledger.HtlcKey → LockValue

def entryOf (terms : Terms) (t : Ledger.Table) (owner : Ledger.Party) (key : Ledger.HtlcKey) :
    Entry where
  offered := key.offerer = owner
  lock :=
    match t.lock key with
    | .hash => .hash (terms.paymentHash key)
    | .point => .point
  amount := UInt64.ofNat (msatToSat (terms.funding.amt key))
  expiry := terms.expiry key
```

`commitmentOf` in the same file builds the whole commitment: the balances are
`Funding.balance` of each party and the entries are the table's live ones.

On chain, the preimage is what the success leaves check. A success spend
must carry a 32-byte SHA-256 preimage of the payment hash. From
[`PqChain/Props/Paths.lean`](chain/PqChain/Props/Paths.lean):

```lean4
def RevealsPreimage32 (wit : List (List UInt8)) (hash : List UInt8) : Prop :=
  ∃ x ∈ wit, x.length = 32 ∧ Sha256.sha256 x = hash

def RemoteSuccess (hash : Digest) : Prop :=
  ((rule.eccDisabled = false ∧
      SignedThrough rule ctx d wit (k.offeredSuccessEcc hash) k.remoteHtlc.1) ∨
    (SignedThrough rule ctx d wit (k.offeredSuccessHybrid hash) k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit (k.offeredSuccessHybrid hash) k.remotePqPayment.1)) ∧
  RevealsPreimage32 wit hash.1
```

`offeredHtlc_preimage` in [`PqChain/Props/Htlc.lean`](chain/PqChain/Props/Htlc.lean)
is the theorem: an accepted spend of an offered HTLC output that carries
neither the owner's HTLC signature nor the revocation key's signature shows
the preimage. `receivedHtlc_preimage` is the same for the owner's success
spend of a received HTLC.

## The channel on chain

[`PqChain/Flow/Machine.lean`](chain/PqChain/Flow/Machine.lean) is the
channel's life as transactions: its phases, and one action for each step,
with the transaction the step publishes. `update` is one whole turn, both
commitments replaced and both old ones revoked; the states inside a turn
belong to the turn protocol.

```lean4
structure Revoked where
  /-- The commitment. -/
  commitment : Commitment
  /-- Its per-commitment secret. -/
  secret : List UInt8

structure Channel where
  funding : OutPoint
  keys : FundingKeys
  value : UInt64
  factor : Nat
  opener : Commitment
  acceptor : Commitment
  /-- Every revoked commitment of either node, the latest first. -/
  revoked : List Revoked

inductive Phase where
  | unfunded
  | funded (ch : Channel)
  | closed
  | published (unspent : List Slot)
```

The actions, from the table at the top of `Machine.lean`:

| Action | From | Transaction | Spending path |
|---|---|---|---|
| `fund` | `unfunded` | `fundingTx` | |
| `update` | `funded` | none; each node hands over the secret of the commitment it revokes | |
| `close` | `funded` | `closingTx`, when nothing is pending | funding |
| `forceClose who` | `funded` | `Commitment.tx` of the current commitment of `who` | funding |
| `publishRevoked n` | `funded` | `Commitment.tx` of the `n`th revoked commitment: a breach | funding |
| `sweepLocal` | `published` | `toLocalSweep`, after `to_self_delay` | `Delayed` |
| `sweepRemote` | `published` | `toRemoteSweep` | `Payment` |
| `secondLevel` | `published` | `secondLevelTx` | `TwoKey`, or `OwnerSuccess` for a received HTLC |
| `remoteSuccess` | `published` | `spendTx` with the preimage | `RemoteSuccess` |
| `remoteTimeout` | `published` | `spendTx` after `cltv_expiry` | `RemoteTimeout` |
| `ptlcClaim` | `published` | `ptlcClaimTx` | `Claim` |
| `punish` | `published` | `spendTx` through a revocation leaf | `Revocation` |
| `bump` | `published` | `feeChild` on the anchor | |

Each action is a function of `Machine.lean` that returns the step's move,
or `none` when the step is refused, and `step` is the table that dispatches
on the phase and the action. `fire` adds the one check about the whole run:
no outpoint is spent twice.

```lean4
def step (rule : Rule) : Phase → Action → Option Move
  | .unfunded, .fund version lockTime coins keys value factor change opener acceptor =>
    openChannel rule version lockTime coins keys value factor change opener acceptor
  | .funded ch, .update opener acceptor openerSecret acceptorSecret =>
    ch.updated opener acceptor openerSecret acceptorSecret
  | .funded ch, .close version lockTime sequence leaf material outputs =>
    ch.closed rule version lockTime sequence leaf material outputs
  | .funded ch, .forceClose who leaf material =>
    ch.publish rule (ch.current who) leaf material
  | .funded ch, .publishRevoked index leaf material =>
    ch.revoked[index]?.bind fun r => ch.publish rule r.commitment leaf material
  | .published unspent, .sweepLocal i version lockTime hybrid material out =>
    sweepLocal rule unspent i version lockTime hybrid material out
  | .published unspent, .sweepRemote i version lockTime sequence hybrid material out =>
    sweepRemote rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .secondLevel i hybrid material =>
    secondLevel rule unspent i hybrid material
  | .published unspent, .remoteSuccess i version lockTime sequence hybrid material out =>
    remoteSuccess rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .remoteTimeout i version lockTime sequence hybrid material out =>
    remoteTimeout rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .ptlcClaim i hybrid material =>
    ptlcClaim rule unspent i hybrid material
  | .published unspent, .punish i version lockTime sequence hybrid material out =>
    punish rule unspent i version lockTime sequence hybrid material out
  | .published unspent, .bump i lockTime coin out =>
    bump rule unspent i lockTime coin out
  | _, _ => none
```

A step takes its signatures and secrets as material, and nothing in the
machine says who can produce them. A step that needs a lock checks it
against the transaction's own fields, as the script does; the consensus
rules that keep such a transaction out of a block until then are tied in
by the chain theorems of
[`PqChain/Chain/Timing.lean`](chain/PqChain/Chain/Timing.lean), listed in
each section below.

The theorems about whole runs, in
[`PqChain/Flow/Run.lean`](chain/PqChain/Flow/Run.lean):

| Theorem | What it says |
|---|---|
| `Run.value` | What the channel's outputs held at the start and what wallets added is what they hold at the end, what the run's transactions paid out of the channel, and what they left as fee |
| `Run.whole` | In a run from the first state to a cooperatively closed or resolved channel, what wallets put in is what the transactions paid out and left as fee |
| `Run.no_double_spend` | Along a run, the inputs of all the transactions are pairwise distinct outpoints |
| `Run.accepted` | In a run from the first state, a channel output a step spends was created by an earlier step's transaction, at the amount and tree the step spends it as, and the base-layer rule accepts the input's witness for that tree's root |
| `Kind.paths` ([`Resolution.lean`](chain/PqChain/Flow/Resolution.lean)) | Any accepted spend of a channel output, whoever built it, is on one of that output's paths |

## Cooperative close

The closing transaction spends the funding output through `funding_ecc`
(leaf 0) while ECC leaves are enabled, or through `funding_hybrid` (leaf 1).
Its version, lock time, sequence and outputs are parameters: the
specification takes them from BOLTs PR 1330 and does not restate them. From
[`PqChain/Tx/Channel.lean`](chain/PqChain/Tx/Channel.lean):

```lean4
def closingTx (rule : Rule) (version lockTime sequence : UInt32) (f : FundingKeys)
    (funding : OutPoint) (value : UInt64) (leaf : Nat) (material : Mat)
    (outputs : List TxOut) : Option Tx :=
  assemble version lockTime [spendPlan rule f.output leaf funding sequence value material]
    outputs
```

The machine's `close` step requires that neither commitment has a pending
HTLC or PTLC, that the outputs do not exceed the funding amount, and that
they pay the two balances as BOLT 2's simple close does: the closee's output
is its balance exactly, and is left out only when that balance is below its
dust limit, and the closer's output is at most its balance, the closer
paying the fee. From
[`Machine.lean`](chain/PqChain/Flow/Machine.lean):

```lean4
def closeSplit (closer closee closeeDust : UInt64) : List UInt64 → Bool
  | [] => closee < closeeDust
  | [x] => x == closee || (x ≤ closer && closee < closeeDust)
  | [x, y] => (x ≤ closer && y == closee) || (x == closee && y ≤ closer)
  | _ => false

def ClosePays (outputs : List TxOut) : Bool :=
  closeSplit ch.opener.toLocal ch.acceptor.toLocal ch.acceptor.dustLimit
      (outputs.map (·.value)) ||
    closeSplit ch.acceptor.toLocal ch.opener.toLocal ch.opener.dustLimit
      (outputs.map (·.value))

def closed (rule : Rule) (version lockTime sequence : UInt32) (leaf : Nat) (material : Mat)
    (outputs : List TxOut) : Option Move :=
  if ch.opener.entries.isEmpty ∧ ch.acceptor.entries.isEmpty ∧
      outSum outputs ≤ ch.value.toNat ∧ ch.ClosePays outputs = true then
    (closingTx rule version lockTime sequence ch.keys ch.funding ch.value leaf material
      outputs).map fun t => ⟨some t, [ch.slot], [], [], .closed⟩
  else none
```

The signatures travel in `shutdown`, `closing_complete` and `closing_sig`.
`closing_complete` carries, for each of the three closing transactions the
closer may sign, the ECC-leaf partial signature with its nonce and the
hybrid set. From [`PqChain/Wire/Messages.lean`](chain/PqChain/Wire/Messages.lean):

```lean4
structure ClosingCompleteTlvs where
  /-- Type 5, `closer_no_closee`. -/
  closerNoClosee : Option (CloserSig 5)
  /-- Type 6, `no_closer_closee`. -/
  noCloserClosee : Option (CloserSig 6)
  /-- Type 7, `closer_and_closee`. -/
  closerAndClosee : Option (CloserSig 7)
  /-- Type 45, `hybrid_closer_no_closee`. -/
  hybridCloserNoClosee : Option (HybridCloserSigField 45)
  /-- Type 46, `hybrid_no_closer_closee`. -/
  hybridNoCloserClosee : Option (HybridCloserSigField 46)
  /-- Type 47, `hybrid_closer_and_closee`. -/
  hybridCloserAndClosee : Option (HybridCloserSigField 47)
```

`ClosingSigTlvs` in the same file is the closee's answer: its signatures for
the one transaction it signs, and its next nonce for each funding leaf.

| Theorem | File | What it says |
|---|---|---|
| `closingTx_accepted` | `Tx/Channel.lean` | The closing transaction's funding input is accepted for the funding root |
| `closePays_le` | `Flow/Ledger.lean` | When the commitments are the two sides of a ledger commitment, a close that passes `ClosePays` pays at most the two ledger balances, rounded down to satoshis |
| `funding_spent_once` | `Chain/Timing.lean` | On a valid chain, under the freshness hypotheses (`Fresh`), the transaction a run publishes to spend the funding output is the only transaction of the chain that spends it |

## Second-level HTLC and PTLC transactions

The owner of a published commitment takes an HTLC or PTLC output through
its two-key leaf, which both nodes signed in advance: the timeout leaf of
an offered output (HTLC-timeout and PTLC-timeout) and the success leaf of a
received one (HTLC-success and PTLC-success). The transaction's output is
the second-level output, which is the `to_local` tree over the same keys, so
it is delayed by `to_self_delay` and revocable. From
[`Tx/Channel.lean`](chain/PqChain/Tx/Channel.lean):

```lean4
def secondLevelLeaf (e : Entry) (hybrid : Bool) : Nat :=
  match e.offered, hybrid with
  | true, false => 1
  | true, true => 4
  | false, false => 2
  | false, true => 5

def secondLevelTx (rule : Rule) (k : CommitKeys) (e : Entry) (prevout : OutPoint)
    (hybrid : Bool) (material : Mat) : Option Tx :=
  assemble 3 (if e.offered then UInt32.ofNat e.expiry.1 else 0)
    [spendPlan rule (e.tree k) (secondLevelLeaf e hybrid) prevout 0 e.amount material]
    [txOut rule k.secondLevel e.amount]
```

The transaction is version 3, has lock time `cltv_expiry` for a timeout and
0 for a success, one input with sequence 0, and one output of the entry's
amount. It pays no fee: the node that broadcasts it adds inputs, which the
remote node's `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` signature allows. For an
offered PTLC the remote node has a PTLC-claim transaction instead, which
pays the PTLC to its `to_remote` tree through the claim leaf:

```lean4
def ptlcClaimTx (rule : Rule) (k : CommitKeys) (amount : UInt64) (prevout : OutPoint)
    (hybrid : Bool) (material : Mat) : Option Tx :=
  assemble 3 0
    [spendPlan rule k.offeredPtlc (if hybrid then 5 else 2) prevout 0 amount material]
    [txOut rule k.toRemote.output amount]
```

The spending paths, from [`PqChain/Props/Paths.lean`](chain/PqChain/Props/Paths.lean):

```lean4
/-- **A spend through a two-key leaf**, the leaf a second-level
transaction spends (HT6, PT11): both nodes' HTLC signatures, and in the
hybrid leaf both per-commitment SHRINCS signatures as well. -/
def TwoKey : Prop :=
  (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit k.timeoutEcc k.localHtlc.1 ∧
    SignedThrough rule ctx d wit k.timeoutEcc k.remoteHtlc.1) ∨
  (SignedThrough rule ctx d wit k.timeoutHybrid k.localHtlc.1 ∧
    SignedThrough rule ctx d wit k.timeoutHybrid k.localPqHtlc.1 ∧
    SignedThrough rule ctx d wit k.timeoutHybrid k.remoteHtlc.1 ∧
    SignedThrough rule ctx d wit k.timeoutHybrid k.remotePqHtlc.1)

/-- **The claim of an offered PTLC**, by the PTLC-claim transaction: both
nodes' HTLC signatures, and in the hybrid leaf the remote node's SHRINCS
signature under `pq_payment_key` as well. -/
def Claim : Prop :=
  (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit k.claimEcc k.remoteHtlc.1 ∧
    SignedThrough rule ctx d wit k.claimEcc k.localHtlc.1) ∨
  (SignedThrough rule ctx d wit k.claimHybrid k.remoteHtlc.1 ∧
    SignedThrough rule ctx d wit k.claimHybrid k.remotePqPayment.1 ∧
    SignedThrough rule ctx d wit k.claimHybrid k.localHtlc.1)
```

`OwnerSuccess` in the same file is `TwoKey` over the received HTLC's success
leaves with a 32-byte preimage of the payment hash.

| Theorem | File | What it says |
|---|---|---|
| `secondLevelTx_accepted`, `secondLevelTx_fields` | `Tx/Channel.lean` | The input is accepted for the entry's tree root; the version, lock time, input and output are as above |
| `TwoKey.output_of_presigned` | `Props/Sighash.lean` | Under the presigning hypotheses, a two-key spend's output at its input's index is the output the remote node signed: for a second-level transaction, the second-level tree and the entry's amount |
| `TwoKey.lockTime_of_presigned` | `Props/Sighash.lean` | Under the same hypotheses, the spend has the version and lock time of the transaction the remote node signed, `cltv_expiry` for a timeout |
| `htlcTimeoutTx_after_expiry` | `Chain/Timing.lean` | An HTLC-timeout or PTLC-timeout transaction is only in a block above `cltv_expiry` |
| `htlcSuccessTx_final` | `Chain/Timing.lean` | An HTLC-success or PTLC-success transaction has lock time 0 and meets the finality rule at every height |
| `secondLevel_delay`, `secondLevel_confirms_after_delay` | `Props/Delay.lean`, `Chain/Timing.lean` | A spend of a second-level output that does not carry the revocation key's signature carries the delayed key's and meets `to_self_delay`, and on chain is at least `to_self_delay` blocks above it |
| `ptlcClaimTx_accepted`, `offeredPtlc_claim_reveals` | `Tx/Channel.lean`, `Ecc/Ptlc.lean` | The claim's input is accepted, and a claim of an offered PTLC reveals the payment scalar, under libp521's adaptor scheme |

## Other on-chain spends

After a commitment is published, its other outputs are spent as follows.
The owner sweeps `to_local`, and a second-level output, after
`to_self_delay`, through a delay leaf with the input's sequence set to the
delay. The remote node sweeps `to_remote` and a PTLC-claim output. The
remote node takes an offered HTLC with the preimage, and takes back a
received HTLC or PTLC after `cltv_expiry`. A fee-paying child spends the
anchor with a wallet coin. From [`Tx/Channel.lean`](chain/PqChain/Tx/Channel.lean):

```lean4
def toLocalSweep (rule : Rule) (version lockTime : UInt32) (k : CommitKeys)
    (prevout : OutPoint) (value : UInt64) (hybrid : Bool) (material : Mat) (out : TxOut) :
    Option Tx :=
  spendTx rule version lockTime
    [⟨prevout, value, k.toLocalOutput, if hybrid then 2 else 0,
      UInt32.ofNat k.toSelfDelay.1, material⟩] [out]

def toRemoteSweep (rule : Rule) (version lockTime sequence : UInt32) (p : PaymentKeys)
    (prevout : OutPoint) (value : UInt64) (hybrid : Bool) (material : Mat) (out : TxOut) :
    Option Tx :=
  spendTx rule version lockTime
    [⟨prevout, value, p.output, if hybrid then 1 else 0, sequence, material⟩] [out]

def anchorPlan (prevout : OutPoint) (sequence : UInt32) (value : UInt64) : InputPlan :=
  ⟨prevout, sequence, anchorOut value, fun _ => some []⟩

def feeChild (rule : Rule) (lockTime : UInt32) (anchor : OutPoint) (anchorValue : UInt64)
    (coin : Coin) (out : TxOut) : Option Tx :=
  assemble 3 lockTime [anchorPlan anchor coin.sequence anchorValue, coin.plan rule] [out]
```

The remote node's success and timeout spends are `spendTx` over the offered
or received tree through leaf 2 or 5 and leaf 1 or 4, in the machine's
`remoteSuccess` and `remoteTimeout`. The paths they take, from
[`Props/Paths.lean`](chain/PqChain/Props/Paths.lean):

```lean4
/-- **The owner's delayed spend** of output `d`: through
`to_local_delay_ecc` with the delayed key's signature, or through
`to_local_delay_hybrid` with that signature and the owner's SHRINCS
signature; and the relative lock `to_self_delay` is met. -/
def Delayed : Prop :=
  ((rule.eccDisabled = false ∧
      SignedThrough rule ctx d wit k.toLocal.delayEcc k.localDelayed.1) ∨
    (SignedThrough rule ctx d wit k.toLocal.delayHybrid k.localDelayed.1 ∧
      SignedThrough rule ctx d wit k.toLocal.delayHybrid k.localPqDelayed.1)) ∧
  k.toSelfDelay.1 ≠ 0 ∧ SequenceMet ctx k.toSelfDelay.1

/-- **The remote node's timeout spend** of a received HTLC or PTLC: its
HTLC signature, in the hybrid leaf its SHRINCS signature under
`pq_payment_key` as well; and the absolute lock `cltv_expiry` is met. -/
def RemoteTimeout (expiry : LockTime) : Prop :=
  ((rule.eccDisabled = false ∧
      SignedThrough rule ctx d wit (k.receivedTimeoutEcc expiry) k.remoteHtlc.1) ∨
    (SignedThrough rule ctx d wit (k.receivedTimeoutHybrid expiry) k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedTimeoutHybrid expiry) k.remotePqPayment.1)) ∧
  expiry.1 ≠ 0 ∧ LockTimeMet ctx expiry.1
```

`Payment` is the `to_remote` spend, and `RemoteSuccess` is quoted under
[The payment hash](#the-payment-hash).

| Theorem | File | What it says |
|---|---|---|
| `toLocal_delay` | `Props/Delay.lean` | Every accepted spend of `to_local` without the revocation key's signature carries the delayed key's signature and meets `to_self_delay`, which is not zero |
| `toLocal_confirms_after_delay` | `Chain/Timing.lean` | On chain, such a spend is at least `to_self_delay` blocks above the coin |
| `receivedHtlc_timeout_after_expiry`, `receivedPtlc_timeout_after_expiry` | `Chain/Timing.lean` | On chain, a spend of a received HTLC or PTLC without the owner's or the revocation key's signature is the remote node's timeout, in a block above `cltv_expiry`, for a `cltv_expiry` that is a nonzero height below 500,000,000 |
| `offeredHtlc_preimage`, `receivedHtlc_preimage` | `Props/Htlc.lean` | A spend of an offered HTLC without the owner's or the revocation key's signature, and a spend of a received HTLC that is not the remote timeout and has no revocation signature, has a preimage of the payment hash in its witness |

## Breach handling

A breach is the publication of a revoked commitment. The machine allows it,
as `publishRevoked`, because the chain cannot tell it from a current one,
and answers it with `punish`: a spend of `to_local`, a second-level output,
or an HTLC or PTLC output through a revocation leaf. From
[`Machine.lean`](chain/PqChain/Flow/Machine.lean):

```lean4
def punish (rule : Rule) (unspent : List Slot) (i : Nat) (version lockTime sequence : UInt32)
    (hybrid : Bool) (material : Mat) (out : TxOut) : Option Move :=
  match unspent[i]? with
  | some ⟨prevout, .toLocal k value⟩ =>
    if out.value ≤ value then
      (spendTx rule version lockTime
        [⟨prevout, value, k.toLocalOutput, if hybrid then 3 else 1, sequence, material⟩]
        [out]).map (resolve unspent i ⟨prevout, .toLocal k value⟩ [])
    else none
  | some ⟨prevout, .entry k e⟩ =>
    if out.value ≤ e.amount then
      (spendTx rule version lockTime
        [⟨prevout, e.amount, e.tree k, if hybrid then 3 else 0, sequence, material⟩]
        [out]).map (resolve unspent i ⟨prevout, .entry k e⟩ [])
    else none
  | _ => none
```

The `to_remote` output of a revoked commitment already pays the other node,
so `punish` does not cover it. A revocation is checked against the
commitment it revokes when it is handed over (`Channel.Reveals` in
`Machine.lean`), and the revocation leaves accept the revocation key's
signature, with, in the hybrid leaf, the remote node's SHRINCS signature and
the preimage of `per_commitment_hash` (`Revocation` in
[`Props/Paths.lean`](chain/PqChain/Props/Paths.lean)):

```lean4
/-- **A revocation the other node can check** (rule MV3): the secret hashes
to the `per_commitment_hash` of the commitment it revokes (KY6). -/
def Reveals (c : Commitment) (secret : List UInt8) : Prop :=
  Sha256.sha256 secret = c.keys.perCommitmentHash.1

/-- **A revocation spend** of output `d`: through the ECC revocation leaf
with the revocation key's signature, or through the hybrid revocation leaf
with that signature, the remote node's SHRINCS signature and a preimage of
`per_commitment_hash`. -/
def Revocation : Prop :=
  (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit k.revokeEcc k.revocation.1) ∨
  (SignedThrough rule ctx d wit k.revokeHybrid k.revocation.1 ∧
    SignedThrough rule ctx d wit k.revokeHybrid k.remotePqRevocation.1 ∧
    RevealsPreimage wit k.perCommitmentHash.1)
```

The breach theorems, in
[`PqChain/Flow/Resolution.lean`](chain/PqChain/Flow/Resolution.lean) unless
noted:

| Theorem | What it says |
|---|---|
| `update_hands_over` | After `update`, the channel holds, for each commitment the step revoked, a secret that hashes to its `per_commitment_hash` |
| `publishRevoked_secret` | For a channel that satisfies the invariant `ch.Wf`, when a revoked commitment is published, every output of it with revocation leaves has the `per_commitment_hash` whose secret the channel holds |
| `forceClose_unrevoked` | For a channel that satisfies `ch.Wf`, when a current commitment is published, no secret the channel holds hashes to its outputs' `per_commitment_hash` |
| `punish_needs` | A `punish` step's witness verifies under `revocation_pubkey`, and through the hybrid leaf has a preimage of `per_commitment_hash` |
| `revocation_first` ([`PqChain/Chain/Timing.lean`](chain/PqChain/Chain/Timing.lean)) | On a valid chain, a revocation spend included before `to_self_delay` runs out takes `to_local` first, and every spend of it carries the revocation key's signature |

What these do not say is listed in `Resolution.lean`'s header: nothing says a
step can be taken, the hand-off is data, and the ECC revocation key is not
derived from the secret, since rule KY1 is not modelled.

## The Go code

The Go packages build the same scripts, trees, transactions and messages.
How each is tied to these definitions, by a Goose proof or by test vectors,
is in [The Go code](chain/README.md#the-go-code) of the chain README. The
leaf scripts and trees are proved equal to the blocks above in
[`PqGoose/Script/LeavesPure.lean`](chain/PqGoose/Script/LeavesPure.lean) and
[`PqGoose/Script/Builders.lean`](chain/PqGoose/Script/Builders.lean).
