# The channel format in Lean: where each definition is

This page collects, in one place, the Lean definitions of the channel's keys,
output scripts, transactions and wire messages, and of what adding, settling
and failing an HTLC does, how the payment hash enters, and how a breach is
answered, with the definitions themselves quoted and a link to each file.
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
| Funding output | btclean [`LeanScript/Examples/PqFunding.lean`](https://github.com/Roasbeef/btclean/blob/79d6c2a6864491799cf9309040c455bb70215169/LeanScript/Examples/PqFunding.lean#L57) | `funding` |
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
checks all seven with `#guard_msgs`, btclean's three included, so the build
fails if a leaf's script changes.

### Funding

From btclean
[`LeanScript/Examples/PqFunding.lean`](https://github.com/Roasbeef/btclean/blob/79d6c2a6864491799cf9309040c455bb70215169/LeanScript/Examples/PqFunding.lean#L57):

```lean4
merkleroot funding (pAgg : P521Key) (pq1 pq2 : ShrincsKey) where
  | ecc    funding_ecc    => sig pAgg
  | hybrid funding_hybrid => sig pAgg, sig pq1, sig pq2
```

```text
leaf funding_ecc (ECC): <pAgg> OP_CHECKSIG
leaf funding_hybrid (PQC): <pAgg> OP_CHECKSIGVERIFY <pq1> OP_CHECKSIGVERIFY <pq2> OP_CHECKSIG
```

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

## The channel on chain, and breaches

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

A revocation is checked against the commitment it revokes (`Channel.Reveals`
in `Machine.lean`), and a breach is answered through a revocation leaf
(`Revocation` in [`PqChain/Props/Paths.lean`](chain/PqChain/Props/Paths.lean)):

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

The theorems that tie these together, in
[`PqChain/Flow/Resolution.lean`](chain/PqChain/Flow/Resolution.lean) unless
noted:

| Theorem | What it says |
|---|---|
| `update_hands_over` | After `update`, the channel holds, for each commitment the step revoked, a secret that hashes to its `per_commitment_hash` |
| `publishRevoked_secret` | For a channel that satisfies the invariant `ch.Wf`, when a revoked commitment is published, every output of it with revocation leaves has the `per_commitment_hash` whose secret the channel holds |
| `forceClose_unrevoked` | For a channel that satisfies `ch.Wf`, when a current commitment is published, no secret the channel holds hashes to its outputs' `per_commitment_hash` |
| `punish_needs` | A `punish` step's witness verifies under `revocation_pubkey`, and through the hybrid leaf has a preimage of `per_commitment_hash` |
| `Kind.paths` | Any accepted spend of a channel output, whoever built it, is on one of that output's paths |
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
