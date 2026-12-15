# The channel format in Lean: where each definition is

This page collects, in one place, the Lean definitions of the channel's keys,
output scripts, transactions and wire messages, with the definitions
themselves quoted and a link to each file. It is a map for readers who want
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
| Script and witness sizes | [`PqChain/Script/Sizes.lean`](chain/PqChain/Script/Sizes.lean) | `FundingKeys.script_lengths` and the others |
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

```lean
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

```lean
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

```lean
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

```lean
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

```lean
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

```lean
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

```lean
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

```lean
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

```lean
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

```lean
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

```lean
structure ShutdownTlvs where
  /-- Type 8. -/
  shutdownNonce : ShutdownNonce
  /-- Type 48. -/
  shutdownHybridNonce : ShutdownHybridNonce
  deriving DecidableEq
```

## The Go code

The Go packages build the same scripts, trees, transactions and messages.
How each is tied to these definitions, by a Goose proof or by test vectors,
is in [The Go code](chain/README.md#the-go-code) of the chain README. The
leaf scripts and trees are proved equal to the blocks above in
[`PqGoose/Script/LeavesPure.lean`](chain/PqGoose/Script/LeavesPure.lean) and
[`PqGoose/Script/Builders.lean`](chain/PqGoose/Script/Builders.lean).
