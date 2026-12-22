import PqChain.Script.Frags
import LeanScript.Examples.PqToLocalSpend

/-!
  # Keys and parameters of the channel's output trees

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The base-layer model takes a key as a byte string and reads its scheme off
  its length: 66 bytes is a P-521 key and 48 bytes is a SHRINCS key
  (`BtcLean.Script.Pq.keyScheme?`). The types of a key, a digest and a lock
  time are btclean's (`LeanScript/Pq/Key.lean`), the ones a `merkleroot`
  block takes. Each carries its length or its bound, so a P-521 key cannot
  be put where a script holds a SHRINCS key. Nothing checks that a key is a
  point on the curve.

  | Type | Is | Spec |
  |---|---|---|
  | `P521Key` | 66 bytes | the x coordinate of a P-521 key in a script (README, encodings) |
  | `ShrincsKey` | 48 bytes | a SHRINCS public key (README, encodings) |
  | `Hash256` | 32 bytes | `per_commitment_hash` (KY6) and `payment_hash` |
  | `LockValue` | a number below `2 ^ 31` | `to_self_delay` and `cltv_expiry` as script numbers |

  `PqKey`, `Digest` and `LockTime` are the names this package had for the
  last three before it took btclean's. They are abbreviations, kept for the
  statements of `PqChain.Props` that use them.

  `FundingKeys` is the keys of the funding tree (FO1, FO2). `CommitKeys` is
  the keys of one commitment's trees, named from the side of the
  commitment's owner as document 3 names them: *local* is the owner and
  *remote* is the node that signs the commitment. How each key is derived
  (KY1 to KY11) is not modelled: a tree takes its keys as given.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

/-- The package's earlier name of `ShrincsKey`. -/
abbrev PqKey := ShrincsKey

/-- The package's earlier name of `Hash256`. -/
abbrev Digest := Hash256

/-- The package's earlier name of `LockValue`. -/
abbrev LockTime := LockValue

/-- `<key> OP_CHECKSIGVERIFY` for a P-521 key. -/
abbrev _root_.LeanScript.Pq.P521Key.verify (k : P521Key) : Frag := Frag.p521 k.1 k.2

/-- `OP_DUP OP_SHA256 <SHA256(key)> OP_EQUALVERIFY OP_CHECKSIGVERIFY` for a
P-521 key. -/
abbrev _root_.LeanScript.Pq.P521Key.verifyByHash (k : P521Key) : Frag :=
  PqChain.Script.Frag.sigByHash k.1 (P521Key.ne_nil k)

/-- `<key> OP_CHECKSIG` for a P-521 key, as the end of a script. -/
abbrev _root_.LeanScript.Pq.P521Key.check (k : P521Key) : Tail := Tail.p521 k.1 k.2

/-- `<key> OP_CHECKSIGVERIFY` for a SHRINCS key. -/
abbrev _root_.LeanScript.Pq.ShrincsKey.verify (k : ShrincsKey) : Frag := Frag.shrincs k.1 k.2

/-- `<key> OP_CHECKSIG` for a SHRINCS key, as the end of a script. -/
abbrev _root_.LeanScript.Pq.ShrincsKey.check (k : ShrincsKey) : Tail := Tail.shrincs k.1 k.2

/-- The keys of the funding tree. -/
structure FundingKeys where
  /-- `P_agg`, the MuSig2 aggregate of the two `funding_pubkey`s (FO1). The
  model does not know it is an aggregate. -/
  pAgg : P521Key
  /-- `pq_funding_1`, the lesser of the two `pq_funding_key`s (FO2). -/
  pq1 : ShrincsKey
  /-- `pq_funding_2`, the greater of the two `pq_funding_key`s (FO2). -/
  pq2 : ShrincsKey

/-- The keys and parameters of the trees of one commitment, named from the
side of the commitment's owner. -/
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

/-- The keys of a `to_remote` tree: one P-521 key and one SHRINCS key. The
size tables take a wallet output to be this tree as well. -/
structure PaymentKeys where
  /-- The P-521 key. -/
  key : P521Key
  /-- The SHRINCS key. -/
  pqKey : ShrincsKey

namespace CommitKeys

/-- The parameters of the commitment's `to_local` tree, in the form of
btclean's worked example. -/
def toLocal (k : CommitKeys) : LeanScript.Examples.ToLocal where
  delayedKey := k.localDelayed
  revocationKey := k.revocation
  pqDelayedKey := k.localPqDelayed
  pqRevocationKey := k.remotePqRevocation
  commitmentHash := k.perCommitmentHash
  delay := k.toSelfDelay

/-- The keys of the commitment's `to_remote` tree (section 4.2). -/
def toRemote (k : CommitKeys) : PaymentKeys := ⟨k.remotePayment, k.remotePqPayment⟩

end CommitKeys

end PqChain.Script
