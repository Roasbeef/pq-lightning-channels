import PqChain.Script.Frags
import LeanScript.Examples.PqFunding
import LeanScript.Examples.PqToLocal

/-!
  # Keys and parameters of the channel's output trees

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The base-layer model takes a key as a byte string and reads its scheme off
  its length: 66 bytes is a P-521 key and 48 bytes is a SHRINCS key
  (`BtcLean.Script.Pq.keyScheme?`). The types here are those byte strings
  with their lengths, so that a P-521 key cannot be put where a script holds
  a SHRINCS key. Nothing checks that a key is a point on the curve.

  | Type | Bytes | Spec |
  |---|---:|---|
  | `P521Key` | 66 | the x coordinate of a P-521 key in a script (README, encodings) |
  | `PqKey` | 48 | a SHRINCS public key (README, encodings) |
  | `Digest` | 32 | `per_commitment_hash` (KY6) and `payment_hash` |
  | `LockTime` | below `2 ^ 31` | `to_self_delay` and `cltv_expiry` as script numbers |

  `FundingKeys` is the keys of the funding tree (FO1, FO2). `CommitKeys` is
  the keys of one commitment's trees, named from the side of the
  commitment's owner as document 3 names them: *local* is the owner and
  *remote* is the node that signs the commitment. How each key is derived
  (KY1 to KY11) is not modelled: a tree takes its keys as given.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

/-- A P-521 key as a script holds it: the 66-byte x coordinate. -/
abbrev P521Key := { k : List UInt8 // k.length = 66 }

/-- A SHRINCS public key: 48 bytes. -/
abbrev PqKey := { k : List UInt8 // k.length = 48 }

/-- A SHA-256 digest: 32 bytes. -/
abbrev Digest := { h : List UInt8 // h.length = 32 }

/-- A lock time a script can push and compare: below `2 ^ 31`. -/
abbrev LockTime := { n : Nat // n < 2 ^ 31 }

/-- `<key> OP_CHECKSIGVERIFY` for a P-521 key. -/
abbrev P521Key.verify (k : P521Key) : Frag := Frag.p521 k.1 k.2

/-- `<key> OP_CHECKSIG` for a P-521 key, as the end of a script. -/
abbrev P521Key.check (k : P521Key) : Tail := Tail.p521 k.1 k.2

/-- `<key> OP_CHECKSIGVERIFY` for a SHRINCS key. -/
abbrev PqKey.verify (k : PqKey) : Frag := Frag.shrincs k.1 k.2

/-- `<key> OP_CHECKSIG` for a SHRINCS key, as the end of a script. -/
abbrev PqKey.check (k : PqKey) : Tail := Tail.shrincs k.1 k.2

/-- The keys of the funding tree. -/
structure FundingKeys where
  /-- `P_agg`, the MuSig2 aggregate of the two `funding_pubkey`s (FO1). The
  model does not know it is an aggregate. -/
  pAgg : P521Key
  /-- `pq_funding_1`, the lesser of the two `pq_funding_key`s (FO2). -/
  pq1 : PqKey
  /-- `pq_funding_2`, the greater of the two `pq_funding_key`s (FO2). -/
  pq2 : PqKey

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
  localPqDelayed : PqKey
  /-- `remote_pq_revocation_key`, the remote node's `pq_revocation_key`
  (KY6). -/
  remotePqRevocation : PqKey
  /-- `remote_pq_payment_key`, the remote node's `pq_payment_key` (KY11). -/
  remotePqPayment : PqKey
  /-- `local_pq_htlc_key`, the owner's per-commitment key (KY10). -/
  localPqHtlc : PqKey
  /-- `remote_pq_htlc_key`, the signer's per-commitment key (KY8). -/
  remotePqHtlc : PqKey
  /-- `per_commitment_hash` (KY6). -/
  perCommitmentHash : Digest
  /-- `to_self_delay`. -/
  toSelfDelay : LockTime

/-- The keys of a `to_remote` tree: one P-521 key and one SHRINCS key. The
size tables take a wallet output to be this tree as well. -/
structure PaymentKeys where
  /-- The P-521 key. -/
  key : P521Key
  /-- The SHRINCS key. -/
  pqKey : PqKey

namespace CommitKeys

/-- The parameters of the commitment's `to_local` tree, in the form of
btclean's worked example. -/
def toLocal (k : CommitKeys) : LeanScript.Examples.ToLocal where
  delayedKey := k.localDelayed.1
  revocationKey := k.revocation.1
  pqDelayedKey := k.localPqDelayed.1
  pqRevocationKey := k.remotePqRevocation.1
  commitmentHash := k.perCommitmentHash.1
  delay := k.toSelfDelay.1
  delayedKey_length := k.localDelayed.2
  revocationKey_length := k.revocation.2
  pqDelayedKey_length := k.localPqDelayed.2
  pqRevocationKey_length := k.remotePqRevocation.2
  commitmentHash_length := k.perCommitmentHash.2
  delay_lt := k.toSelfDelay.2

/-- The keys of the commitment's `to_remote` tree (section 4.2). -/
def toRemote (k : CommitKeys) : PaymentKeys := ⟨k.remotePayment, k.remotePqPayment⟩

end CommitKeys

end PqChain.Script
