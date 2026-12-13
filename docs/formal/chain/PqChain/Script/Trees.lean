import PqChain.Script.Keys

/-!
  # Every leaf and every output tree of the channel

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  This module holds the definitions and nothing else: each leaf as a
  `LeanScript.Pq.Leaf` and each output as a `LeanScript.Pq.Output`. The
  theorems about them are in the other modules of `PqChain.Script` and name
  these terms, so a definition here can be replaced by another form of the
  same term, with a lemma that the two are equal, and no proof changes.

  | Output | Spec | Term |
  |---|---|---|
  | Funding | document 3, section 3, FO3 to FO5 | `FundingKeys.output` over `FundingKeys.ecc`, `FundingKeys.hybrid` |
  | `to_local` | section 4.1, CT6 | `CommitKeys.toLocalOutput` |
  | `to_remote`, a wallet output, the PTLC-claim output | section 4.2, CT7, and document 4, PT12 | `PaymentKeys.output` over `PaymentKeys.ecc`, `PaymentKeys.hybrid` |
  | Offered HTLC | section 4.4, HT1 | `CommitKeys.offeredHtlc` |
  | Received HTLC | section 4.5, HT2 | `CommitKeys.receivedHtlc` |
  | Second-level output | section 5, HT5 | `CommitKeys.secondLevel` |
  | Offered PTLC | document 4, section 5.1, PT7 | `CommitKeys.offeredPtlc` |
  | Received PTLC | document 4, section 5.2, PT10 | `CommitKeys.receivedPtlc` |

  The funding output and `to_local` are btclean's worked examples
  `LeanScript.Examples.funding` and `LeanScript.Examples.ToLocal.output`,
  used by import. The anchor is not a base-layer output and has no tree. It
  is `PqChain.Tx.anchorOut`.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq

/-! ## The funding output -/

namespace FundingKeys

variable (f : FundingKeys)

/-- `funding_ecc` (FO3). -/
abbrev ecc : Leaf := LeanScript.Examples.fundingEcc f.pAgg.1 f.pAgg.2

/-- `funding_hybrid` (FO3). -/
abbrev hybrid : Leaf :=
  LeanScript.Examples.fundingHybrid f.pAgg.1 f.pq1.1 f.pq2.1 f.pAgg.2 f.pq1.2 f.pq2.2

/-- The funding output (FO5): btclean's `funding` over these keys. Its
spend theorem is `LeanScript.Examples.funding_spend_iff`. -/
abbrev output : Output :=
  LeanScript.Examples.funding f.pAgg.1 f.pq1.1 f.pq2.1 f.pAgg.2 f.pq1.2 f.pq2.2

end FundingKeys

/-! ## `to_remote` -/

namespace PaymentKeys

variable (p : PaymentKeys)

/-- `to_remote_ecc`. -/
def ecc : Pq.Leaf := ⟨.ecc, [], p.key.check⟩

/-- `to_remote_hybrid`. -/
def hybrid : Pq.Leaf := ⟨.pqc, [p.key.verify], p.pqKey.check⟩

/-- The `to_remote` tree: the two leaves under one branch (CT7). -/
def output : Pq.Output := ⟨.branch (.leaf p.ecc) (.leaf p.hybrid)⟩

end PaymentKeys

/-! ## The leaves of the HTLC and PTLC outputs -/

namespace CommitKeys

variable (k : CommitKeys) (hash : Digest) (expiry : LockTime)

/-- `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` in
an ECC leaf. -/
def timeoutEcc : Pq.Leaf := ⟨.ecc, [k.localHtlc.verify], k.remoteHtlc.check⟩

/-- The two HTLC keys, each followed by its per-commitment SHRINCS key, in a
PQC leaf. -/
def timeoutHybrid : Pq.Leaf :=
  ⟨.pqc, [k.localHtlc.verify, k.localPqHtlc.verify, k.remoteHtlc.verify], k.remotePqHtlc.check⟩

/-- `offered_success_ecc`. -/
def offeredSuccessEcc : Pq.Leaf :=
  ⟨.ecc, [k.remoteHtlc.verify], Tail.sizedHash hash.1 hash.2⟩

/-- `offered_success_hybrid`. -/
def offeredSuccessHybrid : Pq.Leaf :=
  ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify], Tail.sizedHash hash.1 hash.2⟩

/-- `received_timeout_ecc`. -/
def receivedTimeoutEcc : Pq.Leaf :=
  ⟨.ecc, [k.remoteHtlc.verify], Tail.lock false expiry.1 expiry.2⟩

/-- `received_timeout_hybrid`. -/
def receivedTimeoutHybrid : Pq.Leaf :=
  ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify], Tail.lock false expiry.1 expiry.2⟩

/-- `received_success_ecc`. -/
def receivedSuccessEcc : Pq.Leaf :=
  ⟨.ecc, [Frag.sizedHashVerify .sha256 hash.1 ((Nat.le_of_eq hash.2).trans (by decide)), k.localHtlc.verify],
    k.remoteHtlc.check⟩

/-- `received_success_hybrid`. -/
def receivedSuccessHybrid : Pq.Leaf :=
  ⟨.pqc, [Frag.sizedHashVerify .sha256 hash.1 ((Nat.le_of_eq hash.2).trans (by decide)), k.localHtlc.verify,
      k.localPqHtlc.verify, k.remoteHtlc.verify],
    k.remotePqHtlc.check⟩

/-- `offered_ptlc_claim_ecc`: the two HTLC keys in the other order (PT8). -/
def claimEcc : Pq.Leaf := ⟨.ecc, [k.remoteHtlc.verify], k.localHtlc.check⟩

/-- `offered_ptlc_claim_hybrid` (PT9). -/
def claimHybrid : Pq.Leaf :=
  ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify], k.localHtlc.check⟩

/-- `htlc_revoke_ecc`, the script of `to_local_revoke_ecc`. -/
abbrev revokeEcc : Pq.Leaf := k.toLocal.revokeEcc

/-- `htlc_revoke_hybrid`, the script of `to_local_revoke_hybrid`. -/
abbrev revokeHybrid : Pq.Leaf := k.toLocal.revokeHybrid

end CommitKeys

/-! ## The trees -/

/-- The tree of rule HT1 over six leaves. -/
def htlcTree (a b c d e f : Leaf) : Output :=
  ⟨.branch (.branch (.branch (.leaf a) (.leaf b)) (.leaf c))
    (.branch (.branch (.leaf d) (.leaf e)) (.leaf f))⟩

namespace CommitKeys

variable (k : CommitKeys) (hash : Digest) (expiry : LockTime)

/-- The `to_local` output (CT6): btclean's `ToLocal.output` over these
keys. Its spend theorem is `LeanScript.Examples.ToLocal.spend_iff`. -/
abbrev toLocalOutput : Output := k.toLocal.output

/-- The output of an HTLC-timeout, HTLC-success, PTLC-timeout or
PTLC-success transaction (HT5, PT11): the four leaves and the shape of
`to_local`. -/
abbrev secondLevel : Output := k.toLocalOutput

/-- The offered HTLC output (section 4.4, HT1). -/
def offeredHtlc : Output :=
  htlcTree k.timeoutEcc (k.offeredSuccessEcc hash) k.revokeEcc k.timeoutHybrid
    (k.offeredSuccessHybrid hash) k.revokeHybrid

/-- The received HTLC output (section 4.5, HT2). -/
def receivedHtlc : Output :=
  htlcTree (k.receivedTimeoutEcc expiry) (k.receivedSuccessEcc hash) k.revokeEcc
    (k.receivedTimeoutHybrid expiry) (k.receivedSuccessHybrid hash) k.revokeHybrid

/-- The offered PTLC output (document 4, section 5.1, PT7): the offered HTLC
tree with the claim leaves in place of the success leaves. -/
def offeredPtlc : Output :=
  htlcTree k.timeoutEcc k.claimEcc k.revokeEcc k.timeoutHybrid k.claimHybrid k.revokeHybrid

/-- The received PTLC output (document 4, section 5.2, PT10): the received
HTLC tree with no hash check in the success leaves, which are then the
two-key leaves. -/
def receivedPtlc : Output :=
  htlcTree (k.receivedTimeoutEcc expiry) k.timeoutEcc k.revokeEcc
    (k.receivedTimeoutHybrid expiry) k.timeoutHybrid k.revokeHybrid

end CommitKeys

end PqChain.Script
