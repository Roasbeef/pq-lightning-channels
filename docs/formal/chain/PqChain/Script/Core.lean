import PqChain.Script.Keys
import PqChain.Script.Trees

/-!
  # The trees over a commitment's keys, and their core forms

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain/Script/Trees.lean` writes each output tree as a `merkleroot`
  block over separate keys. This module applies the blocks to the key
  bundles of `PqChain/Script/Keys.lean` and names each leaf and each tree,
  so the theorems of the other modules can be stated over a bundle. Every
  name is a block's output or a block's branch, and each `_eq_core` lemma
  gives the same term in the core constructors of `LeanScript.Pq`, with
  proof `rfl`. A leaf's script is a function of its term, so the lemmas
  also say that no script differs from the core form.

  | Output | Name | Block |
  |---|---|---|
  | Funding | `FundingKeys.output` over `FundingKeys.ecc`, `FundingKeys.hybrid` | `funding` |
  | `to_local` | `CommitKeys.toLocalOutput` | `toLocal` |
  | `to_remote`, a wallet output, the PTLC-claim output | `PaymentKeys.output` over `PaymentKeys.ecc`, `PaymentKeys.hybrid` | `toRemote` |
  | Offered HTLC | `CommitKeys.offeredHtlc` | `offeredHtlc` |
  | Received HTLC | `CommitKeys.receivedHtlc` | `receivedHtlc` |
  | Second-level output | `CommitKeys.secondLevel` | `toLocal` |
  | Offered PTLC | `CommitKeys.offeredPtlc` | `offeredPtlc` |
  | Received PTLC | `CommitKeys.receivedPtlc` | `receivedPtlc` |

  Several leaves of the specification are the same script over the same
  keys and are one name here, as `PqChain/Script/HtlcLeaves.lean` lists.
  The `Leaf_eq` lemmas give the name of each branch of each block.

  `htlcTree` is the shape a six-leaf block builds. It is not the term rule
  HT1 writes, which puts the pair of each half before the revocation leaf,
  but a branch hash sorts its children, so the two have the same root and
  give every leaf the same proof:

  * `htlcTree_root_eq_spec`: the root is that of the tree as rule HT1
    writes it.
  * `htlcTree_mem_proofs_iff_spec`: a leaf has a proof in one tree exactly
    when it has that proof in the other.

  The leaves of `htlcTree a b c d e f` are in the order of the blocks,
  `c, a, b, f, d, e`: the revocation leaf of each half is first.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq

/-! ## The funding output -/

namespace FundingKeys

variable (f : FundingKeys)

/-- `funding_ecc` (FO3). -/
abbrev ecc : Leaf := LeanScript.Examples.fundingEcc f.pAgg f.pq1 f.pq2

/-- `funding_hybrid` (FO3). -/
abbrev hybrid : Leaf := LeanScript.Examples.fundingHybrid f.pAgg f.pq1 f.pq2

/-- The funding output (FO5): btclean's `funding` block over these keys. Its
spend theorem is `LeanScript.Examples.funding_spend_iff`. -/
abbrev output : Output := LeanScript.Examples.funding f.pAgg f.pq1 f.pq2

/-- The funding output in core constructors. -/
theorem output_eq_core :
    f.output = ⟨.branch (.leaf ⟨.ecc, [], f.pAgg.check⟩)
      (.leaf ⟨.pqc, [f.pAgg.verify, f.pq1.verify], f.pq2.check⟩)⟩ := rfl

end FundingKeys

/-! ## `to_remote` -/

namespace PaymentKeys

variable (p : PaymentKeys)

/-- `to_remote_ecc`. -/
def ecc : Pq.Leaf := toRemote.branch p.key p.pqKey .to_remote_ecc

/-- `to_remote_hybrid`. -/
def hybrid : Pq.Leaf := toRemote.branch p.key p.pqKey .to_remote_hybrid

/-- The `to_remote` tree (CT7): the `toRemote` block over these keys. -/
def output : Pq.Output := toRemote p.key p.pqKey

/-- `to_remote_ecc` in core constructors. -/
theorem ecc_eq_core : p.ecc = ⟨.ecc, [], p.key.check⟩ := rfl

/-- `to_remote_hybrid` in core constructors. -/
theorem hybrid_eq_core : p.hybrid = ⟨.pqc, [p.key.verify], p.pqKey.check⟩ := rfl

/-- The `to_remote` tree is the two leaves under one branch. -/
theorem output_eq_core : p.output = ⟨.branch (.leaf p.ecc) (.leaf p.hybrid)⟩ := rfl

end PaymentKeys

/-! ## The blocks over a commitment's keys -/

namespace CommitKeys

variable (k : CommitKeys) (hash : Hash256) (expiry : LockValue)

/-- The leaf of a branch of the commitment's offered HTLC output. -/
abbrev offeredHtlcLeaf (br : LeanScript.Examples.offeredHtlc.Branch) : Leaf :=
  LeanScript.Examples.offeredHtlc.branch k.localHtlc k.remoteHtlc k.revocation k.localPqHtlc
    k.remotePqHtlc k.remotePqPayment k.remotePqRevocation hash k.perCommitmentHash br

/-- The leaf of a branch of the commitment's received HTLC output. -/
abbrev receivedHtlcLeaf (br : receivedHtlc.Branch) : Leaf :=
  receivedHtlc.branch k.localHtlc k.remoteHtlc k.revocation k.localPqHtlc k.remotePqHtlc
    k.remotePqPayment k.remotePqRevocation hash k.perCommitmentHash expiry br

/-- The leaf of a branch of the commitment's offered PTLC output. -/
abbrev offeredPtlcLeaf (br : offeredPtlc.Branch) : Leaf :=
  offeredPtlc.branch k.localHtlc k.remoteHtlc k.revocation k.localPqHtlc k.remotePqHtlc
    k.remotePqPayment k.remotePqRevocation k.perCommitmentHash br

/-- The leaf of a branch of the commitment's received PTLC output. -/
abbrev receivedPtlcLeaf (br : receivedPtlc.Branch) : Leaf :=
  receivedPtlc.branch k.localHtlc k.remoteHtlc k.revocation k.localPqHtlc k.remotePqHtlc
    k.remotePqPayment k.remotePqRevocation k.perCommitmentHash expiry br

/-! ## The leaves of the HTLC and PTLC outputs -/

/-- `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` in
an ECC leaf: `offered_timeout_ecc`, `offered_ptlc_timeout_ecc` and
`received_ptlc_success_ecc`. -/
def timeoutEcc : Pq.Leaf := k.offeredPtlcLeaf .offered_ptlc_timeout_ecc

/-- The two HTLC keys, each followed by its per-commitment SHRINCS key, in a
PQC leaf: `offered_timeout_hybrid`, `offered_ptlc_timeout_hybrid` and
`received_ptlc_success_hybrid`. -/
def timeoutHybrid : Pq.Leaf := k.offeredPtlcLeaf .offered_ptlc_timeout_hybrid

/-- `offered_success_ecc`. -/
def offeredSuccessEcc : Pq.Leaf := k.offeredHtlcLeaf hash .success_ecc

/-- `offered_success_hybrid`. -/
def offeredSuccessHybrid : Pq.Leaf := k.offeredHtlcLeaf hash .success_hybrid

/-- `received_timeout_ecc` and `received_ptlc_timeout_ecc`. -/
def receivedTimeoutEcc : Pq.Leaf := k.receivedPtlcLeaf expiry .received_ptlc_timeout_ecc

/-- `received_timeout_hybrid` and `received_ptlc_timeout_hybrid`. -/
def receivedTimeoutHybrid : Pq.Leaf := k.receivedPtlcLeaf expiry .received_ptlc_timeout_hybrid

/-- `received_success_ecc`. The hash does not depend on the expiry, and the
leaf is read off the block at the commitment's `to_self_delay`. -/
def receivedSuccessEcc : Pq.Leaf := k.receivedHtlcLeaf hash k.toSelfDelay .received_success_ecc

/-- `received_success_hybrid`. -/
def receivedSuccessHybrid : Pq.Leaf :=
  k.receivedHtlcLeaf hash k.toSelfDelay .received_success_hybrid

/-- `offered_ptlc_claim_ecc`: the two HTLC keys in the other order (PT8). -/
def claimEcc : Pq.Leaf := k.offeredPtlcLeaf .offered_ptlc_claim_ecc

/-- `offered_ptlc_claim_hybrid` (PT9). -/
def claimHybrid : Pq.Leaf := k.offeredPtlcLeaf .offered_ptlc_claim_hybrid

/-- `htlc_revoke_ecc`, the script of `to_local_revoke_ecc`. -/
abbrev revokeEcc : Pq.Leaf := k.toLocal.revokeEcc

/-- `htlc_revoke_hybrid`, the script of `to_local_revoke_hybrid`. -/
abbrev revokeHybrid : Pq.Leaf := k.toLocal.revokeHybrid

/-! ## The leaves in core constructors -/

/-- The ECC two-key leaf in core constructors. -/
theorem timeoutEcc_eq_core :
    k.timeoutEcc = ⟨.ecc, [k.localHtlc.verify], k.remoteHtlc.check⟩ := rfl

/-- The hybrid two-key leaf in core constructors. -/
theorem timeoutHybrid_eq_core :
    k.timeoutHybrid =
      ⟨.pqc, [k.localHtlc.verify, k.localPqHtlc.verify, k.remoteHtlc.verify],
        k.remotePqHtlc.check⟩ := rfl

/-- `offered_success_ecc` in core constructors. -/
theorem offeredSuccessEcc_eq_core :
    k.offeredSuccessEcc hash = ⟨.ecc, [k.remoteHtlc.verify], Tail.sizedHash hash.1 hash.2⟩ := rfl

/-- `offered_success_hybrid` in core constructors. -/
theorem offeredSuccessHybrid_eq_core :
    k.offeredSuccessHybrid hash =
      ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify],
        Tail.sizedHash hash.1 hash.2⟩ := rfl

/-- `received_timeout_ecc` in core constructors. -/
theorem receivedTimeoutEcc_eq_core :
    k.receivedTimeoutEcc expiry =
      ⟨.ecc, [k.remoteHtlc.verify], Tail.lock false expiry.1 expiry.2⟩ := rfl

/-- `received_timeout_hybrid` in core constructors. -/
theorem receivedTimeoutHybrid_eq_core :
    k.receivedTimeoutHybrid expiry =
      ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify],
        Tail.lock false expiry.1 expiry.2⟩ := rfl

/-- `received_success_ecc` in core constructors. -/
theorem receivedSuccessEcc_eq_core :
    k.receivedSuccessEcc hash =
      ⟨.ecc, [Frag.sizedHashVerify .sha256 hash.1 ((Nat.le_of_eq hash.2).trans (by decide)),
          k.localHtlc.verify],
        k.remoteHtlc.check⟩ := rfl

/-- `received_success_hybrid` in core constructors. -/
theorem receivedSuccessHybrid_eq_core :
    k.receivedSuccessHybrid hash =
      ⟨.pqc, [Frag.sizedHashVerify .sha256 hash.1 ((Nat.le_of_eq hash.2).trans (by decide)),
          k.localHtlc.verify, k.localPqHtlc.verify, k.remoteHtlc.verify],
        k.remotePqHtlc.check⟩ := rfl

/-- `offered_ptlc_claim_ecc` in core constructors. -/
theorem claimEcc_eq_core :
    k.claimEcc = ⟨.ecc, [k.remoteHtlc.verify], k.localHtlc.check⟩ := rfl

/-- `offered_ptlc_claim_hybrid` in core constructors. -/
theorem claimHybrid_eq_core :
    k.claimHybrid =
      ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify], k.localHtlc.check⟩ := rfl

/-- `htlc_revoke_ecc` in core constructors. -/
theorem revokeEcc_eq_core : k.revokeEcc = ⟨.ecc, [], k.revocation.check⟩ := rfl

/-- `htlc_revoke_hybrid` in core constructors. -/
theorem revokeHybrid_eq_core :
    k.revokeHybrid =
      ⟨.pqc, [k.revocation.verify,
          Frag.hashVerify .sha256 k.perCommitmentHash.1
            ((Nat.le_of_eq k.perCommitmentHash.2).trans (by decide))],
        k.remotePqRevocation.check⟩ := rfl

/-! ## The name of each branch of each block -/

/-- The leaves of the offered HTLC block, by branch. -/
theorem offeredHtlcLeaf_eq (br : LeanScript.Examples.offeredHtlc.Branch) :
    k.offeredHtlcLeaf hash br =
      match br with
      | .revoke_ecc => k.revokeEcc
      | .timeout_ecc => k.timeoutEcc
      | .success_ecc => k.offeredSuccessEcc hash
      | .revoke_hybrid => k.revokeHybrid
      | .timeout_hybrid => k.timeoutHybrid
      | .success_hybrid => k.offeredSuccessHybrid hash := by
  cases br <;> rfl

/-- The leaves of the received HTLC block, by branch. -/
theorem receivedHtlcLeaf_eq (br : receivedHtlc.Branch) :
    k.receivedHtlcLeaf hash expiry br =
      match br with
      | .htlc_revoke_ecc => k.revokeEcc
      | .received_timeout_ecc => k.receivedTimeoutEcc expiry
      | .received_success_ecc => k.receivedSuccessEcc hash
      | .htlc_revoke_hybrid => k.revokeHybrid
      | .received_timeout_hybrid => k.receivedTimeoutHybrid expiry
      | .received_success_hybrid => k.receivedSuccessHybrid hash := by
  cases br <;> rfl

/-- The leaves of the offered PTLC block, by branch. -/
theorem offeredPtlcLeaf_eq (br : offeredPtlc.Branch) :
    k.offeredPtlcLeaf br =
      match br with
      | .htlc_revoke_ecc => k.revokeEcc
      | .offered_ptlc_timeout_ecc => k.timeoutEcc
      | .offered_ptlc_claim_ecc => k.claimEcc
      | .htlc_revoke_hybrid => k.revokeHybrid
      | .offered_ptlc_timeout_hybrid => k.timeoutHybrid
      | .offered_ptlc_claim_hybrid => k.claimHybrid := by
  cases br <;> rfl

/-- The leaves of the received PTLC block, by branch. -/
theorem receivedPtlcLeaf_eq (br : receivedPtlc.Branch) :
    k.receivedPtlcLeaf expiry br =
      match br with
      | .htlc_revoke_ecc => k.revokeEcc
      | .received_ptlc_timeout_ecc => k.receivedTimeoutEcc expiry
      | .received_ptlc_success_ecc => k.timeoutEcc
      | .htlc_revoke_hybrid => k.revokeHybrid
      | .received_ptlc_timeout_hybrid => k.receivedTimeoutHybrid expiry
      | .received_ptlc_success_hybrid => k.timeoutHybrid := by
  cases br <;> rfl

end CommitKeys

/-! ## The trees -/

/-- The tree a six-leaf block builds, for the leaves of rule HT1 in the
rule's order: `a` and `b` are the timeout and the success or claim leaf of
the ECC half and `c` its revocation leaf, and `d`, `e`, `f` are those of
the PQC half. -/
def htlcTree (a b c d e f : Leaf) : Output :=
  ⟨.branch (.branch (.leaf c) (.branch (.leaf a) (.leaf b)))
    (.branch (.leaf f) (.branch (.leaf d) (.leaf e)))⟩

/-- The tree as rule HT1 writes it: in each half the pair first and the
revocation leaf second. -/
def htlcTreeSpec (a b c d e f : Leaf) : Output :=
  ⟨.branch (.branch (.branch (.leaf a) (.leaf b)) (.leaf c))
    (.branch (.branch (.leaf d) (.leaf e)) (.leaf f))⟩

/-- The tree of a six-leaf block has the root rule HT1 gives. -/
theorem htlcTree_root_eq_spec (a b c d e f : Leaf) (rule : Rule) :
    (htlcTree a b c d e f).root rule = (htlcTreeSpec a b c d e f).root rule := by
  simp only [htlcTree, htlcTreeSpec, Output.root, TapTree.root]
  rw [Taproot.tapBranchHash_comm (Taproot.tapLeafHash (Output.leafKey rule c).1 (Output.leafKey rule c).2),
    Taproot.tapBranchHash_comm (Taproot.tapLeafHash (Output.leafKey rule f).1 (Output.leafKey rule f).2)]

/-- A leaf has a proof in the tree of a six-leaf block exactly when it has
that proof in the tree as rule HT1 writes it. -/
theorem htlcTree_mem_proofs_iff_spec (a b c d e f : Leaf) (rule : Rule) (l : Leaf)
    (proof : List UInt8) :
    (l, proof) ∈ (htlcTree a b c d e f).proofs rule ↔
      (l, proof) ∈ (htlcTreeSpec a b c d e f).proofs rule := by
  have hc := Taproot.tapBranchHash_comm (Taproot.tapLeafHash (Output.leafKey rule c).1 (Output.leafKey rule c).2)
  have hf := Taproot.tapBranchHash_comm (Taproot.tapLeafHash (Output.leafKey rule f).1 (Output.leafKey rule f).2)
  simp only [htlcTree, htlcTreeSpec, Output.proofs, TapTree.paths, TapTree.root, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, hc, hf]
  tauto

namespace CommitKeys

variable (k : CommitKeys) (hash : Hash256) (expiry : LockValue)

/-- The `to_local` output (CT6): btclean's `toLocal` block over these
keys. Its spend theorem is `LeanScript.Examples.ToLocal.spend_iff`. -/
abbrev toLocalOutput : Output := k.toLocal.output

/-- The output of an HTLC-timeout, HTLC-success, PTLC-timeout or
PTLC-success transaction (HT5, PT11): the four leaves and the shape of
`to_local`. -/
abbrev secondLevel : Output := k.toLocalOutput

/-- The offered HTLC output (section 4.4, HT1): btclean's `offeredHtlc`
block over these keys. -/
def offeredHtlc : Output :=
  LeanScript.Examples.offeredHtlc k.localHtlc k.remoteHtlc k.revocation k.localPqHtlc
    k.remotePqHtlc k.remotePqPayment k.remotePqRevocation hash k.perCommitmentHash

/-- The received HTLC output (section 4.5, HT2): the `receivedHtlc` block
over these keys. -/
def receivedHtlc : Output :=
  Script.receivedHtlc k.localHtlc k.remoteHtlc k.revocation k.localPqHtlc k.remotePqHtlc
    k.remotePqPayment k.remotePqRevocation hash k.perCommitmentHash expiry

/-- The offered PTLC output (document 4, section 5.1, PT7): the
`offeredPtlc` block over these keys. -/
def offeredPtlc : Output :=
  Script.offeredPtlc k.localHtlc k.remoteHtlc k.revocation k.localPqHtlc k.remotePqHtlc
    k.remotePqPayment k.remotePqRevocation k.perCommitmentHash

/-- The received PTLC output (document 4, section 5.2, PT10): the
`receivedPtlc` block over these keys. -/
def receivedPtlc : Output :=
  Script.receivedPtlc k.localHtlc k.remoteHtlc k.revocation k.localPqHtlc k.remotePqHtlc
    k.remotePqPayment k.remotePqRevocation k.perCommitmentHash expiry

/-- The `to_local` output is the four leaves in two pairs. -/
theorem toLocalOutput_eq_core :
    k.toLocalOutput =
      ⟨.branch (.branch (.leaf k.toLocal.delayEcc) (.leaf k.toLocal.revokeEcc))
        (.branch (.leaf k.toLocal.delayHybrid) (.leaf k.toLocal.revokeHybrid))⟩ := rfl

/-- `to_local_delay_ecc` in core constructors. -/
theorem toLocal_delayEcc_eq_core :
    k.toLocal.delayEcc =
      ⟨.ecc, [k.localDelayed.verify], Tail.lock true k.toSelfDelay.1 k.toSelfDelay.2⟩ := rfl

/-- `to_local_delay_hybrid` in core constructors. -/
theorem toLocal_delayHybrid_eq_core :
    k.toLocal.delayHybrid =
      ⟨.pqc, [k.localDelayed.verify, k.localPqDelayed.verify],
        Tail.lock true k.toSelfDelay.1 k.toSelfDelay.2⟩ := rfl

/-- The offered HTLC output is the HT1 tree of its six leaves. -/
theorem offeredHtlc_eq_htlcTree :
    k.offeredHtlc hash =
      htlcTree k.timeoutEcc (k.offeredSuccessEcc hash) k.revokeEcc k.timeoutHybrid
        (k.offeredSuccessHybrid hash) k.revokeHybrid := rfl

/-- The received HTLC output is the HT1 tree of its six leaves. -/
theorem receivedHtlc_eq_htlcTree :
    k.receivedHtlc hash expiry =
      htlcTree (k.receivedTimeoutEcc expiry) (k.receivedSuccessEcc hash) k.revokeEcc
        (k.receivedTimeoutHybrid expiry) (k.receivedSuccessHybrid hash) k.revokeHybrid := rfl

/-- The offered PTLC output is the HT1 tree of its six leaves: the offered
HTLC tree with the claim leaves in place of the success leaves. -/
theorem offeredPtlc_eq_htlcTree :
    k.offeredPtlc =
      htlcTree k.timeoutEcc k.claimEcc k.revokeEcc k.timeoutHybrid k.claimHybrid
        k.revokeHybrid := rfl

/-- The received PTLC output is the HT1 tree of its six leaves: the
received HTLC tree with the two-key leaves in place of the success
leaves. -/
theorem receivedPtlc_eq_htlcTree :
    k.receivedPtlc expiry =
      htlcTree (k.receivedTimeoutEcc expiry) k.timeoutEcc k.revokeEcc
        (k.receivedTimeoutHybrid expiry) k.timeoutHybrid k.revokeHybrid := rfl

end CommitKeys

end PqChain.Script
