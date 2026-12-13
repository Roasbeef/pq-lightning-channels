import PqChain.Script.ToRemote
import PqChain.Script.HtlcTree

/-!
  # Every output tree of the channel

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. Each theorem says which witnesses the base-layer
  rule accepts, in terms of what the rule's two verification parameters
  accept. Unforgeability and the absence of hash collisions are not proved
  and not assumed, except for `Output.Binding`, the hypothesis that no
  tagged-hash input of the tree at hand has a second preimage.

  | Output | Spec | Definition | Leaves |
  |---|---|---|---:|
  | Funding | document 3, section 3, FO3 to FO6 | `FundingKeys.output`, btclean's `funding` | 2 |
  | `to_local` | section 4.1, CT6 | `CommitKeys.toLocalOutput`, btclean's `ToLocal.output` | 4 |
  | `to_remote` | section 4.2, CT7 | `PaymentKeys.output` | 2 |
  | Anchor | section 4.3, CT9 | not a base-layer output, see `PqChain.Tx` | none |
  | Offered HTLC | section 4.4, HT1 | `CommitKeys.offeredHtlc` | 6 |
  | Received HTLC | section 4.5, HT2 | `CommitKeys.receivedHtlc` | 6 |
  | Second level | section 5, HT5 | `CommitKeys.secondLevel`, the `to_local` tree | 4 |
  | Offered PTLC | document 4, section 5.1, PT7 | `CommitKeys.offeredPtlc` | 6 |
  | Received PTLC | document 4, section 5.2, PT10 | `CommitKeys.receivedPtlc` | 6 |
  | PTLC-claim output | document 4, PT12 | `PaymentKeys.output` of the remote node | 2 |

  The funding tree and the `to_local` tree are btclean's worked examples,
  imported and not restated. Their spend theorems are
  `LeanScript.Examples.funding_spend_iff` and
  `LeanScript.Examples.ToLocal.spend_iff`; this module adds the statements
  for the rule with ECC leaves disabled.

  For each tree `*_proofs` gives the leaves in order with the length of each
  leaf's proof: 33 bytes at depth 1, 65 at depth 2 and 97 at depth 3, one
  byte of leaf version and 32 bytes for each level (rule BL8).
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq

/-! ## Proof lengths -/

/-- The leaves of a two-leaf tree and the lengths of their proofs. -/
theorem pair_proofs (a b : Leaf) (rule : Rule) :
    ((Output.mk (.branch (.leaf a) (.leaf b))).proofs rule).map (fun p => (p.1, p.2.length)) =
      [(a, 33), (b, 33)] := by
  simp [Output.proofs, TapTree.paths, MerkleProof.encode, TapTree.root_length]

/-- The leaves of a four-leaf tree of the `to_local` shape and the lengths
of their proofs. -/
theorem quad_proofs (a b c d : Leaf) (rule : Rule) :
    ((Output.mk (.branch (.branch (.leaf a) (.leaf b)) (.branch (.leaf c) (.leaf d)))).proofs
      rule).map (fun p => (p.1, p.2.length)) = [(a, 65), (b, 65), (c, 65), (d, 65)] := by
  simp [Output.proofs, TapTree.paths, MerkleProof.encode, TapTree.root_length]

/-- The leaves of a tree of the HT1 shape and the lengths of their proofs. -/
theorem htlcTree_proofs (a b c d e f : Leaf) (rule : Rule) :
    ((htlcTree a b c d e f).proofs rule).map (fun p => (p.1, p.2.length)) =
      [(a, 97), (b, 97), (c, 65), (d, 97), (e, 97), (f, 65)] := by
  simp [htlcTree, Output.proofs, TapTree.paths, MerkleProof.encode, TapTree.root_length]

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

/-- `funding_ecc` is 68 bytes and `funding_hybrid` is 168. -/
theorem script_lengths : f.ecc.script.length = 68 ∧ f.hybrid.script.length = 168 :=
  ⟨LeanScript.Examples.fundingEcc_script_length,
    LeanScript.Examples.fundingHybrid_script_length⟩

/-- Both funding leaves have a 33-byte proof. -/
theorem output_proofs (rule : Rule) :
    (f.output.proofs rule).map (fun p => (p.1, p.2.length)) = [(f.ecc, 33), (f.hybrid, 33)] :=
  pair_proofs _ _ rule

/-- **The funding output with ECC leaves disabled.** The rule accepts
exactly `<pq_sig_2> <pq_sig_1> <musig2_hybrid_sig>` with `funding_hybrid`'s
script and proof, the three items accepted under `pq_funding_2`,
`pq_funding_1` and `P_agg`. -/
theorem disabled_spend_iff (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : f.output.Binding rule) {flags : Flags} (hact : Active rule flags)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (f.output.root rule) = .ok () ↔
      ∃ pqSig2 pqSig1 sig,
        Via rule f.output wit f.hybrid [pqSig2, pqSig1, sig] ∧
        Signed (Output.leafEnv rule ctx f.hybrid) sig f.pAgg.1 ∧
        Signed (Output.leafEnv rule ctx f.hybrid) pqSig1 f.pq1.1 ∧
        Signed (Output.leafEnv rule ctx f.hybrid) pqSig2 f.pq2.1 := by
  rw [LeanScript.Examples.funding_spend_iff rule hbind hact.cltv hact.csv hact.shrincsSize ctx
    wit]
  simp only [hdis, Bool.true_eq_false, false_and, false_or, Via, Signed]
  constructor
  · rintro ⟨proof, s0, s1, s2, hmem, rfl, n0, k0, n1, k1, n2, k2⟩
    exact ⟨s2, s1, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, ⟨n1, k1⟩, n2, k2⟩
  · rintro ⟨s2, s1, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, ⟨n1, k1⟩, n2, k2⟩
    exact ⟨proof, s0, s1, s2, hmem, rfl, n0, k0, n1, k1, n2, k2⟩

end FundingKeys

namespace CommitKeys

variable (k : CommitKeys) (hash : Digest) (expiry : LockTime)

/-! ## `to_local` and the second-level output -/

/-- The `to_local` output (CT6): btclean's `ToLocal.output` over these
keys. Its spend theorem is `LeanScript.Examples.ToLocal.spend_iff`. -/
abbrev toLocalOutput : Output := k.toLocal.output

/-- The output of an HTLC-timeout, HTLC-success, PTLC-timeout or
PTLC-success transaction (HT5, PT11): the four leaves and the shape of
`to_local`. -/
abbrev secondLevel : Output := k.toLocalOutput

/-- The four `to_local` leaves each have a 65-byte proof. -/
theorem toLocalOutput_proofs (rule : Rule) :
    (k.toLocalOutput.proofs rule).map (fun p => (p.1, p.2.length)) =
      [(k.toLocal.delayEcc, 65), (k.toLocal.revokeEcc, 65), (k.toLocal.delayHybrid, 65),
        (k.toLocal.revokeHybrid, 65)] :=
  quad_proofs _ _ _ _ rule

/-- **`to_local` and the second-level output with ECC leaves disabled.**
The rule accepts exactly two spends, each the items below, in witness order,
followed by that leaf's script and proof:

1. `to_local_delay_hybrid`: `<local_pq_delayed_sig> <local_delayedsig>`; the
   delay is not zero and the input's sequence satisfies it.
2. `to_local_revoke_hybrid`: `<remote_pq_revocation_sig>
   <per_commitment_secret> <revocation_sig>`. -/
theorem toLocal_disabled_spend_iff (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : k.toLocalOutput.Binding rule) {flags : Flags} (hact : Active rule flags)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (k.toLocalOutput.root rule) = .ok () ↔
      (∃ pqSig sig,
        Via rule k.toLocalOutput wit k.toLocal.delayHybrid [pqSig, sig] ∧
        Signed (Output.leafEnv rule ctx k.toLocal.delayHybrid) sig k.localDelayed.1 ∧
        Signed (Output.leafEnv rule ctx k.toLocal.delayHybrid) pqSig k.localPqDelayed.1 ∧
        k.toSelfDelay.1 ≠ 0 ∧
        (Output.leafEnv rule ctx k.toLocal.delayHybrid).sequenceOk k.toSelfDelay.1 = true) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule k.toLocalOutput wit k.toLocal.revokeHybrid
          [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.toLocal.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.toLocal.revokeHybrid) remotePqSig
          k.remotePqRevocation.1) := by
  rw [LeanScript.Examples.ToLocal.spend_iff k.toLocal rule hbind hact.cltv hact.csv
    hact.shrincsSize ctx wit]
  simp only [hdis, Bool.true_eq_false, false_and, false_or, Via, Signed]
  constructor
  · rintro (⟨proof, s0, s1, hmem, rfl, n0, k0, n1, k1, hd, hok⟩ |
      ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩)
    · exact .inl ⟨s1, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, ⟨n1, k1⟩, hd, hok⟩
    · exact .inr ⟨s1, x, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, hx, n1, k1⟩
  · rintro (⟨s1, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, ⟨n1, k1⟩, hd, hok⟩ |
      ⟨s1, x, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, hx, n1, k1⟩)
    · exact .inl ⟨proof, s0, s1, hmem, rfl, n0, k0, n1, k1, hd, hok⟩
    · exact .inr ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩

/-! ## The HTLC and PTLC outputs -/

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

variable {k hash expiry}

/-- **Who can spend the offered HTLC output** (document 3, section 4.4, rule HT1). Under the output's
binding hypothesis the base-layer rule accepts a witness for the root exactly
in six cases, each the items below, in witness order, followed by that leaf's
script and proof:

1. ECC leaves enabled, `offered_timeout_ecc`: `<remote_htlcsig> <local_htlcsig>`.
2. ECC leaves enabled, `offered_success_ecc`: `<payment_preimage> <remote_htlcsig>`, the preimage 32 bytes.
3. ECC leaves enabled, `htlc_revoke_ecc`: `<revocation_sig>`.
4. `offered_timeout_hybrid`: `<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig>
   <local_htlcsig>`.
5. `offered_success_hybrid`: `<payment_preimage> <remote_pq_payment_sig>
   <remote_htlcsig>`, the preimage 32 bytes.
6. `htlc_revoke_hybrid`: `<remote_pq_revocation_sig> <per_commitment_secret>
   <revocation_sig>`. -/
theorem offeredHtlc_spend_iff (rule : Rule) (hbind : (k.offeredHtlc hash).Binding rule) {flags : Flags}
    (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit ((k.offeredHtlc hash).root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ ∃ remoteSig localSig,
        Via rule (k.offeredHtlc hash) wit k.timeoutEcc [remoteSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutEcc) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutEcc) remoteSig k.remoteHtlc.1) ∨
      (rule.eccDisabled = false ∧ ∃ preimage remoteSig,
        Via rule (k.offeredHtlc hash) wit (k.offeredSuccessEcc hash) [preimage, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.offeredSuccessEcc hash)) remoteSig k.remoteHtlc.1 ∧
        preimage.length = 32 ∧
        Sha256.sha256 preimage = hash.1) ∨
      (rule.eccDisabled = false ∧ ∃ revocationSig,
        Via rule (k.offeredHtlc hash) wit k.revokeEcc [revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeEcc) revocationSig k.revocation.1) ∨
      (∃ remotePqSig remoteSig localPqSig localSig,
        Via rule (k.offeredHtlc hash) wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remotePqSig k.remotePqHtlc.1) ∨
      (∃ preimage remotePqSig remoteSig,
        Via rule (k.offeredHtlc hash) wit (k.offeredSuccessHybrid hash) [preimage, remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.offeredSuccessHybrid hash)) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.offeredSuccessHybrid hash)) remotePqSig k.remotePqPayment.1 ∧
        preimage.length = 32 ∧
        Sha256.sha256 preimage = hash.1) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule (k.offeredHtlc hash) wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1) := by
  refine (htlcTree_spend_iff rfl rfl rfl rfl rfl rfl timeoutEcc_fits offeredSuccessEcc_fits revokeEcc_fits timeoutHybrid_fits offeredSuccessHybrid_fits revokeHybrid_fits rule hbind hact ctx wit).trans ?_
  simp only [offeredHtlc, timeoutEcc_spends, offeredSuccessEcc_spends, revokeEcc_spends, timeoutHybrid_spends, offeredSuccessHybrid_spends, revokeHybrid_spends]

/-- **The offered HTLC output with ECC leaves disabled.** Only the three hybrid
spends remain. -/
theorem offeredHtlc_disabled_spend_iff (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : (k.offeredHtlc hash).Binding rule) {flags : Flags} (hact : Active rule flags)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit ((k.offeredHtlc hash).root rule) = .ok () ↔
      (∃ remotePqSig remoteSig localPqSig localSig,
        Via rule (k.offeredHtlc hash) wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remotePqSig k.remotePqHtlc.1) ∨
      (∃ preimage remotePqSig remoteSig,
        Via rule (k.offeredHtlc hash) wit (k.offeredSuccessHybrid hash) [preimage, remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.offeredSuccessHybrid hash)) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.offeredSuccessHybrid hash)) remotePqSig k.remotePqPayment.1 ∧
        preimage.length = 32 ∧
        Sha256.sha256 preimage = hash.1) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule (k.offeredHtlc hash) wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1) := by
  rw [offeredHtlc_spend_iff rule hbind hact ctx wit]
  simp [hdis]

/-- **Who can spend the received HTLC output** (document 3, section 4.5, rule HT2). Under the output's
binding hypothesis the base-layer rule accepts a witness for the root exactly
in six cases, each the items below, in witness order, followed by that leaf's
script and proof:

1. ECC leaves enabled, `received_timeout_ecc`: `<remote_htlcsig>`; the expiry is not zero and the spend's
   lock time has reached it.
2. ECC leaves enabled, `received_success_ecc`: `<remote_htlcsig> <local_htlcsig> <payment_preimage>`, the
   preimage 32 bytes.
3. ECC leaves enabled, `htlc_revoke_ecc`: `<revocation_sig>`.
4. `received_timeout_hybrid`: `<remote_pq_payment_sig> <remote_htlcsig>`; the expiry is
   not zero and the spend's lock time has reached it.
5. `received_success_hybrid`: `<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig>
   <local_htlcsig> <payment_preimage>`, the preimage 32 bytes.
6. `htlc_revoke_hybrid`: `<remote_pq_revocation_sig> <per_commitment_secret>
   <revocation_sig>`. -/
theorem receivedHtlc_spend_iff (rule : Rule) (hbind : (k.receivedHtlc hash expiry).Binding rule) {flags : Flags}
    (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit ((k.receivedHtlc hash expiry).root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ ∃ remoteSig,
        Via rule (k.receivedHtlc hash expiry) wit (k.receivedTimeoutEcc expiry) [remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutEcc expiry)) remoteSig k.remoteHtlc.1 ∧
        expiry.1 ≠ 0 ∧
        (Output.leafEnv rule ctx (k.receivedTimeoutEcc expiry)).lockTimeOk expiry.1 = true) ∨
      (rule.eccDisabled = false ∧ ∃ remoteSig localSig preimage,
        Via rule (k.receivedHtlc hash expiry) wit (k.receivedSuccessEcc hash) [remoteSig, localSig, preimage] ∧
        preimage.length = 32 ∧
        Sha256.sha256 preimage = hash.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessEcc hash)) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessEcc hash)) remoteSig k.remoteHtlc.1) ∨
      (rule.eccDisabled = false ∧ ∃ revocationSig,
        Via rule (k.receivedHtlc hash expiry) wit k.revokeEcc [revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeEcc) revocationSig k.revocation.1) ∨
      (∃ remotePqSig remoteSig,
        Via rule (k.receivedHtlc hash expiry) wit (k.receivedTimeoutHybrid expiry) [remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remotePqSig k.remotePqPayment.1 ∧
        expiry.1 ≠ 0 ∧
        (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)).lockTimeOk expiry.1 = true) ∨
      (∃ remotePqSig remoteSig localPqSig localSig preimage,
        Via rule (k.receivedHtlc hash expiry) wit (k.receivedSuccessHybrid hash) [remotePqSig, remoteSig, localPqSig, localSig, preimage] ∧
        preimage.length = 32 ∧
        Sha256.sha256 preimage = hash.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) remotePqSig k.remotePqHtlc.1) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule (k.receivedHtlc hash expiry) wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1) := by
  refine (htlcTree_spend_iff rfl rfl rfl rfl rfl rfl receivedTimeoutEcc_fits receivedSuccessEcc_fits revokeEcc_fits receivedTimeoutHybrid_fits receivedSuccessHybrid_fits revokeHybrid_fits rule hbind hact ctx wit).trans ?_
  simp only [receivedHtlc, receivedTimeoutEcc_spends, receivedSuccessEcc_spends, revokeEcc_spends, receivedTimeoutHybrid_spends, receivedSuccessHybrid_spends, revokeHybrid_spends]

/-- **The received HTLC output with ECC leaves disabled.** Only the three hybrid
spends remain. -/
theorem receivedHtlc_disabled_spend_iff (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : (k.receivedHtlc hash expiry).Binding rule) {flags : Flags} (hact : Active rule flags)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit ((k.receivedHtlc hash expiry).root rule) = .ok () ↔
      (∃ remotePqSig remoteSig,
        Via rule (k.receivedHtlc hash expiry) wit (k.receivedTimeoutHybrid expiry) [remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remotePqSig k.remotePqPayment.1 ∧
        expiry.1 ≠ 0 ∧
        (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)).lockTimeOk expiry.1 = true) ∨
      (∃ remotePqSig remoteSig localPqSig localSig preimage,
        Via rule (k.receivedHtlc hash expiry) wit (k.receivedSuccessHybrid hash) [remotePqSig, remoteSig, localPqSig, localSig, preimage] ∧
        preimage.length = 32 ∧
        Sha256.sha256 preimage = hash.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) remotePqSig k.remotePqHtlc.1) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule (k.receivedHtlc hash expiry) wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1) := by
  rw [receivedHtlc_spend_iff rule hbind hact ctx wit]
  simp [hdis]

/-- **Who can spend the offered PTLC output** (document 4, section 5.1, rule PT7). Under the output's
binding hypothesis the base-layer rule accepts a witness for the root exactly
in six cases, each the items below, in witness order, followed by that leaf's
script and proof:

1. ECC leaves enabled, `offered_ptlc_timeout_ecc`: `<remote_htlcsig> <local_htlcsig>`.
2. ECC leaves enabled, `offered_ptlc_claim_ecc`: `<local_htlcsig> <remote_htlcsig>`.
3. ECC leaves enabled, `htlc_revoke_ecc`: `<revocation_sig>`.
4. `offered_ptlc_timeout_hybrid`: `<remote_pq_htlcsig> <remote_htlcsig>
   <local_pq_htlcsig> <local_htlcsig>`.
5. `offered_ptlc_claim_hybrid`: `<local_htlcsig> <remote_pq_payment_sig>
   <remote_htlcsig>`.
6. `htlc_revoke_hybrid`: `<remote_pq_revocation_sig> <per_commitment_secret>
   <revocation_sig>`. -/
theorem offeredPtlc_spend_iff (rule : Rule) (hbind : k.offeredPtlc.Binding rule) {flags : Flags}
    (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (k.offeredPtlc.root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ ∃ remoteSig localSig,
        Via rule k.offeredPtlc wit k.timeoutEcc [remoteSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutEcc) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutEcc) remoteSig k.remoteHtlc.1) ∨
      (rule.eccDisabled = false ∧ ∃ localSig remoteSig,
        Via rule k.offeredPtlc wit k.claimEcc [localSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx k.claimEcc) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.claimEcc) localSig k.localHtlc.1) ∨
      (rule.eccDisabled = false ∧ ∃ revocationSig,
        Via rule k.offeredPtlc wit k.revokeEcc [revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeEcc) revocationSig k.revocation.1) ∨
      (∃ remotePqSig remoteSig localPqSig localSig,
        Via rule k.offeredPtlc wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remotePqSig k.remotePqHtlc.1) ∨
      (∃ localSig remotePqSig remoteSig,
        Via rule k.offeredPtlc wit k.claimHybrid [localSig, remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) remotePqSig k.remotePqPayment.1 ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) localSig k.localHtlc.1) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule k.offeredPtlc wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1) := by
  refine (htlcTree_spend_iff rfl rfl rfl rfl rfl rfl timeoutEcc_fits claimEcc_fits revokeEcc_fits timeoutHybrid_fits claimHybrid_fits revokeHybrid_fits rule hbind hact ctx wit).trans ?_
  simp only [offeredPtlc, timeoutEcc_spends, claimEcc_spends, revokeEcc_spends, timeoutHybrid_spends, claimHybrid_spends, revokeHybrid_spends]

/-- **The offered PTLC output with ECC leaves disabled.** Only the three hybrid
spends remain. -/
theorem offeredPtlc_disabled_spend_iff (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : k.offeredPtlc.Binding rule) {flags : Flags} (hact : Active rule flags)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (k.offeredPtlc.root rule) = .ok () ↔
      (∃ remotePqSig remoteSig localPqSig localSig,
        Via rule k.offeredPtlc wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remotePqSig k.remotePqHtlc.1) ∨
      (∃ localSig remotePqSig remoteSig,
        Via rule k.offeredPtlc wit k.claimHybrid [localSig, remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) remotePqSig k.remotePqPayment.1 ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) localSig k.localHtlc.1) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule k.offeredPtlc wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1) := by
  rw [offeredPtlc_spend_iff rule hbind hact ctx wit]
  simp [hdis]

/-- **Who can spend the received PTLC output** (document 4, section 5.2, rule PT10). Under the output's
binding hypothesis the base-layer rule accepts a witness for the root exactly
in six cases, each the items below, in witness order, followed by that leaf's
script and proof:

1. ECC leaves enabled, `received_ptlc_timeout_ecc`: `<remote_htlcsig>`; the expiry is not zero and the
   spend's lock time has reached it.
2. ECC leaves enabled, `received_ptlc_success_ecc`: `<remote_htlcsig> <local_htlcsig>`.
3. ECC leaves enabled, `htlc_revoke_ecc`: `<revocation_sig>`.
4. `received_ptlc_timeout_hybrid`: `<remote_pq_payment_sig> <remote_htlcsig>`; the
   expiry is not zero and the spend's lock time has reached it.
5. `received_ptlc_success_hybrid`: `<remote_pq_htlcsig> <remote_htlcsig>
   <local_pq_htlcsig> <local_htlcsig>`.
6. `htlc_revoke_hybrid`: `<remote_pq_revocation_sig> <per_commitment_secret>
   <revocation_sig>`. -/
theorem receivedPtlc_spend_iff (rule : Rule) (hbind : (k.receivedPtlc expiry).Binding rule) {flags : Flags}
    (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit ((k.receivedPtlc expiry).root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ ∃ remoteSig,
        Via rule (k.receivedPtlc expiry) wit (k.receivedTimeoutEcc expiry) [remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutEcc expiry)) remoteSig k.remoteHtlc.1 ∧
        expiry.1 ≠ 0 ∧
        (Output.leafEnv rule ctx (k.receivedTimeoutEcc expiry)).lockTimeOk expiry.1 = true) ∨
      (rule.eccDisabled = false ∧ ∃ remoteSig localSig,
        Via rule (k.receivedPtlc expiry) wit k.timeoutEcc [remoteSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutEcc) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutEcc) remoteSig k.remoteHtlc.1) ∨
      (rule.eccDisabled = false ∧ ∃ revocationSig,
        Via rule (k.receivedPtlc expiry) wit k.revokeEcc [revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeEcc) revocationSig k.revocation.1) ∨
      (∃ remotePqSig remoteSig,
        Via rule (k.receivedPtlc expiry) wit (k.receivedTimeoutHybrid expiry) [remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remotePqSig k.remotePqPayment.1 ∧
        expiry.1 ≠ 0 ∧
        (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)).lockTimeOk expiry.1 = true) ∨
      (∃ remotePqSig remoteSig localPqSig localSig,
        Via rule (k.receivedPtlc expiry) wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remotePqSig k.remotePqHtlc.1) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule (k.receivedPtlc expiry) wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1) := by
  refine (htlcTree_spend_iff rfl rfl rfl rfl rfl rfl receivedTimeoutEcc_fits timeoutEcc_fits revokeEcc_fits receivedTimeoutHybrid_fits timeoutHybrid_fits revokeHybrid_fits rule hbind hact ctx wit).trans ?_
  simp only [receivedPtlc, receivedTimeoutEcc_spends, timeoutEcc_spends, revokeEcc_spends, receivedTimeoutHybrid_spends, timeoutHybrid_spends, revokeHybrid_spends]

/-- **The received PTLC output with ECC leaves disabled.** Only the three hybrid
spends remain. -/
theorem receivedPtlc_disabled_spend_iff (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : (k.receivedPtlc expiry).Binding rule) {flags : Flags} (hact : Active rule flags)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit ((k.receivedPtlc expiry).root rule) = .ok () ↔
      (∃ remotePqSig remoteSig,
        Via rule (k.receivedPtlc expiry) wit (k.receivedTimeoutHybrid expiry) [remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remotePqSig k.remotePqPayment.1 ∧
        expiry.1 ≠ 0 ∧
        (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)).lockTimeOk expiry.1 = true) ∨
      (∃ remotePqSig remoteSig localPqSig localSig,
        Via rule (k.receivedPtlc expiry) wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remotePqSig k.remotePqHtlc.1) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule (k.receivedPtlc expiry) wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1) := by
  rw [receivedPtlc_spend_iff rule hbind hact ctx wit]
  simp [hdis]

end CommitKeys

end PqChain.Script
