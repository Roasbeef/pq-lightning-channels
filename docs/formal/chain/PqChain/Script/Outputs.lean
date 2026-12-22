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
  | Funding | document 3, section 3, FO3 to FO6 | `FundingKeys.output` | 2 |
  | `to_local` | section 4.1, CT6 | `CommitKeys.toLocalOutput`, btclean's `ToLocal.output` | 4 |
  | `to_remote` | section 4.2, CT7 | `PaymentKeys.output` | 2 |
  | Anchor | section 4.3, CT9 | not a base-layer output, see `PqChain.Tx` | none |
  | Offered HTLC | section 4.4, HT1 | `CommitKeys.offeredHtlc` | 6 |
  | Received HTLC | section 4.5, HT2 | `CommitKeys.receivedHtlc` | 6 |
  | Second level | section 5, HT5 | `CommitKeys.secondLevel`, the `to_local` tree | 4 |
  | Offered PTLC | document 4, section 5.1, PT7 | `CommitKeys.offeredPtlc` | 6 |
  | Received PTLC | document 4, section 5.2, PT10 | `CommitKeys.receivedPtlc` | 6 |
  | PTLC-claim output | document 4, PT12 | `PaymentKeys.output` of the remote node | 2 |

  The `to_local` tree is btclean's worked example, imported and not
  restated. Its spend theorem is `LeanScript.Examples.ToLocal.spend_iff`;
  this module adds the statement for the rule with ECC leaves disabled.

  `funding_hybrid` holds the SHA-256 of `P_agg`, and the witness supplies the
  key. `FundingKeys.spend_iff` therefore gives a key with that SHA-256 and a
  signature under it. `FundingKeys.disabled_spend_agg` concludes that the key
  is `P_agg` under `KeyHashBinding`, the hypothesis that SHA-256 has no
  second preimage at `P_agg`. `FundingKeys.root_of_hash` says the hybrid leaf
  depends on `P_agg` through its SHA-256 alone, so a reader who holds that
  hash, both SHRINCS keys and the hash of `funding_ecc` can compute the root.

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

/-- The leaves of a tree of the HT1 shape and the lengths of their proofs,
in the order of the tree: the revocation leaf of each half first. -/
theorem htlcTree_proofs (a b c d e f : Leaf) (rule : Rule) :
    ((htlcTree a b c d e f).proofs rule).map (fun p => (p.1, p.2.length)) =
      [(c, 65), (a, 97), (b, 97), (f, 65), (d, 97), (e, 97)] := by
  simp [htlcTree, Output.proofs, TapTree.paths, MerkleProof.encode, TapTree.root_length]

/-! ## The funding output -/

namespace FundingKeys

variable (f : FundingKeys)

/-- `funding_ecc` in core constructors. -/
theorem ecc_eq_core : f.ecc = ⟨.ecc, [], f.pAgg.check⟩ := rfl

/-- `funding_hybrid` in core constructors. -/
theorem hybrid_eq_core :
    f.hybrid = ⟨.pqc, [f.pAgg.verifyByHash, f.pq1.verify], f.pq2.check⟩ := rfl

/-- `funding_ecc` is 68 bytes and `funding_hybrid` is 137. -/
theorem script_lengths : f.ecc.script.length = 68 ∧ f.hybrid.script.length = 137 := by
  constructor
  · simp [ecc_eq_core, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.p521, Tail.sig,
      encodeTokens_length, pushToken, sigToken, f.pAgg.2]
  · simp [hybrid_eq_core, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.shrincs, Tail.sig,
      Frag.sigByHash, sigByHashTokens, Frag.shrincs, Frag.sigVerify, encodeTokens_length,
      pushToken, opToken, sigToken, Sha256.sha256_length, f.pq1.2, f.pq2.2]

/-- Both funding leaves have a 33-byte proof. -/
theorem output_proofs (rule : Rule) :
    (f.output.proofs rule).map (fun p => (p.1, p.2.length)) = [(f.ecc, 33), (f.hybrid, 33)] :=
  pair_proofs _ _ rule

/-- `funding_ecc` accepts exactly one item signed for `P_agg`. -/
theorem ecc_eval {env : Env} {w : List (List UInt8)} :
    f.ecc.Eval env w ↔ ∃ sig, w = [sig] ∧ Signed env sig f.pAgg.1 :=
  Leaf.eval_signed_nil

/-- `funding_hybrid` accepts exactly four items, from the top: a non-empty
key with the SHA-256 of `P_agg`, an item signed for that key, and one signed
for each of `pq_funding_1` and `pq_funding_2`. -/
theorem hybrid_eval {env : Env} {w : List (List UInt8)} :
    f.hybrid.Eval env w ↔
      ∃ key s0 s1 s2, w = [key, s0, s1, s2] ∧ key ≠ [] ∧
        Sha256.sha256 key = Sha256.sha256 f.pAgg.1 ∧ Signed env s0 key ∧
        Signed env s1 f.pq1.1 ∧ Signed env s2 f.pq2.1 := by
  constructor
  · intro h
    obtain ⟨key, s0, wr, rfl, hne, hd, h0, h⟩ := Leaf.eval_sigByHash_cons.mp h
    obtain ⟨s1, wr, rfl, h1, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨s2, rfl, h2⟩ := Leaf.eval_signed_nil.mp h
    exact ⟨key, s0, s1, s2, rfl, hne, hd, h0, h1, h2⟩
  · rintro ⟨key, s0, s1, s2, rfl, hne, hd, h0, h1, h2⟩
    exact Leaf.eval_sigByHash_cons.mpr ⟨key, s0, _, rfl, hne, hd, h0,
      Leaf.eval_signed_cons.mpr ⟨s1, _, rfl, h1, Leaf.eval_signed_nil.mpr ⟨s2, rfl, h2⟩⟩⟩

/-- The tree is within the proof depth of the base layer. -/
theorem output_depth : f.output.tree.depth ≤ 128 := by
  simp [output_eq_core, TapTree.depth]

/-- **Who can spend the funding output.** Under the output's binding
hypothesis the base-layer rule accepts a witness for the root exactly in two
cases, each the items below followed by that leaf's script and proof:

1. ECC leaves enabled, `funding_ecc`: `<musig2_sig>`, signed for `P_agg`.
2. `funding_hybrid`: `<pq_sig_2> <pq_sig_1> <musig2_hybrid_sig> <key>`,
   where the key is not empty and has the SHA-256 of `P_agg`, the P-521 item
   is signed for that key, and the two SHRINCS items for `pq_funding_1` and
   `pq_funding_2`. -/
theorem spend_iff (rule : Rule) (hbind : f.output.Binding rule) {flags : Flags}
    (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (f.output.root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ ∃ sig,
        Via rule f.output wit f.ecc [sig] ∧
        Signed (Output.leafEnv rule ctx f.ecc) sig f.pAgg.1) ∨
      ∃ pqSig2 pqSig1 sig key,
        Via rule f.output wit f.hybrid [pqSig2, pqSig1, sig, key] ∧ key ≠ [] ∧
        Sha256.sha256 key = Sha256.sha256 f.pAgg.1 ∧
        Signed (Output.leafEnv rule ctx f.hybrid) sig key ∧
        Signed (Output.leafEnv rule ctx f.hybrid) pqSig1 f.pq1.1 ∧
        Signed (Output.leafEnv rule ctx f.hybrid) pqSig2 f.pq2.1 := by
  constructor
  · intro h
    obtain ⟨l, hl, hen, stack, hev, hvia⟩ :=
      via_of_verifyOutput _ f.output_depth hbind hact ctx h
    simp only [Output.leaves, output_eq_core, TapTree.leaves, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · obtain ⟨sig, rfl, h0⟩ := f.ecc_eval.mp hev
      exact .inl ⟨by simpa using hen, sig, hvia, h0⟩
    · obtain ⟨key, s0, s1, s2, rfl, hne, hd, h0, h1, h2⟩ := f.hybrid_eval.mp hev
      exact .inr ⟨s2, s1, s0, key, hvia, hne, hd, h0, h1, h2⟩
  · rintro (⟨hen, sig, hvia, h0⟩ | ⟨s2, s1, s0, key, hvia, hne, hd, h0, h1, h2⟩)
    · exact verifyOutput_of_via _ f.output_depth hact ctx hvia (by simp [hen])
        (by simp [Pq.Leaf.peak, bodyPeak, ecc_eq_core, Tail.p521, Tail.sig])
        (f.ecc_eval.mpr ⟨sig, rfl, h0⟩)
    · exact verifyOutput_of_via _ f.output_depth hact ctx hvia (by simp [hybrid_eq_core])
        (by simp [Pq.Leaf.peak, bodyPeak, hybrid_eq_core, Tail.shrincs, Tail.sig, Frag.shrincs,
          Frag.sigByHash, Frag.sigVerify])
        (f.hybrid_eval.mpr ⟨key, s0, s1, s2, rfl, hne, hd, h0, h1, h2⟩)

/-- **The funding output with ECC leaves disabled.** The rule accepts
exactly `<pq_sig_2> <pq_sig_1> <musig2_hybrid_sig> <key>` with
`funding_hybrid`'s script and proof: a non-empty key with the SHA-256 of
`P_agg`, the P-521 item accepted under that key, and the two SHRINCS items
accepted under `pq_funding_2` and `pq_funding_1`. -/
theorem disabled_spend_iff (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : f.output.Binding rule) {flags : Flags} (hact : Active rule flags)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (f.output.root rule) = .ok () ↔
      ∃ pqSig2 pqSig1 sig key,
        Via rule f.output wit f.hybrid [pqSig2, pqSig1, sig, key] ∧ key ≠ [] ∧
        Sha256.sha256 key = Sha256.sha256 f.pAgg.1 ∧
        Signed (Output.leafEnv rule ctx f.hybrid) sig key ∧
        Signed (Output.leafEnv rule ctx f.hybrid) pqSig1 f.pq1.1 ∧
        Signed (Output.leafEnv rule ctx f.hybrid) pqSig2 f.pq2.1 := by
  rw [f.spend_iff rule hbind hact ctx wit]
  simp [hdis]

/-- **The same with the key named.** When SHA-256 has no second preimage at
`P_agg`, the key in the witness is `P_agg` itself: the rule accepts exactly
`<pq_sig_2> <pq_sig_1> <musig2_hybrid_sig> <P_agg>` with `funding_hybrid`'s
script and proof, the three signature items accepted under `pq_funding_2`,
`pq_funding_1` and `P_agg`. -/
theorem disabled_spend_agg (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : f.output.Binding rule) (hkey : KeyHashBinding f.pAgg.1) {flags : Flags}
    (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (f.output.root rule) = .ok () ↔
      ∃ pqSig2 pqSig1 sig,
        Via rule f.output wit f.hybrid [pqSig2, pqSig1, sig, f.pAgg.1] ∧
        Signed (Output.leafEnv rule ctx f.hybrid) sig f.pAgg.1 ∧
        Signed (Output.leafEnv rule ctx f.hybrid) pqSig1 f.pq1.1 ∧
        Signed (Output.leafEnv rule ctx f.hybrid) pqSig2 f.pq2.1 := by
  rw [f.disabled_spend_iff rule hdis hbind hact ctx wit]
  constructor
  · rintro ⟨s2, s1, s0, key, hvia, -, hd, h0, h1, h2⟩
    obtain rfl := hkey key hd
    exact ⟨s2, s1, s0, hvia, h0, h1, h2⟩
  · rintro ⟨s2, s1, s0, hvia, h0, h1, h2⟩
    exact ⟨s2, s1, s0, _, hvia, P521Key.ne_nil f.pAgg, rfl, h0, h1, h2⟩

/-- **What a gossip verifier needs.** Two funding outputs whose `P_agg`s have
one SHA-256 and whose SHRINCS keys agree have the same `funding_hybrid`
script. With the same `TapLeaf` hash of `funding_ecc` they have the same
root. So the root can be computed from `SHA256(P_agg)`, both
`pq_funding_key`s and `funding_ecc`'s leaf hash, without `P_agg`. -/
theorem root_of_hash (g : FundingKeys) (rule : Rule)
    (hd : Sha256.sha256 f.pAgg.1 = Sha256.sha256 g.pAgg.1) (h1 : f.pq1 = g.pq1)
    (h2 : f.pq2 = g.pq2)
    (hecc : tapleafHash (rule.leafVersion .ecc) f.ecc.script =
      tapleafHash (rule.leafVersion .ecc) g.ecc.script) :
    f.hybrid.script = g.hybrid.script ∧ f.output.root rule = g.output.root rule := by
  have hs : f.hybrid.script = g.hybrid.script := by
    simp only [hybrid_eq_core, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, List.flatMap_cons,
      List.flatMap_nil, Frag.sigByHash, hd, h1, h2]
  refine ⟨hs, ?_⟩
  have he := congrArg Subtype.val hecc
  show Taproot.tapBranchHash _ _ = Taproot.tapBranchHash _ _
  exact congrArg₂ _ he (congrArg (Taproot.tapLeafHash (rule.leafVersion .pqc)) hs)

end FundingKeys

namespace CommitKeys

variable (k : CommitKeys) (hash : Hash256) (expiry : LockValue)

/-! ## `to_local` and the second-level output -/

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
  simp only [offeredHtlc_eq_htlcTree, timeoutEcc_spends, offeredSuccessEcc_spends, revokeEcc_spends, timeoutHybrid_spends, offeredSuccessHybrid_spends, revokeHybrid_spends]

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
  simp only [receivedHtlc_eq_htlcTree, receivedTimeoutEcc_spends, receivedSuccessEcc_spends, revokeEcc_spends, receivedTimeoutHybrid_spends, receivedSuccessHybrid_spends, revokeHybrid_spends]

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
  simp only [offeredPtlc_eq_htlcTree, timeoutEcc_spends, claimEcc_spends, revokeEcc_spends, timeoutHybrid_spends, claimHybrid_spends, revokeHybrid_spends]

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
  simp only [receivedPtlc_eq_htlcTree, receivedTimeoutEcc_spends, timeoutEcc_spends, revokeEcc_spends, receivedTimeoutHybrid_spends, timeoutHybrid_spends, revokeHybrid_spends]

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
