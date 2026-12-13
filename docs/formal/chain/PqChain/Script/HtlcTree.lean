import PqChain.Script.HtlcLeaves

/-!
  # The tree shape of an HTLC or PTLC output, and its spend theorem

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  Rule HT1 gives every HTLC and PTLC output the same tree: three ECC leaves
  in one half and three PQC leaves in the other, and in each half the
  timeout and success (or claim) leaves under one branch beside the
  revocation leaf.

  ```text
  root = branch(branch(branch(ecc a, ecc b), ecc c),
                branch(branch(pqc d, pqc e), pqc f))
  ```

  A branch sorts its two children, so which of two siblings is written
  first does not change the root. `htlcTree a b c d e f` is the term a
  `merkleroot` block builds, with the revocation leaf first in each half,

  ```text
  branch(branch(ecc c, branch(ecc a, ecc b)),
         branch(pqc f, branch(pqc d, pqc e)))
  ```

  and `htlcTree_root_eq_spec` and `htlcTree_mem_proofs_iff_spec`
  (`PqChain/Script/Core.lean`) say it has the root and the proofs of the
  tree above.

  `htlcTree_spend_iff` is the spend theorem for that shape, for any six
  leaves: the rule accepts a witness exactly when it is a spend through one
  of the six, the leaf's meaning holds on the items, and for the three ECC
  leaves ECC leaves are enabled. The theorems for the four outputs are this
  one with each leaf's meaning written out.

  `SpendsLeaf` is "the witness is a spend through this leaf whose meaning
  holds", and each `_spends` lemma writes it out for one leaf with the items
  in witness order, as section 6.3 of document 3 and section 5.4 of document
  4 list them. `Fits` says a leaf's accepted stacks leave room on the
  1,000-element stack, which the direction "the meaning holds, so the spend
  is accepted" needs.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq

/-- The witness is a spend of the output through the leaf, and the leaf's
meaning holds on its items under the spend. -/
def SpendsLeaf (rule : Rule) (ctx : SpendContext) (d : Output) (wit : List (List UInt8))
    (l : Leaf) : Prop :=
  ∃ stack, l.Eval (Output.leafEnv rule ctx l) stack ∧ Via rule d wit l stack.reverse

/-- Every stack the leaf accepts leaves room for the leaf to run. -/
def Fits (l : Leaf) : Prop := ∀ env stack, l.Eval env stack → stack.length + l.peak ≤ 1000

/-- The tree of rule HT1 is within the proof depth of the base layer. -/
theorem htlcTree_depth (a b c d e f : Leaf) : (htlcTree a b c d e f).tree.depth ≤ 128 := by
  simp [htlcTree, TapTree.depth]

/-- **The spend theorem of the HT1 shape.** For three ECC leaves `a`, `b`,
`c` and three PQC leaves `d`, `e`, `f`, under the tree's binding hypothesis,
the base-layer rule accepts a witness for the root exactly when it is a
spend through one of the six leaves whose meaning holds, where a spend
through `a`, `b` or `c` also needs ECC leaves to be enabled. -/
theorem htlcTree_spend_iff {a b c d e f : Leaf} (ha : a.kind = .ecc) (hb : b.kind = .ecc)
    (hc : c.kind = .ecc) (hd : d.kind = .pqc) (he : e.kind = .pqc) (hf : f.kind = .pqc)
    (fa : Fits a) (fb : Fits b) (fc : Fits c) (fd : Fits d) (fe : Fits e) (ff : Fits f)
    (rule : Rule) (hbind : (htlcTree a b c d e f).Binding rule) {flags : Flags}
    (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit ((htlcTree a b c d e f).root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ SpendsLeaf rule ctx (htlcTree a b c d e f) wit a) ∨
      (rule.eccDisabled = false ∧ SpendsLeaf rule ctx (htlcTree a b c d e f) wit b) ∨
      (rule.eccDisabled = false ∧ SpendsLeaf rule ctx (htlcTree a b c d e f) wit c) ∨
      SpendsLeaf rule ctx (htlcTree a b c d e f) wit d ∨
      SpendsLeaf rule ctx (htlcTree a b c d e f) wit e ∨
      SpendsLeaf rule ctx (htlcTree a b c d e f) wit f := by
  have hdepth := htlcTree_depth a b c d e f
  have accept : ∀ l, Fits l → ¬ (l.kind = .ecc ∧ rule.eccDisabled = true) →
      SpendsLeaf rule ctx (htlcTree a b c d e f) wit l →
      verifyOutput rule flags ctx wit ((htlcTree a b c d e f).root rule) = .ok () := by
    rintro l fl hen ⟨stack, hev, hvia⟩
    exact verifyOutput_of_via _ hdepth hact ctx hvia hen
      (by simpa using fl _ _ hev) (by simpa using hev)
  constructor
  · intro h
    obtain ⟨l, hl, hen, stack, hev, hvia⟩ := via_of_verifyOutput _ hdepth hbind hact ctx h
    simp only [Output.leaves, htlcTree, TapTree.leaves, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inl ⟨by simpa [hc] using hen, stack, hev, hvia⟩))
    · exact .inl ⟨by simpa [ha] using hen, stack, hev, hvia⟩
    · exact .inr (.inl ⟨by simpa [hb] using hen, stack, hev, hvia⟩)
    · exact .inr (.inr (.inr (.inr (.inr ⟨stack, hev, hvia⟩))))
    · exact .inr (.inr (.inr (.inl ⟨stack, hev, hvia⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨stack, hev, hvia⟩))))
  · rintro (⟨hen, h⟩ | ⟨hen, h⟩ | ⟨hen, h⟩ | h | h | h)
    · exact accept a fa (by simp [hen]) h
    · exact accept b fb (by simp [hen]) h
    · exact accept c fc (by simp [hen]) h
    · exact accept d fd (by simp [hd]) h
    · exact accept e fe (by simp [he]) h
    · exact accept f ff (by simp [hf]) h

namespace CommitKeys

variable {k : CommitKeys} {hash : Hash256} {expiry : LockValue} {rule : Rule} {ctx : SpendContext}
  {d : Output} {wit : List (List UInt8)}

/-! ## Room on the stack -/

/-- Unfolds a leaf's peak to a number. -/
local macro "leaf_peak" : tactic =>
  `(tactic| simp [Pq.Leaf.peak, bodyPeak, timeoutEcc_eq_core, timeoutHybrid_eq_core,
    offeredSuccessEcc_eq_core, offeredSuccessHybrid_eq_core, receivedTimeoutEcc_eq_core,
    receivedTimeoutHybrid_eq_core, receivedSuccessEcc_eq_core, receivedSuccessHybrid_eq_core,
    claimEcc_eq_core, claimHybrid_eq_core, LeanScript.Examples.toLocal.branch,
    LeanScript.Examples.ToLocal.revokeEcc,
    LeanScript.Examples.ToLocal.revokeHybrid, Tail.p521, Tail.shrincs, Tail.sig, Tail.lock,
    Tail.sizedHash, Tail.ofCond, Cond.peak, Prim.spec, Prim.peak, Frag.p521, Frag.shrincs,
    Frag.sigVerify, Frag.hashVerify, Frag.sizedHashVerify])

theorem timeoutEcc_fits : Fits k.timeoutEcc := by
  intro env stack h
  obtain ⟨sl, sr, rfl, -⟩ := timeoutEcc_eval.mp h
  leaf_peak

theorem timeoutHybrid_fits : Fits k.timeoutHybrid := by
  intro env stack h
  obtain ⟨sl, pl, sr, pr, rfl, -⟩ := timeoutHybrid_eval.mp h
  leaf_peak

theorem offeredSuccessEcc_fits : Fits (k.offeredSuccessEcc hash) := by
  intro env stack h
  obtain ⟨sr, x, rfl, -⟩ := offeredSuccessEcc_eval.mp h
  leaf_peak

theorem offeredSuccessHybrid_fits : Fits (k.offeredSuccessHybrid hash) := by
  intro env stack h
  obtain ⟨sr, pr, x, rfl, -⟩ := offeredSuccessHybrid_eval.mp h
  leaf_peak

theorem receivedTimeoutEcc_fits : Fits (k.receivedTimeoutEcc expiry) := by
  intro env stack h
  obtain ⟨sr, rfl, -⟩ := receivedTimeoutEcc_eval.mp h
  leaf_peak

theorem receivedTimeoutHybrid_fits : Fits (k.receivedTimeoutHybrid expiry) := by
  intro env stack h
  obtain ⟨sr, pr, rfl, -⟩ := receivedTimeoutHybrid_eval.mp h
  leaf_peak

theorem receivedSuccessEcc_fits : Fits (k.receivedSuccessEcc hash) := by
  intro env stack h
  obtain ⟨x, sl, sr, rfl, -⟩ := receivedSuccessEcc_eval.mp h
  leaf_peak

theorem receivedSuccessHybrid_fits : Fits (k.receivedSuccessHybrid hash) := by
  intro env stack h
  obtain ⟨x, sl, pl, sr, pr, rfl, -⟩ := receivedSuccessHybrid_eval.mp h
  leaf_peak

theorem claimEcc_fits : Fits k.claimEcc := by
  intro env stack h
  obtain ⟨sr, sl, rfl, -⟩ := claimEcc_eval.mp h
  leaf_peak

theorem claimHybrid_fits : Fits k.claimHybrid := by
  intro env stack h
  obtain ⟨sr, pr, sl, rfl, -⟩ := claimHybrid_eval.mp h
  leaf_peak

theorem revokeEcc_fits : Fits k.revokeEcc := by
  intro env stack h
  obtain ⟨sig, rfl, -⟩ := revokeEcc_eval.mp h
  leaf_peak

theorem revokeHybrid_fits : Fits k.revokeHybrid := by
  intro env stack h
  obtain ⟨sig, x, pq, rfl, -⟩ := revokeHybrid_eval.mp h
  leaf_peak

/-! ## Each leaf's spends, items in witness order -/

/-- A spend through the ECC two-key leaf is `<remote_htlcsig>
<local_htlcsig>`. -/
theorem timeoutEcc_spends :
    SpendsLeaf rule ctx d wit k.timeoutEcc ↔
      ∃ remoteSig localSig, Via rule d wit k.timeoutEcc [remoteSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutEcc) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutEcc) remoteSig k.remoteHtlc.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sl, sr, rfl, hl, hr⟩ := timeoutEcc_eval.mp h
    exact ⟨sr, sl, hv, hl, hr⟩
  · rintro ⟨sr, sl, hv, hl, hr⟩
    exact ⟨_, timeoutEcc_eval.mpr ⟨sl, sr, rfl, hl, hr⟩, hv⟩

/-- A spend through the hybrid two-key leaf is `<remote_pq_htlcsig>
<remote_htlcsig> <local_pq_htlcsig> <local_htlcsig>`. -/
theorem timeoutHybrid_spends :
    SpendsLeaf rule ctx d wit k.timeoutHybrid ↔
      ∃ remotePqSig remoteSig localPqSig localSig,
        Via rule d wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) localPqSig k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.timeoutHybrid) remotePqSig k.remotePqHtlc.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sl, pl, sr, pr, rfl, hl, hpl, hr, hpr⟩ := timeoutHybrid_eval.mp h
    exact ⟨pr, sr, pl, sl, hv, hl, hpl, hr, hpr⟩
  · rintro ⟨pr, sr, pl, sl, hv, hl, hpl, hr, hpr⟩
    exact ⟨_, timeoutHybrid_eval.mpr ⟨sl, pl, sr, pr, rfl, hl, hpl, hr, hpr⟩, hv⟩

/-- A spend through `offered_success_ecc` is `<payment_preimage>
<remote_htlcsig>`. -/
theorem offeredSuccessEcc_spends :
    SpendsLeaf rule ctx d wit (k.offeredSuccessEcc hash) ↔
      ∃ preimage remoteSig, Via rule d wit (k.offeredSuccessEcc hash) [preimage, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.offeredSuccessEcc hash)) remoteSig k.remoteHtlc.1 ∧
        preimage.length = 32 ∧ Sha256.sha256 preimage = hash.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sr, x, rfl, hr, hx, hd⟩ := offeredSuccessEcc_eval.mp h
    exact ⟨x, sr, hv, hr, hx, hd⟩
  · rintro ⟨x, sr, hv, hr, hx, hd⟩
    exact ⟨_, offeredSuccessEcc_eval.mpr ⟨sr, x, rfl, hr, hx, hd⟩, hv⟩

/-- A spend through `offered_success_hybrid` is `<payment_preimage>
<remote_pq_payment_sig> <remote_htlcsig>`. -/
theorem offeredSuccessHybrid_spends :
    SpendsLeaf rule ctx d wit (k.offeredSuccessHybrid hash) ↔
      ∃ preimage remotePqSig remoteSig,
        Via rule d wit (k.offeredSuccessHybrid hash) [preimage, remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.offeredSuccessHybrid hash)) remoteSig
          k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.offeredSuccessHybrid hash)) remotePqSig
          k.remotePqPayment.1 ∧
        preimage.length = 32 ∧ Sha256.sha256 preimage = hash.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sr, pr, x, rfl, hr, hpr, hx, hd⟩ := offeredSuccessHybrid_eval.mp h
    exact ⟨x, pr, sr, hv, hr, hpr, hx, hd⟩
  · rintro ⟨x, pr, sr, hv, hr, hpr, hx, hd⟩
    exact ⟨_, offeredSuccessHybrid_eval.mpr ⟨sr, pr, x, rfl, hr, hpr, hx, hd⟩, hv⟩

/-- A spend through `received_timeout_ecc` is `<remote_htlcsig>`, with the
expiry not zero and reached by the spend's lock time. -/
theorem receivedTimeoutEcc_spends :
    SpendsLeaf rule ctx d wit (k.receivedTimeoutEcc expiry) ↔
      ∃ remoteSig, Via rule d wit (k.receivedTimeoutEcc expiry) [remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutEcc expiry)) remoteSig
          k.remoteHtlc.1 ∧
        expiry.1 ≠ 0 ∧
        (Output.leafEnv rule ctx (k.receivedTimeoutEcc expiry)).lockTimeOk expiry.1 = true := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sr, rfl, hr, hd, hok⟩ := receivedTimeoutEcc_eval.mp h
    exact ⟨sr, hv, hr, hd, hok⟩
  · rintro ⟨sr, hv, hr, hd, hok⟩
    exact ⟨_, receivedTimeoutEcc_eval.mpr ⟨sr, rfl, hr, hd, hok⟩, hv⟩

/-- A spend through `received_timeout_hybrid` is `<remote_pq_payment_sig>
<remote_htlcsig>`, with the expiry not zero and reached by the spend's lock
time. -/
theorem receivedTimeoutHybrid_spends :
    SpendsLeaf rule ctx d wit (k.receivedTimeoutHybrid expiry) ↔
      ∃ remotePqSig remoteSig,
        Via rule d wit (k.receivedTimeoutHybrid expiry) [remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remoteSig
          k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)) remotePqSig
          k.remotePqPayment.1 ∧
        expiry.1 ≠ 0 ∧
        (Output.leafEnv rule ctx (k.receivedTimeoutHybrid expiry)).lockTimeOk expiry.1 =
          true := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sr, pr, rfl, hr, hpr, hd, hok⟩ := receivedTimeoutHybrid_eval.mp h
    exact ⟨pr, sr, hv, hr, hpr, hd, hok⟩
  · rintro ⟨pr, sr, hv, hr, hpr, hd, hok⟩
    exact ⟨_, receivedTimeoutHybrid_eval.mpr ⟨sr, pr, rfl, hr, hpr, hd, hok⟩, hv⟩

/-- A spend through `received_success_ecc` is `<remote_htlcsig>
<local_htlcsig> <payment_preimage>`. -/
theorem receivedSuccessEcc_spends :
    SpendsLeaf rule ctx d wit (k.receivedSuccessEcc hash) ↔
      ∃ remoteSig localSig preimage,
        Via rule d wit (k.receivedSuccessEcc hash) [remoteSig, localSig, preimage] ∧
        preimage.length = 32 ∧ Sha256.sha256 preimage = hash.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessEcc hash)) localSig k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessEcc hash)) remoteSig
          k.remoteHtlc.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨x, sl, sr, rfl, hx, hd, hl, hr⟩ := receivedSuccessEcc_eval.mp h
    exact ⟨sr, sl, x, hv, hx, hd, hl, hr⟩
  · rintro ⟨sr, sl, x, hv, hx, hd, hl, hr⟩
    exact ⟨_, receivedSuccessEcc_eval.mpr ⟨x, sl, sr, rfl, hx, hd, hl, hr⟩, hv⟩

/-- A spend through `received_success_hybrid` is `<remote_pq_htlcsig>
<remote_htlcsig> <local_pq_htlcsig> <local_htlcsig> <payment_preimage>`. -/
theorem receivedSuccessHybrid_spends :
    SpendsLeaf rule ctx d wit (k.receivedSuccessHybrid hash) ↔
      ∃ remotePqSig remoteSig localPqSig localSig preimage,
        Via rule d wit (k.receivedSuccessHybrid hash)
          [remotePqSig, remoteSig, localPqSig, localSig, preimage] ∧
        preimage.length = 32 ∧ Sha256.sha256 preimage = hash.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) localSig
          k.localHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) localPqSig
          k.localPqHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) remoteSig
          k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx (k.receivedSuccessHybrid hash)) remotePqSig
          k.remotePqHtlc.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨x, sl, pl, sr, pr, rfl, hx, hd, hl, hpl, hr, hpr⟩ :=
      receivedSuccessHybrid_eval.mp h
    exact ⟨pr, sr, pl, sl, x, hv, hx, hd, hl, hpl, hr, hpr⟩
  · rintro ⟨pr, sr, pl, sl, x, hv, hx, hd, hl, hpl, hr, hpr⟩
    exact ⟨_, receivedSuccessHybrid_eval.mpr ⟨x, sl, pl, sr, pr, rfl, hx, hd, hl, hpl, hr, hpr⟩,
      hv⟩

/-- A spend through `offered_ptlc_claim_ecc` is `<local_htlcsig>
<remote_htlcsig>`. -/
theorem claimEcc_spends :
    SpendsLeaf rule ctx d wit k.claimEcc ↔
      ∃ localSig remoteSig, Via rule d wit k.claimEcc [localSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx k.claimEcc) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.claimEcc) localSig k.localHtlc.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sr, sl, rfl, hr, hl⟩ := claimEcc_eval.mp h
    exact ⟨sl, sr, hv, hr, hl⟩
  · rintro ⟨sl, sr, hv, hr, hl⟩
    exact ⟨_, claimEcc_eval.mpr ⟨sr, sl, rfl, hr, hl⟩, hv⟩

/-- A spend through `offered_ptlc_claim_hybrid` is `<local_htlcsig>
<remote_pq_payment_sig> <remote_htlcsig>`. -/
theorem claimHybrid_spends :
    SpendsLeaf rule ctx d wit k.claimHybrid ↔
      ∃ localSig remotePqSig remoteSig,
        Via rule d wit k.claimHybrid [localSig, remotePqSig, remoteSig] ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) remoteSig k.remoteHtlc.1 ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) remotePqSig k.remotePqPayment.1 ∧
        Signed (Output.leafEnv rule ctx k.claimHybrid) localSig k.localHtlc.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sr, pr, sl, rfl, hr, hpr, hl⟩ := claimHybrid_eval.mp h
    exact ⟨sl, pr, sr, hv, hr, hpr, hl⟩
  · rintro ⟨sl, pr, sr, hv, hr, hpr, hl⟩
    exact ⟨_, claimHybrid_eval.mpr ⟨sr, pr, sl, rfl, hr, hpr, hl⟩, hv⟩

/-- A spend through `htlc_revoke_ecc` is `<revocation_sig>`. -/
theorem revokeEcc_spends :
    SpendsLeaf rule ctx d wit k.revokeEcc ↔
      ∃ revocationSig, Via rule d wit k.revokeEcc [revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeEcc) revocationSig k.revocation.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sig, rfl, hs⟩ := revokeEcc_eval.mp h
    exact ⟨sig, hv, hs⟩
  · rintro ⟨sig, hv, hs⟩
    exact ⟨_, revokeEcc_eval.mpr ⟨sig, rfl, hs⟩, hv⟩

/-- A spend through `htlc_revoke_hybrid` is `<remote_pq_revocation_sig>
<per_commitment_secret> <revocation_sig>`. The script checks only that the
middle item hashes to `per_commitment_hash`. -/
theorem revokeHybrid_spends :
    SpendsLeaf rule ctx d wit k.revokeHybrid ↔
      ∃ remotePqSig secret revocationSig,
        Via rule d wit k.revokeHybrid [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.revokeHybrid) remotePqSig k.remotePqRevocation.1 := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨sig, x, pq, rfl, hs, hx, hpq⟩ := revokeHybrid_eval.mp h
    exact ⟨pq, x, sig, hv, hs, hx, hpq⟩
  · rintro ⟨pq, x, sig, hv, hs, hx, hpq⟩
    exact ⟨_, revokeHybrid_eval.mpr ⟨sig, x, pq, rfl, hs, hx, hpq⟩, hv⟩

end CommitKeys

end PqChain.Script
