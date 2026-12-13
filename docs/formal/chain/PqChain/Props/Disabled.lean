import PqChain.Props.Adaptor

/-!
  # ECC leaves disabled

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The base-layer rule has a switch, `rule.eccDisabled`, that makes every
  spend through an ECC leaf fail. This module states what each output
  allows once it is set.

  * `ecc_leaf_rejected`: for any output, no witness that is a spend through
    an ECC leaf is accepted. The `_no_ecc_spend` theorems are this for each
    output of the channel.
  * `Delayed.hybrid`, `TwoKey.hybrid` and the rest: each path is then its
    hybrid leaf, with the SHRINCS signatures that leaf checks. With the
    `_paths` theorems these say that every accepted spend is through a
    hybrid leaf. `PqChain.Props.Roles` has the same fact by role
    (`toLocal_roles_disabled` and the others), and `Revocation.hybrid` is
    the revocation path.
  * `offeredPtlc_disabled_claim`, `receivedPtlc_disabled_success`: the PTLC
    outputs.

  ## PTLCs with ECC leaves disabled

  A node must not offer a PTLC once it holds ECC leaves to be disabled
  (PT3), and a PTLC pending at that moment is resolved through the hybrid
  leaves. The two theorems say what those leaves check: a claim, or a
  success spend, holds the SHRINCS signatures of the hybrid leaf, and its
  P-521 signature is still the one that reveals the scalar of a
  pre-signature it completes (`RevealsScalar`). So the property of
  `PqChain.Props.Adaptor` holds through the hybrid leaves.

  **The point lock is then exactly as strong as P-521.** A SHRINCS signature
  cannot be an adaptor signature, and no script holds the point. The
  SHRINCS keys in a hybrid PTLC leaf stop a party that can forge P-521
  signatures, and holds none of those keys, from spending the output. They
  do not stop the node on the claiming side, which holds its own SHRINCS
  key, from claiming without the scalar if it can forge the other node's
  P-521 signature, and they do not stop anyone who can compute discrete
  logarithms on P-521 from computing the scalar from the point (PT1).
  Nothing in this module weakens or strengthens that. The theorems state
  which checks the leaf makes.
-/

namespace PqChain.Props

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

variable {k : CommitKeys} {p : PaymentKeys} {hash : Digest} {expiry : LockTime} {rule : Rule}
  {flags : Flags} {ctx : SpendContext} {d : Output} {wit : List (List UInt8)}

/-! ## No spend through an ECC leaf -/

/-- The proof of a leaf starts with the leaf version of the leaf's kind. -/
theorem proof_head {d : Output} {rule : Rule} {l : Leaf} {proof : List UInt8}
    (h : (l, proof) ∈ d.proofs rule) : proof.head? = some (rule.leafVersion l.kind) := by
  simp only [Output.proofs, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨q, -, rfl, rfl⟩ := h
  rfl

/-- **With ECC leaves disabled, no spend through an ECC leaf is accepted.**
For an output whose tree is within the proof depth, a witness that is a
spend through an ECC leaf of the output, whatever its items, is refused.

Hypotheses: ECC leaves are disabled, the tree's depth is at most 128, the
tree's binding hypothesis and `Active`. -/
theorem ecc_leaf_rejected (hdis : rule.eccDisabled = true) (hdepth : d.tree.depth ≤ 128)
    (hbind : d.Binding rule) (hact : Active rule flags) {l : Leaf} {items : List (List UInt8)}
    (hkind : l.kind = .ecc) (hvia : Via rule d wit l items) : ¬ Accepts rule flags ctx wit d := by
  intro h
  obtain ⟨l', -, hen, stack, -, proof', hmem', hw'⟩ := via_of_verifyOutput d hdepth hbind hact ctx h
  obtain ⟨proof, hmem, hw⟩ := hvia
  rw [hw] at hw'
  have htail := (List.append_inj' hw' (by simp)).2
  simp only [List.cons.injEq, and_true] at htail
  have hhead := proof_head hmem
  rw [htail.2, proof_head hmem'] at hhead
  have hk : rule.leafKind? (rule.leafVersion l'.kind) = rule.leafKind? (rule.leafVersion l.kind) := by
    rw [Option.some.inj hhead]
  simp only [Rule.leafKind?_leafVersion, Option.some.injEq] at hk
  exact hen ⟨hk.trans hkind, hdis⟩

/-- The `to_local` tree is within the proof depth. -/
theorem toLocalOutput_depth (k : CommitKeys) : k.toLocalOutput.tree.depth ≤ 128 := by
  exact (Output.depth_ofBranches_le _ _ _).trans (by decide)

/-- **No ECC spend of `to_local` or of a second-level output** once ECC
leaves are disabled. -/
theorem toLocal_no_ecc_spend (hdis : rule.eccDisabled = true)
    (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags) {l : Leaf}
    {items : List (List UInt8)} (hkind : l.kind = .ecc)
    (hvia : Via rule k.toLocalOutput wit l items) :
    ¬ Accepts rule flags ctx wit k.toLocalOutput :=
  ecc_leaf_rejected hdis (toLocalOutput_depth k) hbind hact hkind hvia

/-- **No ECC spend of `to_remote`** once ECC leaves are disabled. -/
theorem toRemote_no_ecc_spend (hdis : rule.eccDisabled = true) (hbind : p.output.Binding rule)
    (hact : Active rule flags) {l : Leaf} {items : List (List UInt8)} (hkind : l.kind = .ecc)
    (hvia : Via rule p.output wit l items) : ¬ Accepts rule flags ctx wit p.output :=
  ecc_leaf_rejected hdis p.output_depth hbind hact hkind hvia

/-- **No ECC spend of an offered HTLC output** once ECC leaves are
disabled. -/
theorem offeredHtlc_no_ecc_spend (hdis : rule.eccDisabled = true)
    (hbind : (k.offeredHtlc hash).Binding rule) (hact : Active rule flags) {l : Leaf}
    {items : List (List UInt8)} (hkind : l.kind = .ecc)
    (hvia : Via rule (k.offeredHtlc hash) wit l items) :
    ¬ Accepts rule flags ctx wit (k.offeredHtlc hash) :=
  ecc_leaf_rejected hdis (htlcTree_depth ..) hbind hact hkind hvia

/-- **No ECC spend of a received HTLC output** once ECC leaves are
disabled. -/
theorem receivedHtlc_no_ecc_spend (hdis : rule.eccDisabled = true)
    (hbind : (k.receivedHtlc hash expiry).Binding rule) (hact : Active rule flags) {l : Leaf}
    {items : List (List UInt8)} (hkind : l.kind = .ecc)
    (hvia : Via rule (k.receivedHtlc hash expiry) wit l items) :
    ¬ Accepts rule flags ctx wit (k.receivedHtlc hash expiry) :=
  ecc_leaf_rejected hdis (htlcTree_depth ..) hbind hact hkind hvia

/-- **No ECC spend of an offered PTLC output** once ECC leaves are
disabled. -/
theorem offeredPtlc_no_ecc_spend (hdis : rule.eccDisabled = true)
    (hbind : k.offeredPtlc.Binding rule) (hact : Active rule flags) {l : Leaf}
    {items : List (List UInt8)} (hkind : l.kind = .ecc)
    (hvia : Via rule k.offeredPtlc wit l items) : ¬ Accepts rule flags ctx wit k.offeredPtlc :=
  ecc_leaf_rejected hdis (htlcTree_depth ..) hbind hact hkind hvia

/-- **No ECC spend of a received PTLC output** once ECC leaves are
disabled. -/
theorem receivedPtlc_no_ecc_spend (hdis : rule.eccDisabled = true)
    (hbind : (k.receivedPtlc expiry).Binding rule) (hact : Active rule flags) {l : Leaf}
    {items : List (List UInt8)} (hkind : l.kind = .ecc)
    (hvia : Via rule (k.receivedPtlc expiry) wit l items) :
    ¬ Accepts rule flags ctx wit (k.receivedPtlc expiry) :=
  ecc_leaf_rejected hdis (htlcTree_depth ..) hbind hact hkind hvia

/-! ## Each path is its hybrid leaf -/

/-- With ECC leaves disabled, the owner's delayed spend is through
`to_local_delay_hybrid` with both of the owner's signatures. -/
theorem Delayed.hybrid (hdis : rule.eccDisabled = true) (h : Delayed k rule ctx d wit) :
    SignedThrough rule ctx d wit k.toLocal.delayHybrid k.localDelayed.1 ∧
      SignedThrough rule ctx d wit k.toLocal.delayHybrid k.localPqDelayed.1 := by
  rcases h.1 with ⟨hen, -⟩ | h
  · simp [hdis] at hen
  · exact h

/-- With ECC leaves disabled, a spend through a two-key leaf is through the
hybrid one with all four signatures. -/
theorem TwoKey.hybrid (hdis : rule.eccDisabled = true) (h : TwoKey k rule ctx d wit) :
    SignedThrough rule ctx d wit k.timeoutHybrid k.localHtlc.1 ∧
      SignedThrough rule ctx d wit k.timeoutHybrid k.localPqHtlc.1 ∧
      SignedThrough rule ctx d wit k.timeoutHybrid k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit k.timeoutHybrid k.remotePqHtlc.1 := by
  rcases h with ⟨hen, -⟩ | h
  · simp [hdis] at hen
  · exact h

/-- With ECC leaves disabled, the remote node's success spend is through
`offered_success_hybrid` with both of its signatures. -/
theorem RemoteSuccess.hybrid (hdis : rule.eccDisabled = true)
    (h : RemoteSuccess k rule ctx d wit hash) :
    SignedThrough rule ctx d wit (k.offeredSuccessHybrid hash) k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit (k.offeredSuccessHybrid hash) k.remotePqPayment.1 := by
  rcases h.1 with ⟨hen, -⟩ | h
  · simp [hdis] at hen
  · exact h

/-- With ECC leaves disabled, the owner's success spend is through
`received_success_hybrid` with all four signatures. -/
theorem OwnerSuccess.hybrid (hdis : rule.eccDisabled = true)
    (h : OwnerSuccess k rule ctx d wit hash) :
    SignedThrough rule ctx d wit (k.receivedSuccessHybrid hash) k.localHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedSuccessHybrid hash) k.localPqHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedSuccessHybrid hash) k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedSuccessHybrid hash) k.remotePqHtlc.1 := by
  rcases h.1 with ⟨hen, -⟩ | h
  · simp [hdis] at hen
  · exact h

/-- With ECC leaves disabled, the remote node's timeout spend is through
`received_timeout_hybrid` with both of its signatures. -/
theorem RemoteTimeout.hybrid (hdis : rule.eccDisabled = true)
    (h : RemoteTimeout k rule ctx d wit expiry) :
    SignedThrough rule ctx d wit (k.receivedTimeoutHybrid expiry) k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedTimeoutHybrid expiry) k.remotePqPayment.1 := by
  rcases h.1 with ⟨hen, -⟩ | h
  · simp [hdis] at hen
  · exact h

/-- With ECC leaves disabled, a claim of an offered PTLC is through
`offered_ptlc_claim_hybrid` with its three signatures. -/
theorem Claim.hybrid (hdis : rule.eccDisabled = true) (h : Claim k rule ctx d wit) :
    SignedThrough rule ctx d wit k.claimHybrid k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit k.claimHybrid k.remotePqPayment.1 ∧
      SignedThrough rule ctx d wit k.claimHybrid k.localHtlc.1 := by
  rcases h with ⟨hen, -⟩ | h
  · simp [hdis] at hen
  · exact h

/-- With ECC leaves disabled, a spend of a `to_remote` tree is through
`to_remote_hybrid` with both signatures. -/
theorem Payment.hybrid (hdis : rule.eccDisabled = true) (h : Payment p rule ctx d wit) :
    SignedThrough rule ctx d wit p.hybrid p.key.1 ∧
      SignedThrough rule ctx d wit p.hybrid p.pqKey.1 := by
  rcases h with ⟨hen, -⟩ | h
  · simp [hdis] at hen
  · exact h

/-! ## The PTLC outputs -/

/-- **An offered PTLC output with ECC leaves disabled.** Every accepted
spend is a spend through a two-key leaf, a revocation spend, or a claim
through `offered_ptlc_claim_hybrid` with the items `<local_htlcsig>
<remote_pq_payment_sig> <remote_htlcsig>`, in which `local_htlcsig` reveals
the scalar of any pre-signature under `local_htlcpubkey` that it completes,
`remote_pq_payment_sig` verifies under the remote node's
`remote_pq_payment_key` and `remote_htlcsig` under `remote_htlcpubkey`.

Hypotheses: ECC leaves are disabled, the tree's binding hypothesis,
`Active`, and the adaptor interface `A` with its two laws. The point lock
is carried by the P-521 check alone, so it is exactly as strong as P-521
(PT1). -/
theorem offeredPtlc_disabled_claim (A : Adaptor rule.schemes) (hdis : rule.eccDisabled = true)
    (hbind : k.offeredPtlc.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.offeredPtlc) :
    TwoKey k rule ctx k.offeredPtlc wit ∨ Revocation k rule ctx k.offeredPtlc wit ∨
      ∃ localSig remotePqSig remoteSig,
        Via rule k.offeredPtlc wit k.claimHybrid [localSig, remotePqSig, remoteSig] ∧
        RevealsScalar A ctx k.claimHybrid localSig k.localHtlc.1 ∧
        VerifiesShrincs rule ctx k.claimHybrid remotePqSig k.remotePqPayment.1 ∧
        VerifiesP521 rule ctx k.claimHybrid remoteSig k.remoteHtlc.1 := by
  rcases (CommitKeys.offeredPtlc_disabled_spend_iff rule hdis hbind hact ctx wit).mp h with
    ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ | ⟨l, pr, r, hvia, hr, hpr, hl⟩ |
    ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl (.inr ⟨.intro hvia (by simp) hl, .intro hvia (by simp) hpl,
      .intro hvia (by simp) hr, .intro hvia (by simp) hpr⟩)
  · exact .inr (.inr ⟨l, pr, r, hvia, ((signed_p521_iff k.localHtlc.2).mp hl).reveals A,
      ((signed_shrincs_iff k.remotePqPayment.2).mp hpr).2,
      (signed_p521_iff k.remoteHtlc.2).mp hr⟩)
  · exact .inr (.inl (.inr ⟨.intro hvia (by simp) hs, .intro hvia (by simp) hpq, x,
      mem_of_via hvia (by simp), hx⟩))

/-- **A received PTLC output with ECC leaves disabled.** Every accepted
spend is the remote node's timeout spend, a revocation spend, or a success
spend through the hybrid two-key leaf with the items `<remote_pq_htlcsig>
<remote_htlcsig> <local_pq_htlcsig> <local_htlcsig>`, in which
`remote_htlcsig` reveals the scalar of any pre-signature under
`remote_htlcpubkey` that it completes, and the other three verify under
`remote_pq_htlc_key`, `local_pq_htlc_key` and `local_htlcpubkey`.

Hypotheses: ECC leaves are disabled, the tree's binding hypothesis,
`Active`, and the adaptor interface `A` with its two laws. The point lock
is carried by the P-521 check alone, so it is exactly as strong as P-521
(PT1). -/
theorem receivedPtlc_disabled_success (A : Adaptor rule.schemes)
    (hdis : rule.eccDisabled = true) (hbind : (k.receivedPtlc expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedPtlc expiry)) :
    RemoteTimeout k rule ctx (k.receivedPtlc expiry) wit expiry ∨
      Revocation k rule ctx (k.receivedPtlc expiry) wit ∨
      ∃ remotePqSig remoteSig localPqSig localSig,
        Via rule (k.receivedPtlc expiry) wit k.timeoutHybrid
          [remotePqSig, remoteSig, localPqSig, localSig] ∧
        RevealsScalar A ctx k.timeoutHybrid remoteSig k.remoteHtlc.1 ∧
        VerifiesShrincs rule ctx k.timeoutHybrid remotePqSig k.remotePqHtlc.1 ∧
        VerifiesShrincs rule ctx k.timeoutHybrid localPqSig k.localPqHtlc.1 ∧
        VerifiesP521 rule ctx k.timeoutHybrid localSig k.localHtlc.1 := by
  rcases (CommitKeys.receivedPtlc_disabled_spend_iff rule hdis hbind hact ctx wit).mp h with
    ⟨pr, r, hvia, hr, hpr, hd, hok⟩ | ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ |
    ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl ⟨.inr ⟨.intro hvia (by simp) hr, .intro hvia (by simp) hpr⟩, hd,
      (lockTimeOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inr ⟨pr, r, pl, l, hvia, ((signed_p521_iff k.remoteHtlc.2).mp hr).reveals A,
      ((signed_shrincs_iff k.remotePqHtlc.2).mp hpr).2,
      ((signed_shrincs_iff k.localPqHtlc.2).mp hpl).2, (signed_p521_iff k.localHtlc.2).mp hl⟩)
  · exact .inr (.inl (.inr ⟨.intro hvia (by simp) hs, .intro hvia (by simp) hpq, x,
      mem_of_via hvia (by simp), hx⟩))

end PqChain.Props
