import PqChain.Props.Tests

/-!
  # The axiom audit of the channel's properties

  `lake build` accepts a proof that uses `sorry`, with a warning. This module
  prints the axioms of every theorem of `PqChain.Props` that the README
  names, and `#guard_msgs` fails the build if a list changes, so a `sorry`
  or a new axiom under one of them stops `make chain`. The checks of
  `PqChain.Props.Tests` are `#guard`s, which fail the build on their own.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic, and one more that comes from
  btclean: `BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5`, a
  `bv_decide` certificate in btclean's CompactSize codec, which btclean's
  own audit admits. It reaches a theorem here through btclean's
  transaction codecs, which `verifyOutput` and the signature message read.
  No proof in this package uses `bv_decide`, and this package adds no
  axiom.

  None of these theorems assumes that a signature cannot be forged, that a
  hash has no collision or preimage, or that a discrete logarithm is hard,
  and none says the channel is secure. Where a theorem needs such a fact it
  takes it as a hypothesis that its statement names: `Output.Binding`,
  `SighashBinding`, `OutputHashBinding`, `OnlySigned`, and the law fields
  of the `Adaptor` interface.
-/

/--
info: 'PqChain.Props.signed_p521_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.signed_p521_iff

/--
info: 'PqChain.Props.signed_shrincs_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.signed_shrincs_iff

/--
info: 'PqChain.Props.SignedThrough.p521' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.SignedThrough.p521

/--
info: 'PqChain.Props.SignedThrough.shrincs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.SignedThrough.shrincs

/--
info: 'PqChain.Props.checkSequence_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Props.checkSequence_iff

/--
info: 'PqChain.Props.checkLockTime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Props.checkLockTime_iff

/--
info: 'PqChain.Props.SequenceMet.blocks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Props.SequenceMet.blocks

/--
info: 'PqChain.Props.toLocal_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toLocal_spend_iff

/--
info: 'PqChain.Props.toLocal_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toLocal_paths

/--
info: 'PqChain.Props.toRemote_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toRemote_paths

/--
info: 'PqChain.Props.offeredHtlc_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredHtlc_paths

/--
info: 'PqChain.Props.receivedHtlc_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedHtlc_paths

/--
info: 'PqChain.Props.offeredPtlc_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredPtlc_paths

/--
info: 'PqChain.Props.receivedPtlc_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedPtlc_paths

/--
info: 'PqChain.Props.toLocal_roles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toLocal_roles

/--
info: 'PqChain.Props.toLocal_roles_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toLocal_roles_disabled

/--
info: 'PqChain.Props.toRemote_roles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toRemote_roles

/--
info: 'PqChain.Props.toRemote_roles_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toRemote_roles_disabled

/--
info: 'PqChain.Props.offeredHtlc_roles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredHtlc_roles

/--
info: 'PqChain.Props.offeredHtlc_roles_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredHtlc_roles_disabled

/--
info: 'PqChain.Props.receivedHtlc_roles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedHtlc_roles

/--
info: 'PqChain.Props.receivedHtlc_roles_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedHtlc_roles_disabled

/--
info: 'PqChain.Props.offeredPtlc_roles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredPtlc_roles

/--
info: 'PqChain.Props.offeredPtlc_roles_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredPtlc_roles_disabled

/--
info: 'PqChain.Props.receivedPtlc_roles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedPtlc_roles

/--
info: 'PqChain.Props.receivedPtlc_roles_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedPtlc_roles_disabled

/--
info: 'PqChain.Props.toLocal_delay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toLocal_delay

/--
info: 'PqChain.Props.secondLevel_delay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.secondLevel_delay

/--
info: 'PqChain.Props.toLocal_delay_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toLocal_delay_blocks

/--
info: 'PqChain.Props.Revocation.p521' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Revocation.p521

/--
info: 'PqChain.Props.Revocation.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Revocation.hybrid

/--
info: 'PqChain.Props.not_revocation_of_not_carries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.not_revocation_of_not_carries

/--
info: 'PqChain.Props.not_revocation_of_not_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.not_revocation_of_not_reveals

/--
info: 'PqChain.Props.Unrevoked.not_revocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Unrevoked.not_revocation

/--
info: 'PqChain.Props.toLocal_unrevoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toLocal_unrevoked

/--
info: 'PqChain.Props.offeredHtlc_unrevoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredHtlc_unrevoked

/--
info: 'PqChain.Props.receivedHtlc_unrevoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedHtlc_unrevoked

/--
info: 'PqChain.Props.offeredPtlc_unrevoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredPtlc_unrevoked

/--
info: 'PqChain.Props.receivedPtlc_unrevoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedPtlc_unrevoked

/--
info: 'PqChain.Props.offeredHtlc_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredHtlc_preimage

/--
info: 'PqChain.Props.receivedHtlc_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedHtlc_preimage

/--
info: 'PqChain.Props.receivedHtlc_preimage_before_expiry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedHtlc_preimage_before_expiry

/--
info: 'PqChain.Props.receivedHtlc_expiry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedHtlc_expiry

/--
info: 'PqChain.Props.receivedPtlc_expiry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedPtlc_expiry

/--
info: 'PqChain.Props.offeredHtlc_timeout_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredHtlc_timeout_signed

/--
info: 'PqChain.Props.Adaptor.extract_adapt' does not depend on any axioms
-/
#guard_msgs in
#print axioms PqChain.Props.Adaptor.extract_adapt

/--
info: 'PqChain.Props.Adaptor.forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Props.Adaptor.forward

/--
info: 'PqChain.Props.VerifiesP521.reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.VerifiesP521.reveals

/--
info: 'PqChain.Props.revealsScalar_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.revealsScalar_iff

/--
info: 'PqChain.Props.claimEcc_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.claimEcc_reveals

/--
info: 'PqChain.Props.claimHybrid_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.claimHybrid_reveals

/--
info: 'PqChain.Props.successEcc_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.successEcc_reveals

/--
info: 'PqChain.Props.successHybrid_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.successHybrid_reveals

/--
info: 'PqChain.Props.offeredPtlc_claim_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredPtlc_claim_reveals

/--
info: 'PqChain.Props.receivedPtlc_success_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedPtlc_success_reveals

/--
info: 'PqChain.Props.ecc_leaf_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.ecc_leaf_rejected

/--
info: 'PqChain.Props.toLocal_no_ecc_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toLocal_no_ecc_spend

/--
info: 'PqChain.Props.toRemote_no_ecc_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.toRemote_no_ecc_spend

/--
info: 'PqChain.Props.offeredHtlc_no_ecc_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredHtlc_no_ecc_spend

/--
info: 'PqChain.Props.receivedHtlc_no_ecc_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedHtlc_no_ecc_spend

/--
info: 'PqChain.Props.offeredPtlc_no_ecc_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredPtlc_no_ecc_spend

/--
info: 'PqChain.Props.receivedPtlc_no_ecc_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedPtlc_no_ecc_spend

/--
info: 'PqChain.Props.Delayed.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Delayed.hybrid

/--
info: 'PqChain.Props.TwoKey.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.TwoKey.hybrid

/--
info: 'PqChain.Props.RemoteSuccess.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.RemoteSuccess.hybrid

/--
info: 'PqChain.Props.OwnerSuccess.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.OwnerSuccess.hybrid

/--
info: 'PqChain.Props.RemoteTimeout.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.RemoteTimeout.hybrid

/--
info: 'PqChain.Props.Claim.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Claim.hybrid

/--
info: 'PqChain.Props.Payment.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Payment.hybrid

/--
info: 'PqChain.Props.offeredPtlc_disabled_claim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.offeredPtlc_disabled_claim

/--
info: 'PqChain.Props.receivedPtlc_disabled_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.receivedPtlc_disabled_success

/--
info: 'PqChain.Props.preimage_singleAcp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.preimage_singleAcp

/--
info: 'PqChain.Props.sigMessage_singleAcp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.sigMessage_singleAcp_eq

/--
info: 'PqChain.Props.leafMessage_singleAcp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.leafMessage_singleAcp_eq

/--
info: 'PqChain.Props.singleAcpView_eq_of_sigMessage_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.singleAcpView_eq_of_sigMessage_eq

/--
info: 'PqChain.Props.onlySigned_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.onlySigned_iff

/--
info: 'PqChain.Props.VerifiesP521.presigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.VerifiesP521.presigned

/--
info: 'PqChain.Props.TwoKey.presigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.TwoKey.presigned

/--
info: 'PqChain.Props.TwoKey.lockTime_of_presigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.TwoKey.lockTime_of_presigned

/--
info: 'PqChain.Props.TwoKey.output_of_presigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.TwoKey.output_of_presigned

/--
info: 'PqChain.Props.VerifiesP521.reveals_presigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.VerifiesP521.reveals_presigned

/--
info: 'PqChain.Props.leafEnv_eq_of_body_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.leafEnv_eq_of_body_eq

/--
info: 'PqChain.Props.leafWitness_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.leafWitness_spends

/--
info: 'PqChain.Props.assemble_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.assemble_spends

/--
info: 'PqChain.Props.Tests.secondLevelTx_offeredHtlc_twoKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Tests.secondLevelTx_offeredHtlc_twoKey

/--
info: 'PqChain.Props.Tests.ptlcClaimTx_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Tests.ptlcClaimTx_reveals

/--
info: 'PqChain.Props.Tests.toLocalSweep_delay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Props.Tests.toLocalSweep_delay

/--
info: 'PqChain.Props.Tests.reveals32_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Props.Tests.reveals32_iff

/--
info: 'PqChain.Props.Tests.degenerate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PqChain.Props.Tests.degenerate
