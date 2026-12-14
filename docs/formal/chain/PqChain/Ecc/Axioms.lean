import PqChain.Ecc.Tests
import PqChain.Ecc.Ptlc

/-!
  # The axiom audit of the P-521 layer

  This module prints the axioms of every theorem of `PqChain.Ecc` that the
  README names, and `#guard_msgs` fails the build if a list changes, so a
  `sorry` or a new axiom under one of them stops `make chain`. The checks
  of `PqChain.Ecc.Tests` are `#guard`s, which fail the build on their own.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic, and, for the PTLC theorems, which
  reach btclean's transaction codecs, btclean's
  `BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5`, as in
  `PqChain.Props.Axioms`. libp521's theorems that these use add no axiom.

  None of these theorems assumes that a signature cannot be forged, that a
  hash has no collision, or that a discrete logarithm is hard, and none
  says the channel is secure. The hash to a scalar and the nonce seed
  derivation are parameters, and a theorem that needs a property of one
  takes it as a hypothesis.
-/

/--
info: 'PqChain.Ecc.sign_verifies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.sign_verifies

/--
info: 'PqChain.Ecc.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.verify_iff

/--
info: 'PqChain.Ecc.verify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.verify_sound

/--
info: 'PqChain.Ecc.preVerify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.preVerify_sound

/--
info: 'PqChain.Ecc.adapt_verifies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.adapt_verifies

/--
info: 'PqChain.Ecc.extract_reveals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.extract_reveals

/--
info: 'PqChain.Ecc.adapt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.adapt_eq

/--
info: 'PqChain.Ecc.adaptor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.adaptor

/--
info: 'PqChain.Ecc.Ptlc.revealsScalar_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Ecc.Ptlc.revealsScalar_iff

/--
info: 'PqChain.Ecc.Ptlc.offeredPtlc_claim_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Ecc.Ptlc.offeredPtlc_claim_reveals

/--
info: 'PqChain.Ecc.Ptlc.receivedPtlc_success_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Ecc.Ptlc.receivedPtlc_success_reveals

/--
info: 'PqChain.Ecc.Ptlc.reveals_presigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Ecc.Ptlc.reveals_presigned

/--
info: 'PqChain.Ecc.derivePriv_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.derivePriv_spec

/--
info: 'PqChain.Ecc.revocationPriv_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.revocationPriv_spec

/--
info: 'PqChain.Ecc.revocation_of_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.revocation_of_secret

/--
info: 'PqChain.Ecc.xonly_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.xonly_eq_iff

/--
info: 'PqChain.Ecc.keys_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.keys_differ

/--
info: 'PqChain.Ecc.htlcKeys_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.htlcKeys_differ

/--
info: 'PqChain.Ecc.revocation_ne_delayed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.revocation_ne_delayed

/--
info: 'PqChain.Ecc.publicKey_be' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.publicKey_be

/--
info: 'PqChain.Ecc.sign_xonly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.sign_xonly

/--
info: 'PqChain.Ecc.revocation_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.revocation_signs

/--
info: 'PqChain.Ecc.derivePubJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.derivePubJ_eq

/--
info: 'PqChain.Ecc.revocationPubJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.revocationPubJ_eq

/--
info: 'PqChain.Ecc.derivePrivJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.derivePrivJ_eq

/--
info: 'PqChain.Ecc.revocationPrivJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.revocationPrivJ_eq

/--
info: 'PqChain.Ecc.commitKeys_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.commitKeys_fixed

/--
info: 'PqChain.Ecc.commitKeys_revocation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.commitKeys_revocation

/--
info: 'PqChain.Ecc.generate_derive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.generate_derive

/--
info: 'PqChain.Ecc.keySort_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.keySort_comm

/--
info: 'PqChain.Ecc.aggregate_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.aggregate_comm

/--
info: 'PqChain.Ecc.fundingKeys_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.fundingKeys_comm

/--
info: 'PqChain.Ecc.verificationState_message' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.verificationState_message

/--
info: 'PqChain.Ecc.signingState_message' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.signingState_message

/--
info: 'PqChain.Ecc.verification_pair_stable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.verification_pair_stable

/--
info: 'PqChain.Ecc.seeds_differ' does not depend on any axioms
-/
#guard_msgs in
#print axioms PqChain.Ecc.seeds_differ

/--
info: 'PqChain.Ecc.signOnce_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.signOnce_twice

/--
info: 'PqChain.Ecc.runSign_once' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.runSign_once

/--
info: 'PqChain.Ecc.combine_verifies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Ecc.combine_verifies
