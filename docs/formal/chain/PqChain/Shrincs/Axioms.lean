import PqChain.Shrincs.Run
import PqChain.Shrincs.Sizes

/-!
  # The axiom audit of the SHRINCS layer

  `lake build` accepts a proof that uses `sorry`, with a warning. This module
  prints the axioms of every theorem of `PqChain.Shrincs` that the README
  names, and `#guard_msgs` fails the build if a list changes, so a `sorry`
  or a new axiom under one of them stops `make chain`.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic. The last entry is `Active` for the
  rule with real SHRINCS verification, which the run of `PqChain.Shrincs.Run`
  rests on.

  None of these theorems assumes or concludes that a SHRINCS signature
  cannot be forged, and none says the channel is secure.
-/

/--
info: 'PqChain.Shrincs.shrincsVerify_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.shrincsVerify_length

/--
info: 'PqChain.Shrincs.shrincsItemSize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.shrincsItemSize

/--
info: 'PqChain.Shrincs.pqsigContext_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.pqsigContext_length

/--
info: 'PqChain.Shrincs.commitment_leafAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.commitment_leafAt

/--
info: 'PqChain.Shrincs.closing_leafAt_chain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.closing_leafAt_chain

/--
info: 'PqChain.Shrincs.closing_leafAt_last' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.closing_leafAt_last

/--
info: 'PqChain.Shrincs.closingLayout_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.closingLayout_valid

/--
info: 'PqChain.Shrincs.checkLeaf_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.checkLeaf_unique

/--
info: 'PqChain.Shrincs.closing_ne_commitment' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.closing_ne_commitment

/--
info: 'PqChain.Shrincs.verifyClosing_not_commitment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.verifyClosing_not_commitment

/--
info: 'PqChain.Shrincs.verifyCommitment_not_closing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.verifyCommitment_not_closing

/--
info: 'PqChain.Shrincs.checkLeaf_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.checkLeaf_sign

/--
info: 'PqChain.Shrincs.commitment_sig_verifies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.commitment_sig_verifies

/--
info: 'PqChain.Shrincs.closing_sig_verifies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.closing_sig_verifies

/--
info: 'PqChain.Shrincs.wrong_layout_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.wrong_layout_accepts

/--
info: 'PqChain.Shrincs.shrincsStateful_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.shrincsStateful_eq

/--
info: 'PqChain.Shrincs.balanced_sig_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.balanced_sig_length

/--
info: 'PqChain.Shrincs.funding_sig_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.funding_sig_length

/--
info: 'PqChain.Shrincs.htlc_sig_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.htlc_sig_length

/--
info: 'PqChain.Shrincs.fixed_sig_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.fixed_sig_length

/--
info: 'PqChain.Shrincs.stateless_sig_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.stateless_sig_length

/--
info: 'PqChain.Shrincs.closing_commitment_sig_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.closing_commitment_sig_length

/--
info: 'PqChain.Shrincs.htlc_capacity_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.htlc_capacity_signed

/--
info: 'PqChain.Shrincs.csLen_htlcs_closing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.csLen_htlcs_closing

/--
info: 'PqChain.Shrincs.htlc_capacity_closing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.htlc_capacity_closing

/--
info: 'PqChain.Shrincs.Run.active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Run.active
