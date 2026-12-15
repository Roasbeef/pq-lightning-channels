import PqChain.Pair.Tests

/-!
  # The axiom audit of the two-node layer

  `lake build` accepts a proof that uses `sorry`, with a warning. This module
  prints the axioms of every theorem of `PqChain.Pair` that the README
  names, and `#guard_msgs` fails the build if a list changes, so a `sorry`
  or a new axiom under one of them stops `make chain`. The runs of
  `PqChain.Pair.Tests` are `#guard`s, which fail the build on their own.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic. The named hypotheses of the layer
  are not axioms: `Fair` (liveness), `Material.Opens` (the bytes), and the
  bound `Msg.Fits` are arguments of the theorems that use them, and
  `NonceSeed` is a parameter.

  None of these theorems assumes that a signature cannot be forged or that
  a hash has no collision or preimage, and none says the channel is
  secure.
-/

/-- info: 'PqChain.Pair.never_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.never_fails

/-- info: 'PqChain.Pair.one_holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.one_holder

/-- info: 'PqChain.Pair.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.agreement

/-- info: 'PqChain.Pair.liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.liveness

/-- info: 'PqChain.Pair.reach_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.reach_normal

/-- info: 'PqChain.Pair.Material.dec_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.Material.dec_enc

/-- info: 'PqChain.Pair.Material.decReest_encReest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.Material.decReest_encReest

/-- info: 'PqChain.Pair.wreach_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.wreach_sim

/-- info: 'PqChain.Pair.wired_never_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.wired_never_fails

/-- info: 'PqChain.Pair.wired_one_holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.wired_one_holder

/-- info: 'PqChain.Pair.wired_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.wired_agreement

/-- info: 'PqChain.Pair.wxstep_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.wxstep_complete

/-- info: 'PqChain.Pair.fund_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.fund_agrees

/-- info: 'PqChain.Pair.close_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.close_agrees

/-- info: 'PqChain.Pair.close_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.close_from_rest

/-- info: 'PqChain.Pair.Session.same_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.Session.same_pairs

/-- info: 'PqChain.Pair.Session.exchange_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.Session.exchange_verifies

/-- info: 'PqChain.Pair.Session.announce_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Pair.Session.announce_stable

/-- info: 'PqChain.Pair.Tests.testMaterial_opens' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChain.Pair.Tests.testMaterial_opens
