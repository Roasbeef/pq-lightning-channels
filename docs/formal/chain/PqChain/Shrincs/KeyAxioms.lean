import PqChain.Shrincs.Keys
import PqChain.Shrincs.Game

/-!
  # The axiom audit of the SHRINCS key and signer modules

  As `PqChain.Shrincs.Axioms` does for the rest of the layer, this module
  prints the axioms of every theorem of `PqChain.Shrincs.Leaves`,
  `PqChain.Shrincs.Signer`, `PqChain.Shrincs.Keys` and
  `PqChain.Shrincs.Game` that the README names, and `#guard_msgs` fails the
  build if a list changes, so a `sorry` or a new axiom under one of them
  stops `make chain`.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic. The named hypotheses of these
  theorems are arguments, not axioms, and none of the theorems assumes or
  concludes that a SHRINCS signature cannot be forged.
-/

/--
info: 'PqChain.Shrincs.Layouts.leafAt_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Layouts.leafAt_injective

/--
info: 'PqChain.Shrincs.leafId_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.leafId_injective

/--
info: 'PqChain.Shrincs.sign_leafId' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.sign_leafId

/--
info: 'PqChain.Shrincs.noReuse_leafLog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.noReuse_leafLog

/--
info: 'PqChain.Shrincs.Signer.Funding.funding_no_leaf_reuse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Signer.Funding.funding_no_leaf_reuse

/--
info: 'PqChain.Shrincs.Signer.Funding.same_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Signer.Funding.same_leaf

/--
info: 'PqChain.Shrincs.Signer.Funding.stateful_at_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Signer.Funding.stateful_at_leaf

/--
info: 'PqChain.Shrincs.Signer.unguarded_closing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Signer.unguarded_closing

/--
info: 'PqChain.Shrincs.Keys.one_leaf_stateless' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.one_leaf_stateless

/--
info: 'PqChain.Shrincs.Keys.Params.fixed_no_leaf_reuse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.Params.fixed_no_leaf_reuse

/--
info: 'PqChain.Shrincs.Keys.Params.lost_stateless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.Params.lost_stateless

/--
info: 'PqChain.Shrincs.Keys.Params.signerKey_of_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.Params.signerKey_of_hash

/--
info: 'PqChain.Shrincs.Keys.Params.signer_leaves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.Params.signer_leaves

/--
info: 'PqChain.Shrincs.Keys.Params.signer_no_leaf_reuse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.Params.signer_no_leaf_reuse

/--
info: 'PqChain.Shrincs.Keys.Params.owner_leaves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.Params.owner_leaves

/--
info: 'PqChain.Shrincs.Keys.own_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.own_unique

/--
info: 'PqChain.Shrincs.Keys.Params.owner_no_leaf_reuse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.Params.owner_no_leaf_reuse

/--
info: 'PqChain.Shrincs.Keys.commitKeysOf_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Keys.commitKeysOf_keys

/--
info: 'PqChain.Shrincs.Game.game_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Game.game_hypothesis

/--
info: 'PqChain.Shrincs.Game.released_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Game.released_first

/--
info: 'PqChain.Shrincs.Game.balanced_counter' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Game.balanced_counter

/--
info: 'PqChain.Shrincs.Game.closing_counter' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqChain.Shrincs.Game.closing_counter
