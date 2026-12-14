import PqChain.Chain.Timing
import PqChain.Chain.Policy
import PqChain.Chain.Life

/-!
  # The axiom audit of the chain layer

  `lake build` accepts a proof that uses `sorry`, with a warning. This module
  prints the axioms of every theorem of `PqChain.Chain` that the README
  names, and `#guard_msgs` fails the build if a list changes, so a `sorry`
  or a new axiom under one of them stops `make chain`. The checks of
  `PqChain.Chain.Life` and of the toy section of `PqChain.Chain.Policy` are
  `#guard`s, which fail the build on their own.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic, and two more that come from
  btclean: `BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5` and
  `BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5`, two
  `bv_decide` certificates in btclean's CompactSize codec, which btclean's
  own audit admits. The second enters through btclean's transaction codec,
  which its consensus model uses, so the theorems about blocks carry it and
  the theorems of the other layers do not. No proof in this package uses
  `bv_decide`, and this package adds no axiom.

  None of these theorems assumes that a signature cannot be forged or that
  a hash has no collision or preimage, and none says the channel is
  secure.
-/

/--
info: 'PqChain.Chain.pqConnectBlockVerdict_eq_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.pqConnectBlockVerdict_eq_ok_iff

/--
info: 'PqChain.Chain.pqConnectBlocks_eq_some_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.pqConnectBlocks_eq_some_iff

/--
info: 'PqChain.Chain.checkPqValidChain_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.checkPqValidChain_iff

/--
info: 'PqChain.Chain.PqBlockConnects.accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.PqBlockConnects.accepts

/--
info: 'PqChain.Chain.spent_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.spent_length

/--
info: 'PqChain.Chain.BlockConnects.relativeLock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.BlockConnects.relativeLock

/--
info: 'PqChain.Chain.BlockConnects.lockTime_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.BlockConnects.lockTime_lt

/--
info: 'PqChain.Chain.height_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.height_before

/--
info: 'PqChain.Chain.coin_height_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.coin_height_le

/--
info: 'PqChain.Chain.heightsBelow_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.heightsBelow_before

/--
info: 'PqChain.Chain.ValidChain.spend_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.ValidChain.spend_unique

/--
info: 'PqChain.Chain.disable_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Chain.disable_eq_zero

/--
info: 'PqChain.Chain.type_eq_zero_and_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Chain.type_eq_zero_and_value

/--
info: 'PqChain.Chain.BlockConnects.sequenceMet_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.BlockConnects.sequenceMet_height

/--
info: 'PqChain.Chain.toLocal_confirms_after_delay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.toLocal_confirms_after_delay

/--
info: 'PqChain.Chain.secondLevel_confirms_after_delay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.secondLevel_confirms_after_delay

/--
info: 'PqChain.Chain.BlockConnects.lockTimeMet_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.BlockConnects.lockTimeMet_height

/--
info: 'PqChain.Chain.receivedHtlc_timeout_after_expiry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.receivedHtlc_timeout_after_expiry

/--
info: 'PqChain.Chain.receivedPtlc_timeout_after_expiry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.receivedPtlc_timeout_after_expiry

/--
info: 'PqChain.Chain.htlcTimeoutTx_after_expiry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.htlcTimeoutTx_after_expiry

/--
info: 'PqChain.Chain.htlcSuccessTx_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.htlcSuccessTx_final

/--
info: 'PqChain.Chain.revocation_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.revocation_first

/--
info: 'PqChain.Chain.funding_spent_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.funding_spent_once

/--
info: 'PqChain.Chain.Policy.TrucPackage.childPays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.Policy.TrucPackage.childPays

/--
info: 'PqChain.Chain.Policy.not_trucPackage_of_child_over' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
 BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Chain.Policy.not_trucPackage_of_child_over

/--
info: 'PqChain.Chain.Policy.shrincsStateless_vbytes' does not depend on any axioms
-/
#guard_msgs in
#print axioms PqChain.Chain.Policy.shrincsStateless_vbytes

/--
info: 'PqChain.Chain.Policy.stateless_input_over_child_limit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Chain.Policy.stateless_input_over_child_limit
