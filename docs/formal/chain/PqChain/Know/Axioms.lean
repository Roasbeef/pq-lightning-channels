import PqChain.Know.Run
import PqChain.Know.Exclusive

/-!
  # The axiom audit of the knowledge model and the step theorems

  `lake build` accepts a proof that uses `sorry`, with a warning. This module
  prints the axioms of every theorem of `PqChain.Know` that the README
  names, and `#guard_msgs` fails the build if a list changes, so a `sorry`
  or a new axiom under one of them stops `make chain`. The run of
  `PqChain.Know.Run` is `#guard`s, which fail the build on their own.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic, and
  `BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5`, the
  `bv_decide` certificate of btclean's CompactSize codec that
  `PqChain.Flow.Axioms` describes. This package adds no axiom.

  The theorems of `PqChain.Know.Exclusive` take `NoForgeryP521` and
  `NoForgeryShrincs` as hypotheses, and those of `PqChain.Know.View` and
  `PqChain.Know.Who` take `SignsP521` and `SignsShrincs`: they are in the
  statements, not axioms, so they do not appear here. None of these
  theorems says the channel is secure.
-/

/--
info: 'PqChain.Know.View.able_p521' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.View.able_p521

/--
info: 'PqChain.Know.View.able_shrincs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.View.able_shrincs

/--
info: 'PqChain.Know.View.able_adaptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.View.able_adaptor

/--
info: 'PqChain.Know.View.holdsP521_revocation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Know.View.holdsP521_revocation

/--
info: 'PqChain.Know.sweepLocal_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.sweepLocal_exists

/--
info: 'PqChain.Know.sweepRemote_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.sweepRemote_exists

/--
info: 'PqChain.Know.secondLevel_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.secondLevel_exists

/--
info: 'PqChain.Know.remoteSuccess_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.remoteSuccess_exists

/--
info: 'PqChain.Know.remoteTimeout_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.remoteTimeout_exists

/--
info: 'PqChain.Know.ptlcClaim_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.ptlcClaim_exists

/--
info: 'PqChain.Know.punishLocal_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.punishLocal_exists

/--
info: 'PqChain.Know.punishEntry_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.punishEntry_exists

/--
info: 'PqChain.Know.bump_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.bump_exists

/--
info: 'PqChain.Know.fire_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.fire_one

/--
info: 'PqChain.Know.toLocal_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.toLocal_owner

/--
info: 'PqChain.Know.toLocal_revoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.toLocal_revoked

/--
info: 'PqChain.Know.toRemote_remote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.toRemote_remote

/--
info: 'PqChain.Know.entry_revoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.entry_revoked

/--
info: 'PqChain.Know.offeredHtlc_remote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.offeredHtlc_remote

/--
info: 'PqChain.Know.receivedEntry_remote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.receivedEntry_remote

/--
info: 'PqChain.Know.secondLevel_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.secondLevel_owner

/--
info: 'PqChain.Know.offeredPtlc_remote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.offeredPtlc_remote

/--
info: 'PqChain.Know.toLocal_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.toLocal_taken

/--
info: 'PqChain.Know.toLocal_taken_pq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.toLocal_taken_pq

/--
info: 'PqChain.Know.toRemote_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.toRemote_taken

/--
info: 'PqChain.Know.toRemote_taken_pq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.toRemote_taken_pq

/--
info: 'PqChain.Know.entry_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.entry_taken

/--
info: 'PqChain.Know.entry_taken_pq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Know.entry_taken_pq

/--
info: 'PqChain.Know.Run.runRule_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Know.Run.runRule_real
