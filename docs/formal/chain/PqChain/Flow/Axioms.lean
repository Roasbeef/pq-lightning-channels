import PqChain.Flow.Tests

/-!
  # The axiom audit of the channel's state machine

  `lake build` accepts a proof that uses `sorry`, with a warning. This module
  prints the axioms of every theorem of `PqChain.Flow` that the README
  names, and `#guard_msgs` fails the build if a list changes, so a `sorry`
  or a new axiom under one of them stops `make chain`. The runs of
  `PqChain.Flow.Tests` are `#guard`s, which fail the build on their own.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic, and one more that comes from
  btclean: `BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5`, a
  `bv_decide` certificate in btclean's CompactSize codec, which btclean's
  own audit admits. No proof in this package uses `bv_decide`, and this
  package adds no axiom.

  The last two entries are `Active` for the toy rule, which the runs of
  `PqChain.Flow.Tests` rest on, and the ledger model's conservation
  theorem, from `docs/formal/lean`, as this package's toolchain checks it.

  None of these theorems assumes that a signature cannot be forged or that
  a hash has no collision or preimage, and none says the channel is
  secure.
-/

/--
info: 'PqChain.Flow.fire_sound_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.fire_sound_wf

/--
info: 'PqChain.Flow.Run.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.Run.accepted

/--
info: 'PqChain.Flow.Run.value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.Run.value

/--
info: 'PqChain.Flow.Run.whole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.Run.whole

/--
info: 'PqChain.Flow.Run.lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.Run.lineage

/--
info: 'PqChain.Tx.Commitment.outSum_outputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Tx.Commitment.outSum_outputs

/--
info: 'PqChain.Tx.Commitment.mem_outputs_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Tx.Commitment.mem_outputs_iff

/--
info: 'PqChain.Tx.Commitment.slots_backed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Tx.Commitment.slots_backed

/--
info: 'PqChain.Flow.Funding.agg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.Funding.agg

/--
info: 'PqChain.Flow.funding_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.funding_paths

/--
info: 'PqChain.Flow.Kind.paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.Kind.paths

/--
info: 'PqChain.Flow.fire_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.fire_path

/--
info: 'PqChain.Flow.update_hands_over' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.update_hands_over

/--
info: 'PqChain.Flow.publishRevoked_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.publishRevoked_secret

/--
info: 'PqChain.Flow.punish_needs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.punish_needs

/--
info: 'PqChain.Flow.mem_entries_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.mem_entries_iff

/--
info: 'PqChain.Flow.outputs_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.outputs_iff

/--
info: 'PqChain.Flow.commitmentNumber_tx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.commitmentNumber_tx

/--
info: 'PqChain.Flow.total_commitmentOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.total_commitmentOf

/--
info: 'PqChain.Flow.outputs_conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.outputs_conserved

/--
info: 'PqChain.Flow.admits_commitmentOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.admits_commitmentOf

/--
info: 'PqChain.Flow.shortfall_commitmentOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.shortfall_commitmentOf

/--
info: 'PqChain.Flow.solvent_of_reachableA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.solvent_of_reachableA

/--
info: 'PqChain.Flow.closePays_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.closePays_le

/--
info: 'PqChain.Flow.trimmed_entryOf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PqChain.Flow.trimmed_entryOf

/--
info: 'PqChain.Flow.runFrom_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.runFrom_run

/--
info: 'PqChain.Flow.fire_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.fire_step

/--
info: 'PqChain.Flow.Run.no_double_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.Run.no_double_spend

/--
info: 'PqChain.Flow.fire_wallet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.fire_wallet

/--
info: 'PqChain.Flow.Run.current_unrevoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.Run.current_unrevoked

/--
info: 'PqChain.Flow.forceClose_unrevoked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Flow.forceClose_unrevoked

/--
info: 'PqChain.Flow.number_commitmentOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.number_commitmentOf

/--
info: 'PqChain.Flow.mirror_commitmentOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.mirror_commitmentOf

/--
info: 'PqChain.Flow.mirror_ofLedger_idle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Flow.mirror_ofLedger_idle

/--
info: 'PqChain.Tx.Tests.active' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Tx.Tests.active

/--
info: 'PqChannels.Ledger.conservation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqChannels.Ledger.conservation

/--
info: 'PqChannels.Ledger.nonneg_reachableA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChannels.Ledger.nonneg_reachableA
