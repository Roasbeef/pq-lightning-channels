import PqChannels.Ledger.Bounds
import PqChannels.Leaf.Record

/-!
# Axiom audit

The axioms each headline theorem depends on, as `#print axioms` reports them.
`#guard_msgs` fails the build if a report changes, so a `sorry` or a new axiom
anywhere under one of these theorems stops `make lean`. The only axioms are
the three of Lean's own logic: `propext`, `Quot.sound` and `Classical.choice`.
-/

/-- info: 'PqChannels.Leaf.no_leaf_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Leaf.no_leaf_reuse

/-- info: 'PqChannels.Leaf.leaf_used_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Leaf.leaf_used_once

/-- info: 'PqChannels.Leaf.sign_first_reuses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChannels.Leaf.sign_first_reuses

/-- info: 'PqChannels.Leaf.no_leaf_reuse_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Leaf.no_leaf_reuse_record

/-- info: 'PqChannels.Leaf.release_first_reuses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChannels.Leaf.release_first_reuses

/-- info: 'PqChannels.Ledger.exec_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.exec_trans

/-- info: 'PqChannels.Ledger.wf_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.wf_reachable

/-- info: 'PqChannels.Ledger.heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.heights

/-- info: 'PqChannels.Ledger.views_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.views_agree

/-- info: 'PqChannels.Ledger.no_settle_and_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.no_settle_and_fail

/-- info: 'PqChannels.Ledger.statuses_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.statuses_monotone

/-- info: 'PqChannels.Ledger.ended_is_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.ended_is_final

/-- info: 'PqChannels.Ledger.persist_discipline' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.persist_discipline

/-- info: 'PqChannels.Ledger.both_halves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.both_halves

/-- info: 'PqChannels.Ledger.ledger_no_leaf_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.ledger_no_leaf_reuse

/-- info: 'PqChannels.Ledger.conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.conservation

/-- info: 'PqChannels.Ledger.negative_balance_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChannels.Ledger.negative_balance_reachable


/-- info: 'PqChannels.Ledger.ReachableA.reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChannels.Ledger.ReachableA.reachable

/-- info: 'PqChannels.Ledger.balance_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.balance_snoc

/-- info: 'PqChannels.Ledger.nonneg_reachableA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.nonneg_reachableA

/-- info: 'PqChannels.Ledger.conserved_reachableA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChannels.Ledger.conserved_reachableA

/-- info: 'PqChannels.Ledger.refuses_negative' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChannels.Ledger.refuses_negative
