import PqChain.Tx.Tests

/-!
  # The axiom audit of the scripts and the transactions

  `lake build` accepts a proof that uses `sorry`, with a warning. This module
  prints the axioms of every theorem about a leaf, an output tree, a size or
  a transaction that the README names, and `#guard_msgs` fails the build if
  a list changes, so a `sorry` or a new axiom under one of them stops
  `make chain`. The checks of `PqChain.Script.Sizes`, `PqChain.Tx.Sizes`
  and `PqChain.Tx.Tests` are `#guard`s, which fail the build on their own.

  Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`,
  the three axioms of Lean's own logic, and one more that comes from
  btclean: `BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5`, a
  `bv_decide` certificate in btclean's CompactSize codec, which btclean's
  own audit admits. btclean's definition `BtcLean.Script.Pq.verifyOutput`
  depends on it, through the codecs of the transaction it reads, so every
  theorem here that mentions `verifyOutput` lists it. No proof in this
  package uses `bv_decide`, and this package adds no axiom.

  None of these theorems assumes that a signature cannot be forged or that
  a hash has no collision, and none says the channel is secure. The spend
  theorems take the tree's binding property as the hypothesis
  `Output.Binding`.
-/

/--
info: 'PqChain.Script.size_run_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.size_run_eq_ok_iff

/--
info: 'PqChain.Script.Frag.sizedHashVerify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.Frag.sizedHashVerify

/--
info: 'PqChain.Script.Tail.sizedHash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.Tail.sizedHash

/--
info: 'PqChain.Script.sigByHash_run_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.sigByHash_run_eq_ok_iff

/--
info: 'PqChain.Script.Frag.sigByHash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.Frag.sigByHash

/--
info: 'PqChain.Script.Leaf.eval_sigByHash_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.Leaf.eval_sigByHash_cons

/--
info: 'PqChain.Script.Leaf.eval_sizedHashVerify_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.Leaf.eval_sizedHashVerify_cons

/--
info: 'PqChain.Script.Leaf.eval_sizedHash_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.Leaf.eval_sizedHash_nil

/--
info: 'PqChain.Script.Leaf.eval_signed_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.Leaf.eval_signed_cons

/--
info: 'PqChain.Script.Leaf.eval_signed_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.Leaf.eval_signed_nil

/--
info: 'PqChain.Script.via_of_verifyOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.via_of_verifyOutput

/--
info: 'PqChain.Script.verifyOutput_of_via' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.verifyOutput_of_via

/--
info: 'PqChain.Script.PaymentKeys.ecc_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.PaymentKeys.ecc_script_length

/--
info: 'PqChain.Script.PaymentKeys.hybrid_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.PaymentKeys.hybrid_script_length

/--
info: 'PqChain.Script.PaymentKeys.spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.PaymentKeys.spend_iff

/--
info: 'PqChain.Script.PaymentKeys.disabled_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.PaymentKeys.disabled_spend_iff

/--
info: 'PqChain.Script.CommitKeys.timeoutEcc_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.timeoutEcc_script_length

/--
info: 'PqChain.Script.CommitKeys.timeoutHybrid_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.timeoutHybrid_script_length

/--
info: 'PqChain.Script.CommitKeys.offeredSuccessEcc_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredSuccessEcc_script_length

/--
info: 'PqChain.Script.CommitKeys.offeredSuccessHybrid_script_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredSuccessHybrid_script_length

/--
info: 'PqChain.Script.CommitKeys.receivedTimeoutEcc_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedTimeoutEcc_script_length

/--
info: 'PqChain.Script.CommitKeys.receivedTimeoutHybrid_script_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedTimeoutHybrid_script_length

/--
info: 'PqChain.Script.CommitKeys.receivedSuccessEcc_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedSuccessEcc_script_length

/--
info: 'PqChain.Script.CommitKeys.receivedSuccessHybrid_script_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedSuccessHybrid_script_length

/--
info: 'PqChain.Script.CommitKeys.claimEcc_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.claimEcc_script_length

/--
info: 'PqChain.Script.CommitKeys.claimHybrid_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.claimHybrid_script_length

/--
info: 'PqChain.Script.CommitKeys.revokeEcc_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.revokeEcc_script_length

/--
info: 'PqChain.Script.CommitKeys.revokeHybrid_script_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.revokeHybrid_script_length

/--
info: 'PqChain.Script.CommitKeys.timeoutEcc_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.timeoutEcc_eval

/--
info: 'PqChain.Script.CommitKeys.timeoutHybrid_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.timeoutHybrid_eval

/--
info: 'PqChain.Script.CommitKeys.offeredSuccessEcc_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredSuccessEcc_eval

/--
info: 'PqChain.Script.CommitKeys.offeredSuccessHybrid_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredSuccessHybrid_eval

/--
info: 'PqChain.Script.CommitKeys.receivedTimeoutEcc_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedTimeoutEcc_eval

/--
info: 'PqChain.Script.CommitKeys.receivedTimeoutHybrid_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedTimeoutHybrid_eval

/--
info: 'PqChain.Script.CommitKeys.receivedSuccessEcc_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedSuccessEcc_eval

/--
info: 'PqChain.Script.CommitKeys.receivedSuccessHybrid_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedSuccessHybrid_eval

/--
info: 'PqChain.Script.CommitKeys.claimEcc_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.claimEcc_eval

/--
info: 'PqChain.Script.CommitKeys.claimHybrid_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.claimHybrid_eval

/--
info: 'PqChain.Script.CommitKeys.revokeEcc_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.revokeEcc_eval

/--
info: 'PqChain.Script.CommitKeys.revokeHybrid_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.revokeHybrid_eval

/--
info: 'PqChain.Script.CommitKeys.timeoutEcc_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.timeoutEcc_spends

/--
info: 'PqChain.Script.CommitKeys.timeoutHybrid_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.timeoutHybrid_spends

/--
info: 'PqChain.Script.CommitKeys.offeredSuccessEcc_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredSuccessEcc_spends

/--
info: 'PqChain.Script.CommitKeys.offeredSuccessHybrid_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredSuccessHybrid_spends

/--
info: 'PqChain.Script.CommitKeys.receivedTimeoutEcc_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedTimeoutEcc_spends

/--
info: 'PqChain.Script.CommitKeys.receivedTimeoutHybrid_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedTimeoutHybrid_spends

/--
info: 'PqChain.Script.CommitKeys.receivedSuccessEcc_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedSuccessEcc_spends

/--
info: 'PqChain.Script.CommitKeys.receivedSuccessHybrid_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedSuccessHybrid_spends

/--
info: 'PqChain.Script.CommitKeys.claimEcc_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.claimEcc_spends

/--
info: 'PqChain.Script.CommitKeys.claimHybrid_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.claimHybrid_spends

/--
info: 'PqChain.Script.CommitKeys.revokeEcc_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.revokeEcc_spends

/--
info: 'PqChain.Script.CommitKeys.revokeHybrid_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.revokeHybrid_spends

/--
info: 'PqChain.Script.htlcTree_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.htlcTree_spend_iff

/--
info: 'PqChain.Script.pair_proofs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.pair_proofs

/--
info: 'PqChain.Script.quad_proofs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.quad_proofs

/--
info: 'PqChain.Script.htlcTree_proofs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.htlcTree_proofs

/--
info: 'PqChain.Script.FundingKeys.script_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.FundingKeys.script_lengths

/--
info: 'PqChain.Script.FundingKeys.output_proofs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.FundingKeys.output_proofs

/--
info: 'PqChain.Script.FundingKeys.spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.FundingKeys.spend_iff

/--
info: 'PqChain.Script.FundingKeys.disabled_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.FundingKeys.disabled_spend_iff

/--
info: 'PqChain.Script.FundingKeys.disabled_spend_agg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.FundingKeys.disabled_spend_agg

/--
info: 'PqChain.Script.FundingKeys.root_of_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.FundingKeys.root_of_hash

/--
info: 'PqChain.Script.CommitKeys.toLocalOutput_proofs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.toLocalOutput_proofs

/--
info: 'PqChain.Script.CommitKeys.toLocal_disabled_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.toLocal_disabled_spend_iff

/--
info: 'PqChain.Script.CommitKeys.offeredHtlc_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredHtlc_spend_iff

/--
info: 'PqChain.Script.CommitKeys.offeredHtlc_disabled_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredHtlc_disabled_spend_iff

/--
info: 'PqChain.Script.CommitKeys.receivedHtlc_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedHtlc_spend_iff

/--
info: 'PqChain.Script.CommitKeys.receivedHtlc_disabled_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedHtlc_disabled_spend_iff

/--
info: 'PqChain.Script.CommitKeys.offeredPtlc_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredPtlc_spend_iff

/--
info: 'PqChain.Script.CommitKeys.offeredPtlc_disabled_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredPtlc_disabled_spend_iff

/--
info: 'PqChain.Script.CommitKeys.receivedPtlc_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedPtlc_spend_iff

/--
info: 'PqChain.Script.CommitKeys.receivedPtlc_disabled_spend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedPtlc_disabled_spend_iff

/--
info: 'PqChain.Script.prefixLen_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.prefixLen_small

/--
info: 'PqChain.Script.prefixLen_medium' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.prefixLen_medium

/--
info: 'PqChain.Script.witnessSerializedSize_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.witnessSerializedSize_eq

/--
info: 'PqChain.Script.via_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.via_size

/--
info: 'PqChain.Tx.scriptPubKey_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Tx.scriptPubKey_length

/--
info: 'PqChain.Tx.leafWitness_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.leafWitness_accepted

/--
info: 'PqChain.Tx.verifyOutput_eq_of_body_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.verifyOutput_eq_of_body_eq

/--
info: 'PqChain.Tx.assemble_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.assemble_accepted

/--
info: 'PqChain.Tx.assemble_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Tx.assemble_body

/--
info: 'PqChain.Tx.spendTx_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.spendTx_accepted

/--
info: 'PqChain.Tx.Entry.tree_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Tx.Entry.tree_depth

/--
info: 'PqChain.Tx.Commitment.tx_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.Commitment.tx_accepted

/--
info: 'PqChain.Tx.Commitment.tx_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.Commitment.tx_fields

/--
info: 'PqChain.Tx.secondLevelTx_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.secondLevelTx_accepted

/--
info: 'PqChain.Tx.secondLevelTx_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.secondLevelTx_fields

/--
info: 'PqChain.Tx.ptlcClaimTx_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.ptlcClaimTx_accepted

/--
info: 'PqChain.Tx.ptlcClaimTx_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.ptlcClaimTx_fields

/--
info: 'PqChain.Tx.closingTx_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.closingTx_accepted

/--
info: 'PqChain.Tx.feeChild_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Tx.feeChild_accepted

/-! ## The `merkleroot` blocks and their core forms

The four blocks of `PqChain/Script/Trees.lean` with the theorems the
command generates for each, the word `sha256EqualVerify`, and the lemmas of
`PqChain/Script/Core.lean` that give each leaf and each tree in core
constructors and relate the six-leaf tree to the tree as rule HT1 writes
it. -/

/--
info: 'PqChain.Script.htlcTree_root_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.htlcTree_root_eq_spec

/--
info: 'PqChain.Script.htlcTree_mem_proofs_iff_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.htlcTree_mem_proofs_iff_spec

/--
info: 'LeanScript.Pq.Verify.sha256EqualVerify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanScript.Pq.Verify.sha256EqualVerify

/--
info: 'PqChain.Script.toRemote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.toRemote

/--
info: 'PqChain.Script.toRemote.spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.toRemote.spend

/--
info: 'PqChain.Script.toRemote.spend_eccDisabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.toRemote.spend_eccDisabled

/--
info: 'PqChain.Script.toRemote.spend_of_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.toRemote.spend_of_eval

/--
info: 'PqChain.Script.toRemote.witness_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.toRemote.witness_sound

/--
info: 'PqChain.Script.receivedHtlc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedHtlc

/--
info: 'PqChain.Script.receivedHtlc.spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedHtlc.spend

/--
info: 'PqChain.Script.receivedHtlc.spend_eccDisabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedHtlc.spend_eccDisabled

/--
info: 'PqChain.Script.receivedHtlc.spend_of_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedHtlc.spend_of_eval

/--
info: 'PqChain.Script.receivedHtlc.witness_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedHtlc.witness_sound

/--
info: 'PqChain.Script.offeredPtlc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.offeredPtlc

/--
info: 'PqChain.Script.offeredPtlc.spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.offeredPtlc.spend

/--
info: 'PqChain.Script.offeredPtlc.spend_eccDisabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.offeredPtlc.spend_eccDisabled

/--
info: 'PqChain.Script.offeredPtlc.spend_of_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.offeredPtlc.spend_of_eval

/--
info: 'PqChain.Script.offeredPtlc.witness_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.offeredPtlc.witness_sound

/--
info: 'PqChain.Script.receivedPtlc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedPtlc

/--
info: 'PqChain.Script.receivedPtlc.spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedPtlc.spend

/--
info: 'PqChain.Script.receivedPtlc.spend_eccDisabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedPtlc.spend_eccDisabled

/--
info: 'PqChain.Script.receivedPtlc.spend_of_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedPtlc.spend_of_eval

/--
info: 'PqChain.Script.receivedPtlc.witness_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms PqChain.Script.receivedPtlc.witness_sound

/--
info: 'PqChain.Script.FundingKeys.output_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.FundingKeys.output_eq_core

/--
info: 'PqChain.Script.PaymentKeys.output_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.PaymentKeys.output_eq_core

/--
info: 'PqChain.Script.PaymentKeys.ecc_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.PaymentKeys.ecc_eq_core

/--
info: 'PqChain.Script.PaymentKeys.hybrid_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.PaymentKeys.hybrid_eq_core

/--
info: 'PqChain.Script.CommitKeys.timeoutEcc_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.timeoutEcc_eq_core

/--
info: 'PqChain.Script.CommitKeys.timeoutHybrid_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.timeoutHybrid_eq_core

/--
info: 'PqChain.Script.CommitKeys.offeredSuccessEcc_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredSuccessEcc_eq_core

/--
info: 'PqChain.Script.CommitKeys.offeredSuccessHybrid_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredSuccessHybrid_eq_core

/--
info: 'PqChain.Script.CommitKeys.receivedTimeoutEcc_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedTimeoutEcc_eq_core

/--
info: 'PqChain.Script.CommitKeys.receivedTimeoutHybrid_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedTimeoutHybrid_eq_core

/--
info: 'PqChain.Script.CommitKeys.receivedSuccessEcc_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedSuccessEcc_eq_core

/--
info: 'PqChain.Script.CommitKeys.receivedSuccessHybrid_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedSuccessHybrid_eq_core

/--
info: 'PqChain.Script.CommitKeys.claimEcc_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.claimEcc_eq_core

/--
info: 'PqChain.Script.CommitKeys.claimHybrid_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.claimHybrid_eq_core

/--
info: 'PqChain.Script.CommitKeys.revokeEcc_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.revokeEcc_eq_core

/--
info: 'PqChain.Script.CommitKeys.revokeHybrid_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.revokeHybrid_eq_core

/--
info: 'PqChain.Script.CommitKeys.toLocal_delayEcc_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.toLocal_delayEcc_eq_core

/--
info: 'PqChain.Script.CommitKeys.toLocal_delayHybrid_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.toLocal_delayHybrid_eq_core

/--
info: 'PqChain.Script.CommitKeys.toLocalOutput_eq_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.toLocalOutput_eq_core

/--
info: 'PqChain.Script.CommitKeys.offeredHtlc_eq_htlcTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredHtlc_eq_htlcTree

/--
info: 'PqChain.Script.CommitKeys.offeredHtlcLeaf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredHtlcLeaf_eq

/--
info: 'PqChain.Script.CommitKeys.receivedHtlc_eq_htlcTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedHtlc_eq_htlcTree

/--
info: 'PqChain.Script.CommitKeys.receivedHtlcLeaf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedHtlcLeaf_eq

/--
info: 'PqChain.Script.CommitKeys.offeredPtlc_eq_htlcTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredPtlc_eq_htlcTree

/--
info: 'PqChain.Script.CommitKeys.offeredPtlcLeaf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.offeredPtlcLeaf_eq

/--
info: 'PqChain.Script.CommitKeys.receivedPtlc_eq_htlcTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedPtlc_eq_htlcTree

/--
info: 'PqChain.Script.CommitKeys.receivedPtlcLeaf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqChain.Script.CommitKeys.receivedPtlcLeaf_eq
