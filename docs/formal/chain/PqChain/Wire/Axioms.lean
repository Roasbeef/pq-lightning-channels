import PqChain.Wire.Tests
/-!
  # The axiom audit

  `lake build` accepts a proof that uses `sorry`, with a warning. This module
  prints the axioms of every codec instance, schema and theorem the README
  names, and `#guard_msgs` fails the build if a list changes, so a `sorry` or
  a new axiom anywhere under one of them stops `make chain`. Each list is a
  subset of `propext`, `Classical.choice` and `Quot.sound`, the three axioms
  of Lean's own logic. No proof here uses `bv_decide`, whose certificates
  btclean's own audit admits as extra axioms. Printing a codec instance or a
  schema covers its law fields and every proof they use.
-/

/-- info: 'PqChain.Wire.BigSize.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.BigSize.decode_encode

/-- info: 'PqChain.Wire.BigSize.decode_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.BigSize.decode_canonical

/-- info: 'PqChain.Wire.BigSize.encode_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.BigSize.encode_length

/-- info: 'PqChain.Wire.decodeBitVecBE_encodeBitVecBE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.decodeBitVecBE_encodeBitVecBE

/-- info: 'PqChain.Wire.decodeBitVecBE_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.decodeBitVecBE_canonical

/-- info: 'PqChain.Wire.decodeMany_encodeMany' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.decodeMany_encodeMany

/-- info: 'PqChain.Wire.decodeMany_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.decodeMany_canonical

/-- info: 'PqChain.Wire.instWholeCodecProd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instWholeCodecProd

/-- info: 'PqChain.Wire.instCodecVarBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instCodecVarBytes

/-- info: 'PqChain.Wire.instCodecTlvRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instCodecTlvRecord

/-- info: 'PqChain.Wire.instWholeCodecTlvStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instWholeCodecTlvStream

/-- info: 'PqChain.Wire.instCodecField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instCodecField

/-- info: 'PqChain.Wire.Schema.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.Schema.decode_encode

/-- info: 'PqChain.Wire.Schema.decode_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.Schema.decode_canonical

/-- info: 'PqChain.Wire.Schema.decode_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.Schema.decode_lenient

/-- info: 'PqChain.Wire.instCodecShrincsSig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instCodecShrincsSig

/-- info: 'PqChain.Wire.instTlvValueShrincsSig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instTlvValueShrincsSig

/-- info: 'PqChain.Wire.instTlvValueSigs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instTlvValueSigs

/-- info: 'PqChain.Wire.instTlvValueUnit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChain.Wire.instTlvValueUnit

/-- info: 'PqChain.Wire.instTlvValueHybridCloserSig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instTlvValueHybridCloserSig

/-- info: 'PqChain.Wire.instTlvValueHybridCloseeSig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.instTlvValueHybridCloseeSig

/-- info: 'PqChain.Wire.HybridCloserSig.encode_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.HybridCloserSig.encode_length

/-- info: 'PqChain.Wire.HybridCloseeSig.encode_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.HybridCloseeSig.encode_length

/-- info: 'PqChain.Wire.OpenChannelTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.OpenChannelTlvs.schema

/-- info: 'PqChain.Wire.FundingCreatedTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.FundingCreatedTlvs.schema

/-- info: 'PqChain.Wire.ChannelReadyTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.ChannelReadyTlvs.schema

/-- info: 'PqChain.Wire.CommitmentSignedTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSignedTlvs.schema

/-- info: 'PqChain.Wire.RevokeAndAckTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.RevokeAndAckTlvs.schema

/-- info: 'PqChain.Wire.ChannelReestablishTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.ChannelReestablishTlvs.schema

/-- info: 'PqChain.Wire.ShutdownTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.ShutdownTlvs.schema

/-- info: 'PqChain.Wire.ClosingCompleteTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.ClosingCompleteTlvs.schema

/-- info: 'PqChain.Wire.ClosingSigTlvs.schema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.ClosingSigTlvs.schema

/-- info: 'PqChain.Wire.CommitmentSigned.instWholeCodecCommitmentSigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.instWholeCodecCommitmentSigned

/-- info: 'PqChain.Wire.CommitmentSigned.encode_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.encode_length

/-- info: 'PqChain.Wire.CommitmentSigned.encode_length_eq_csLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.encode_length_eq_csLen

/-- info: 'PqChain.Wire.CommitmentSigned.csLen_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.csLen_zero

/-- info: 'PqChain.Wire.CommitmentSigned.csLen_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.csLen_one

/-- info: 'PqChain.Wire.CommitmentSigned.csLen_htlcs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.csLen_htlcs

/-- info: 'PqChain.Wire.CommitmentSigned.htlc_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.htlc_step

/-- info: 'PqChain.Wire.CommitmentSigned.htlc_capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.htlc_capacity

/-- info: 'PqChain.Wire.CommitmentSigned.csLen_stateless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.csLen_stateless

/-- info: 'PqChain.Wire.CommitmentSigned.stateless_capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.stateless_capacity

/-- info: 'PqChain.Wire.CommitmentSigned.csLen_sender_ptlcs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.csLen_sender_ptlcs

/-- info: 'PqChain.Wire.CommitmentSigned.sender_ptlc_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.sender_ptlc_step

/-- info: 'PqChain.Wire.CommitmentSigned.claim_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.claim_step

/-- info: 'PqChain.Wire.CommitmentSigned.sender_ptlc_capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PqChain.Wire.CommitmentSigned.sender_ptlc_capacity
