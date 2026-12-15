import PqGoose.Wire.Stream
import PqGoose.Wire.Encode
import PqGoose.Wire.Shutdown
import PqGoose.Wire.ChannelReady
import PqGoose.Wire.Values
import PqGoose.Wire.Lists
import PqGoose.Wire.RevokeAndAck
import PqGoose.Wire.OpenChannel
import PqGoose.Wire.FundingCreated
import PqGoose.Wire.ChannelReestablish
import PqGoose.Wire.ClosingComplete
import PqGoose.Wire.ClosingSig
import PqGoose.Wire.CommitmentSigned
import PqGoose.Script.Tree
import PqGoose.Script.Proof
import PqGoose.Script.Builders
import PqGoose.Tx.Serialize
import PqGoose.Tx.Spend
import PqGoose.Tx.SigHash
import PqGoose.Tx.Join
import PqGoose.Tx.Commit
import PqGoose.Ledger.Offer
import PqGoose.Ledger.New
import PqGoose.Ledger.Revoke
import Lean

/-!
  # Axiom audit for the Goose proofs

  Each Go triple of `PqGoose` and the pure lemmas that connect it to the
  PqChain and btclean definitions may use only the allowlist of the rest of
  this package: `propext`, `Classical.choice` and `Quot.sound`. A proof
  closed with `sorry` uses `sorryAx`, which is not on the list, so this
  module fails to build if any listed theorem is unfinished.

  Perennial's Go semantics, the generated type layouts and the packages'
  `Assumptions` classes, `encoding.binary.Assumptions` among them, are
  typeclass parameters of each theorem, and the
  contracts of `fmt.Errorf` (the `pqwire` decoders and
  `wpEncodeDecodeStream`) and `sha256.Sum256` (every theorem that hashes,
  `wpTxID` among them), and the leaf hash of `Tree.LeafHash` in
  `wpSubtree`, `wpRoot` and `wpSubtreePath`, are named hypotheses;
  `wpLeafHash` proves the last for the translated `LeafHash`. The ledger's triples also take
  `maps.Assumptions`, the class of Perennial's `maps` package, whose
  `maps.Clone` spec Perennial proves, and the steps of the whole ledger
  take `slices.Assumptions`, the class of Perennial's `slices` package,
  whose `Clone` and `ContainsFunc` specs Perennial proves. Their `ErrVars`
  premise stands for the package's error variables, which its unproved
  initialisation sets, and the digest encoding `enc` is a parameter of
  `LedgerRel`. None of them is an axiom, so each appears in the type of the
  theorem that uses it rather than here.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.PqGoose.wpReadBigSize,
      ``Perennial.PqGoose.wpReadRecord,
      ``Perennial.PqGoose.wpDecodeStream,
      ``Perennial.PqGoose.wpBigEndianAppendUint16,
      ``Perennial.PqGoose.wpBigEndianAppendUint32,
      ``Perennial.PqGoose.wpBigEndianAppendUint64,
      ``Perennial.PqGoose.wpLittleEndianAppendUint16,
      ``Perennial.PqGoose.wpLittleEndianAppendUint32,
      ``Perennial.PqGoose.wpLittleEndianAppendUint64,
      ``Perennial.PqGoose.bigSize_one,
      ``Perennial.PqGoose.bigSize_two,
      ``Perennial.PqGoose.bigSize_four,
      ``Perennial.PqGoose.bigSize_eight,
      ``Perennial.PqGoose.wpAppendBigSize,
      ``Perennial.PqGoose.wpAppendRecord,
      ``Perennial.PqGoose.wpEncodeStream,
      ``Perennial.PqGoose.wpEncodeDecodeStream,
      ``Perennial.PqGoose.wpTaggedHash,
      ``Perennial.PqGoose.wpTapBranchHash,
      ``Perennial.PqGoose.wpSubtree,
      ``Perennial.PqGoose.wpRootTreeRep,
      ``Perennial.PqGoose.wpScriptPubKeyTreeRep,
      ``Perennial.PqGoose.wpFundingKeysTreeRep,
      ``Perennial.PqGoose.wpPaymentKeysTreeRep,
      ``Perennial.PqGoose.wpToLocalTreeRep,
      ``Perennial.PqGoose.wpSecondLevelTreeRep,
      ``Perennial.PqGoose.wpToRemote,
      ``Perennial.PqGoose.toRemote_rep,
      ``Perennial.PqGoose.wpOfferedHtlcTreeRep,
      ``Perennial.PqGoose.wpReceivedHtlcTreeRep,
      ``Perennial.PqGoose.wpOfferedPtlcTreeRep,
      ``Perennial.PqGoose.wpReceivedPtlcTreeRep,
      ``PqGoose.Script.leafScript_fundingEcc,
      ``PqGoose.Script.leafScript_fundingHybrid,
      ``PqGoose.Script.leafScript_toRemoteEcc,
      ``PqGoose.Script.leafScript_toRemoteHybrid,
      ``PqGoose.Script.leafScript_delayEcc,
      ``PqGoose.Script.leafScript_delayHybrid,
      ``PqGoose.Script.leafScript_revokeEcc,
      ``PqGoose.Script.leafScript_revokeHybrid,
      ``PqGoose.Script.leafScript_timeoutEcc,
      ``PqGoose.Script.leafScript_timeoutHybrid,
      ``PqGoose.Script.leafScript_offeredSuccessEcc,
      ``PqGoose.Script.leafScript_offeredSuccessHybrid,
      ``PqGoose.Script.leafScript_receivedTimeoutEcc,
      ``PqGoose.Script.leafScript_receivedTimeoutHybrid,
      ``PqGoose.Script.leafScript_receivedSuccessEcc,
      ``PqGoose.Script.leafScript_receivedSuccessHybrid,
      ``PqGoose.Script.leafScript_claimEcc,
      ``PqGoose.Script.leafScript_claimHybrid,
      ``PqGoose.Script.funding_matches,
      ``PqGoose.Script.toRemote_matches,
      ``PqGoose.Script.toLocal_matches,
      ``PqGoose.Script.secondLevel_matches,
      ``PqGoose.Script.offeredHtlc_matches,
      ``PqGoose.Script.receivedHtlc_matches,
      ``PqGoose.Script.offeredPtlc_matches,
      ``PqGoose.Script.receivedPtlc_matches,
      ``PqGoose.Script.leafScript_small,
      ``PqGoose.Script.funding_small,
      ``PqGoose.Script.toRemote_small,
      ``PqGoose.Script.toLocal_small,
      ``PqGoose.Script.offeredHtlc_small,
      ``PqGoose.Script.receivedHtlc_small,
      ``PqGoose.Script.offeredPtlc_small,
      ``PqGoose.Script.receivedPtlc_small,
      ``Perennial.PqGoose.wpRoot,
      ``Perennial.PqGoose.bytesLe_iff,
      ``PqGoose.Script.rootRange_balanced,
      ``Perennial.PqGoose.compactSize_one,
      ``Perennial.PqGoose.compactSize_two,
      ``Perennial.PqGoose.compactSize_four,
      ``Perennial.PqGoose.compactSize_eight,
      ``Perennial.PqGoose.wpAppendCompactSize,
      ``Perennial.PqGoose.tapLeafTag,
      ``Perennial.PqGoose.wpTapLeafHash,
      ``Perennial.PqGoose.wpAppendPush,
      ``Perennial.PqGoose.and128,
      ``Perennial.PqGoose.wpScriptNum,
      ``Perennial.PqGoose.wpAppendNum,
      ``Perennial.PqGoose.wpAppendSizedHash,
      ``Perennial.PqGoose.tok_step,
      ``Perennial.PqGoose.wpLeafScript,
      ``PqGoose.Script.leafTokensFrom_append,
      ``PqGoose.Script.leafTokens_snoc,
      ``PqGoose.Script.encodeToken_push,
      ``PqGoose.Script.scriptNum_eq,
      ``Perennial.PqGoose.wpLeafVersion,
      ``Perennial.PqGoose.wpLeafHash,
      ``Perennial.PqGoose.leafHashOf_length,
      ``Perennial.PqGoose.wpRootLeaves,
      ``PqGoose.Script.pathRange_one,
      ``PqGoose.Script.pathRange_split,
      ``PqGoose.Script.pathRange_length_le,
      ``PqGoose.Script.pathRange_hash_length,
      ``PqGoose.Script.build_paths',
      ``PqGoose.Script.paths_balanced,
      ``Perennial.PqGoose.wpSubtreePath,
      ``Perennial.PqGoose.wpProof,
      ``Perennial.PqGoose.rootLeaves_balanced,
      ``Perennial.PqGoose.proofLeaves_balanced,
      ``Perennial.PqGoose.wpCovers,
      ``Perennial.PqGoose.wpSum,
      ``Perennial.PqGoose.wpLiveCount,
      ``Perennial.PqGoose.wpNextID,
      ``Perennial.PqGoose.wpSet,
      ``Perennial.PqGoose.wpWith,
      ``Perennial.PqGoose.wpOther,
      ``Perennial.PqGoose.wpApply,
      ``Perennial.PqGoose.wpPaid,
      ``Perennial.PqGoose.wpOut,
      ``Perennial.PqGoose.wpLocked,
      ``Perennial.PqGoose.wpOf,
      ``Perennial.PqGoose.wpInit,
      ``Perennial.PqGoose.balance_w64,
      ``Perennial.PqGoose.wpBalance,
      ``Perennial.PqGoose.fit_of_nonneg,
      ``Perennial.PqGoose.wpOfferOK,
      ``Perennial.PqGoose.wpOfferOK_valid,
      ``Perennial.PqGoose.TableRel.empty,
      ``Perennial.PqGoose.TableRel.add,
      ``Perennial.PqGoose.TableRel.with,
      ``Perennial.PqGoose.keys_sum,
      ``Perennial.PqGoose.sumFrom_lsum,
      ``Perennial.PqGoose.countP_lsum,
      ``Perennial.PqGoose.lsum_put,
      ``Perennial.PqGoose.offerOk_add,
      ``Perennial.PqGoose.valid_get,
      ``Perennial.PqGoose.fresh_of_okUpd,
      ``Perennial.PqGoose.remOk_of_valid,
      ``Perennial.PqGoose.wpRefuse,
      ``Perennial.PqGoose.wpViolate,
      ``Perennial.PqGoose.wpHolderUpdates,
      ``Perennial.PqGoose.wpAppendUpdate,
      ``Perennial.PqGoose.execA_add,
      ``Perennial.PqGoose.valid_of_holder,
      ``Perennial.PqGoose.nextId_lsum,
      ``Perennial.PqGoose.wpAdd,
      ``Perennial.PqGoose.status_get,
      ``Perennial.PqGoose.wpStatus,
      ``Perennial.PqGoose.ofNat_beq,
      ``Perennial.PqGoose.any_remPred,
      ``Perennial.PqGoose.wpRemovable,
      ``Perennial.PqGoose.wpRemove,
      ``Perennial.PqGoose.execA_remove,
      ``Perennial.PqGoose.wpFulfill,
      ``Perennial.PqGoose.wpFail,
      ``Perennial.PqGoose.execA_take,
      ``Perennial.PqGoose.execA_receiveUpdate,
      ``Perennial.PqGoose.okUpd_of_removable,
      ``Perennial.PqGoose.wpReceiveUpdate,
      ``Perennial.PqGoose.LimRel.of,
      ``Perennial.PqGoose.FundRel.of,
      ``Perennial.PqGoose.wpNew,
      ``Perennial.PqGoose.execA_receiveRevocation,
      ``Perennial.PqGoose.wpInFlight,
      ``Perennial.PqGoose.wpRestore,
      ``Perennial.PqGoose.wpPersisted,
      ``Perennial.PqGoose.wpReceiveRevocation,
      ``Perennial.PqGoose.wpLookup,
      ``Perennial.PqGoose.wpFixed,
      ``Perennial.PqGoose.wpRequired,
      ``Perennial.PqGoose.wpRequiredFixed,
      ``Perennial.PqGoose.wpIsKnown,
      ``Perennial.PqGoose.wpSameRecords,
      ``Perennial.PqGoose.wpCheckCanonical,
      ``Perennial.PqGoose.wpReadSet,
      ``Perennial.PqGoose.wpDecodeWith,
      ``Perennial.PqGoose.wpShutdownRecords,
      ``Perennial.PqGoose.wpShutdownEncode,
      ``Perennial.PqGoose.wpShutdownFromRecords,
      ``Perennial.PqGoose.wpDecodeShutdownTlvsBy,
      ``Perennial.PqGoose.wpDecodeShutdownTlvs,
      ``Perennial.PqGoose.wpDecodeShutdownTlvsLenient,
      ``Perennial.PqGoose.wpChannelReadyRecords,
      ``Perennial.PqGoose.wpChannelReadyEncode,
      ``Perennial.PqGoose.wpChannelReadyFromRecords,
      ``Perennial.PqGoose.wpChannelReadyDecodeBy,
      ``Perennial.PqGoose.wpDecodeChannelReadyTlvs,
      ``Perennial.PqGoose.wpDecodeChannelReadyTlvsLenient,
      ``Perennial.PqGoose.wpPswnEncode,
      ``Perennial.PqGoose.wpPswnEncodePtr,
      ``Perennial.PqGoose.wpPswnDecode,
      ``Perennial.PqGoose.wpP521KeysEncode,
      ``Perennial.PqGoose.wpP521KeysEncodePtr,
      ``Perennial.PqGoose.wpP521KeysDecode,
      ``Perennial.PqGoose.wpPqKeysEncode,
      ``Perennial.PqGoose.wpPqKeysEncodePtr,
      ``Perennial.PqGoose.wpPqKeysDecode,
      ``Perennial.PqGoose.wpEncodeFundingNonces,
      ``Perennial.PqGoose.wpDecodeFundingNonces,
      ``Perennial.PqGoose.wpDecodeFundingNoncesU8,
      ``Perennial.PqGoose.wpRevokeRecords,
      ``Perennial.PqGoose.wpRevokeEncode,
      ``Perennial.PqGoose.wpRevokeFromRecords,
      ``Perennial.PqGoose.wpRevokeDecodeBy,
      ``Perennial.PqGoose.wpDecodeRevokeAndAckTlvs,
      ``Perennial.PqGoose.wpDecodeRevokeAndAckTlvsLenient,
      ``Perennial.PqGoose.wpPswnDecodeU8,
      ``Perennial.PqGoose.wpP521KeysDecodeU8,
      ``Perennial.PqGoose.wpPqKeysDecodeU8,
      ``Perennial.PqGoose.wpOpenRecords,
      ``Perennial.PqGoose.wpOpenEncode,
      ``Perennial.PqGoose.wpOpenFromRecords,
      ``Perennial.PqGoose.wpOpenDecodeBy,
      ``Perennial.PqGoose.wpDecodeOpenChannelTlvs,
      ``Perennial.PqGoose.wpDecodeOpenChannelTlvsLenient,
      ``Perennial.PqGoose.wpValidShrincsLen,
      ``Perennial.PqGoose.wpNewShrincsSig,
      ``Perennial.PqGoose.wpFundRecords,
      ``Perennial.PqGoose.wpFundEncode,
      ``Perennial.PqGoose.wpFundFromRecords,
      ``Perennial.PqGoose.wpFundDecodeBy,
      ``Perennial.PqGoose.wpDecodeFundingCreatedTlvs,
      ``Perennial.PqGoose.wpDecodeFundingCreatedTlvsLenient,
      ``Perennial.PqGoose.wpReestRecords,
      ``Perennial.PqGoose.wpReestEncode,
      ``Perennial.PqGoose.wpReestFromRecords,
      ``Perennial.PqGoose.wpReestDecodeBy,
      ``Perennial.PqGoose.wpDecodeChannelReestablishTlvs,
      ``Perennial.PqGoose.wpDecodeChannelReestablishTlvsLenient,
      ``Perennial.PqGoose.wpAppendPswn,
      ``Perennial.PqGoose.wpHcEncode,
      ``Perennial.PqGoose.wpHcEncodePtr,
      ``Perennial.PqGoose.wpAppendHc,
      ``Perennial.PqGoose.wpOptPswn,
      ``Perennial.PqGoose.wpOptHc,
      ``Perennial.PqGoose.hc_decode,
      ``Perennial.PqGoose.wpCcRecords,
      ``Perennial.PqGoose.wpCcEncode,
      ``Perennial.PqGoose.wpCcFromRecords,
      ``Perennial.PqGoose.wpCcDecodeBy,
      ``Perennial.PqGoose.wpDecodeClosingCompleteTlvs,
      ``Perennial.PqGoose.wpDecodeClosingCompleteTlvsLenient,
      ``Perennial.PqGoose.wpAppendPs,
      ``Perennial.PqGoose.wpHceEncode,
      ``Perennial.PqGoose.wpHceEncodePtr,
      ``Perennial.PqGoose.wpAppendHce,
      ``Perennial.PqGoose.wpOptPs,
      ``Perennial.PqGoose.wpOptHce,
      ``Perennial.PqGoose.hce_decode,
      ``Perennial.PqGoose.wpCsRecords,
      ``Perennial.PqGoose.wpCsEncode,
      ``Perennial.PqGoose.wpCsFromRecords,
      ``Perennial.PqGoose.wpCsDecodeBy,
      ``Perennial.PqGoose.wpDecodeClosingSigTlvs,
      ``Perennial.PqGoose.wpDecodeClosingSigTlvsLenient,
      ``PqGoose.Wire.decode_eq_readSetL,
      ``PqGoose.Wire.decodeLenient_eq_readSetL,
      ``PqGoose.Wire.decodeBy_eq,
      ``PqGoose.Wire.lookup_fixed,
      ``PqGoose.Wire.lenient_step,
      ``PqGoose.Wire.lenient_skip,
      ``PqGoose.Wire.lenient_fail,
      ``PqGoose.Wire.lenient_done,
      ``PqGoose.Wire.records_eq_iff,
      ``Perennial.PqGoose.wpPreSigEncode,
      ``Perennial.PqGoose.wpDecodePreSig,
      ``Perennial.PqGoose.wpEncodePreSigs,
      ``Perennial.PqGoose.wpDecodePreSigs,
      ``Perennial.PqGoose.wpEncodeShrincsSigs,
      ``Perennial.PqGoose.wpDecodeShrincsSigs,
      ``Perennial.PqGoose.wpEncodeSigs,
      ``Perennial.PqGoose.wpDecodeSigs,
      ``Perennial.PqGoose.wpCheckShape,
      ``Perennial.PqGoose.wpCsigRecords,
      ``Perennial.PqGoose.wpCsigEncode,
      ``Perennial.PqGoose.wpCsigFromRecords,
      ``Perennial.PqGoose.wpCsigDecodeBy,
      ``Perennial.PqGoose.wpDecodeCommitmentSignedTlvs,
      ``Perennial.PqGoose.wpDecodeCommitmentSignedTlvsLenient,
      ``Perennial.PqGoose.wpCsMsgEncode,
      ``Perennial.PqGoose.wpDecodeCommitmentSigned,
      ``PqGoose.Wire.Csig.lookupList_eq,
      ``PqGoose.Wire.Csig.msg_encode,
      ``PqGoose.Wire.Csig.msg_decode_short,
      ``PqGoose.Wire.Csig.msg_decode,
      ``PqGoose.Wire.Sigs.decodeExact_of_decodeL,
      ``PqGoose.Wire.Sigs.encode_toList] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"

/-!
  ## pqtx

  The specs of package `pqtx` state their results through btclean's
  transaction codecs, and btclean's `Codec` instances carry their
  round-trip proofs. Those reach two more axioms,
  `BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5` and
  `BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5`, two
  `bv_decide` certificates in btclean's CompactSize codec that btclean's own
  audit admits. The second enters through the codec of `Tx`.
  `PqChain.Chain.Axioms` lists the same two for the same reason. No proof
  here uses `bv_decide`, and this package adds no axiom. The certificates
  are allowed for these theorems only.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound,
    `BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5,
    `BtcLean.CompactSize.encode_head._native.bv_decide.ax_1_5]
  for name in [
      ``Perennial.PqGoose.encode_u32,
      ``Perennial.PqGoose.encode_u64,
      ``Perennial.PqGoose.encodeElems_eq,
      ``Perennial.PqGoose.encode_countedList,
      ``Perennial.PqGoose.encode_script,
      ``Perennial.PqGoose.encode_outPoint,
      ``Perennial.PqGoose.encode_txOut,
      ``Perennial.PqGoose.encode_txIn,
      ``Perennial.PqGoose.encode_body,
      ``Perennial.PqGoose.encode_txIn_empty,
      ``Perennial.PqGoose.flatMap_take_succ_of,
      ``Perennial.PqGoose.flatMap_take_succ,
      ``Perennial.PqGoose.encode_segwit,
      ``Perennial.PqGoose.encode_witness,
      ``Perennial.PqGoose.wpTxAppendCompactSize,
      ``Perennial.PqGoose.wpAppendVarBytes,
      ``Perennial.PqGoose.wpAppendOutPoint,
      ``Perennial.PqGoose.wpAppendTxOut,
      ``Perennial.PqGoose.len_u64,
      ``Perennial.PqGoose.wpAppendBody,
      ``Perennial.PqGoose.wpSerializeNoWitness,
      ``Perennial.PqGoose.wpTxID,
      ``Perennial.PqGoose.wpSerialize,
      ``Perennial.PqGoose.wpSerializeSegwit,
      ``Perennial.PqGoose.wpWeightSegwit,
      ``Perennial.PqGoose.wpVSizeSegwit,
      ``Perennial.PqGoose.wpTxOutFor,
      ``Perennial.PqGoose.wpSpendPlan,
      ``Perennial.PqGoose.wpAssemble,
      ``Perennial.PqGoose.wpCoinPlan,
      ``Perennial.PqGoose.wpSpendTx,
      ``Perennial.PqGoose.wpFundingOut,
      ``Perennial.PqGoose.wpFundingTx,
      ``Perennial.PqGoose.sigHashPreimage_invalid,
      ``Perennial.PqGoose.sigHashPreimage_length,
      ``Perennial.PqGoose.sigHashPreimage_index,
      ``Perennial.PqGoose.sigHashPreimage_single,
      ``Perennial.PqGoose.sigHashPreimage_some,
      ``Perennial.PqGoose.preimage_layout,
      ``Perennial.PqGoose.inputHashes,
      ``Perennial.PqGoose.layout_length,
      ``Perennial.PqGoose.wpTxTaggedHash,
      ``Perennial.PqGoose.wpValidHashType,
      ``Perennial.PqGoose.wpSigHash,
      ``Perennial.PqGoose.treeAssume_of_treeRep,
      ``Perennial.PqGoose.fundingTreeSpec_of,
      ``Perennial.PqGoose.wpTxOutForRep,
      ``Perennial.PqGoose.wpSpendTxRep,
      ``Perennial.PqGoose.wpFundingTxRep,
      ``Perennial.PqGoose.wpLockTime,
      ``Perennial.PqGoose.wpSequence,
      ``Perennial.PqGoose.wpTrimmed,
      ``Perennial.PqGoose.wpAnchorValue] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
