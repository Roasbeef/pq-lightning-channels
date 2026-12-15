import PqGoose.Wire.Stream
import PqGoose.Wire.Encode
import PqGoose.Script.Tree
import PqGoose.Script.Proof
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
  contracts of `fmt.Errorf` and `sha256.Sum256`, and the leaf hash of
  `Tree.LeafHash` in `wpSubtree` and `wpRoot`, are named hypotheses;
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
      ``Perennial.PqGoose.wpReceiveRevocation] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
