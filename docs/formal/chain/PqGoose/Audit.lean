import PqGoose.Wire.Stream
import PqGoose.Script.Tree
import PqGoose.Ledger.Offer
import Lean

/-!
  # Axiom audit for the Goose proofs

  Each Go triple of `PqGoose` and the pure lemmas that connect it to the
  PqChain and btclean definitions may use only the allowlist of the rest of
  this package: `propext`, `Classical.choice` and `Quot.sound`. A proof
  closed with `sorry` uses `sorryAx`, which is not on the list, so this
  module fails to build if any listed theorem is unfinished.

  Perennial's Go semantics, the generated type layouts and the packages'
  `Assumptions` classes are typeclass parameters of each theorem, and the
  contracts of `fmt.Errorf` and `sha256.Sum256` and the leaf hash of
  `Tree.LeafHash` are named hypotheses. The ledger's triples also take
  `maps.Assumptions`, the class of Perennial's `maps` package, whose
  `maps.Clone` spec Perennial proves. None of them is an axiom, so each
  appears in the type of the theorem that uses it rather than here.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.PqGoose.wpReadBigSize,
      ``Perennial.PqGoose.wpReadRecord,
      ``Perennial.PqGoose.wpDecodeStream,
      ``Perennial.PqGoose.wpTaggedHash,
      ``Perennial.PqGoose.wpTapBranchHash,
      ``Perennial.PqGoose.wpSubtree,
      ``Perennial.PqGoose.wpRoot,
      ``Perennial.PqGoose.bytesLe_iff,
      ``PqGoose.Script.rootRange_balanced,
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
      ``Perennial.PqGoose.remOk_of_valid] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
