import PqGoose.Wire.Stream
import PqGoose.Script.Tree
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
  `Tree.LeafHash` are named hypotheses. None of them is an axiom, so each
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
      ``PqGoose.Script.rootRange_balanced] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
