import PqGoose.Tx.Serialize
import PqChain.Script.Core
/-!
  # What pqtx's builders need from a `pqscript` tree

  The builders of `channel.go` and `witness.go` take a `pqscript.Tree` and
  read it only through its methods. This module states, as hypotheses, what
  each builder needs those methods to return, so that the builders' triples
  hold for any Go tree that meets them. `PqGoose/Tx/Join.lean` proves
  that the translated tree builders of `pqscript` produce trees that meet
  them.

  * `ScriptPubKeySpec`: `tree.ScriptPubKey(r)` returns a slice, held
    read-only, of `d.scriptPubKey rule`, the 34-byte output script of rule
    BL1 for the Lean output `d`.
  * `TreeAssume`: a Go tree holds a Lean output under a resource `P`, for
    now the `ScriptPubKey` fact alone.
  * `FundingTreeSpec`: `f.Tree()` on Go funding keys, given a persistent
    resource `R`, returns a tree that holds the Lean funding output
    `FundingKeys.output` under some persistent resource it also returns.

  `treeAssume_of_treeRep` in `PqGoose/Tx/Join.lean` gives `TreeAssume`
  for a tree under `TreeRep` and a rule under `RuleRep`, and
  `fundingTreeSpec_of` gives `FundingTreeSpec` for funding keys under
  `FundingKeysRep`. The builder theorems keep the two as hypotheses, and
  the `Rep` corollaries there discharge them.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `tv.ScriptPubKey(rv)` returns `spk`, held read-only, given `P`. -/
def ScriptPubKeySpec (P : IProp GF) (tv : pqscript.Tree) (rv : pqscript.Rule)
    (spk : List UInt8) : Prop :=
  {{ P }}
    (App (Val (tv @!! pqscript.Tree.ty @!! go!"ScriptPubKey")) (Val #rv))
  {{ (s : GoSlice), RET #s; s ↦*□ ofU8 spk }}

/-- A Go tree `tv` holds the Lean output `d` under the Go rule `rv`, which
stands for the Lean rule `rule`, given the persistent resource `P` that its
methods read. -/
structure TreeAssume (P : IProp GF) (tv : pqscript.Tree) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (d : LeanScript.Pq.Output) : Prop where
  /-- The output script is the Lean output's (rule BL1). -/
  scriptPubKey : ScriptPubKeySpec GF P tv rv (d.scriptPubKey rule)

/-- The Go funding keys `fv` hold the Lean funding keys `f`, given the
persistent resource `R`: `fv.Tree()` returns a tree that holds `f.output`
under the Go rule `rv`, given some persistent resource `P` that the call
also returns. -/
def FundingTreeSpec (R : IProp GF) (fv : pqscript.FundingKeys) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (f : _root_.PqChain.Script.FundingKeys) : Prop :=
  {{ □ R }}
    (App (Val (fv @!! pqscript.FundingKeys.ty @!! go!"Tree")) (Val #()))
  {{ (tv : pqscript.Tree), RET #tv;
      ∃ P : IProp GF, □ P ∗ ⌜TreeAssume GF iprop(□ P) tv rv rule f.output⌝ }}

end

end PqGoose
end Perennial
