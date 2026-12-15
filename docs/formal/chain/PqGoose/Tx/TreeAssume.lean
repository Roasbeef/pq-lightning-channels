import PqGoose.Tx.Serialize
/-!
  # What pqtx's builders need from a `pqscript` tree

  The builders of `channel.go` and `witness.go` take a `pqscript.Tree` and
  read it only through its methods. This module states, as hypotheses, what
  each builder needs those methods to return, so that the builders' triples
  hold for any Go tree that meets them. Whether the translated tree
  builders of `pqscript` produce trees that meet them is a separate
  question, not answered here.

  * `ScriptPubKeySpec`: `tree.ScriptPubKey(r)` returns a slice, held
    read-only, of `d.scriptPubKey rule`, the 34-byte output script of rule
    BL1 for the Lean output `d`.
  * `TreeAssume`: a Go tree holds a Lean output under a resource `P`, for
    now the `ScriptPubKey` fact alone.

  The facts the existing proofs already give: `wpRootLeaves` says `Root`
  returns `rootRange` of the leaves' TapLeaf hashes and `wpProof` that
  `Proof` returns the concatenated sibling hashes; `rootLeaves_balanced`
  and `proofLeaves_balanced` tie those to btclean's balanced tree. They do
  not yet tie a Go tree to a `PqChain.Script.Output`, so `ScriptPubKeySpec`
  stays a hypothesis here.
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

end

end PqGoose
end Perennial
