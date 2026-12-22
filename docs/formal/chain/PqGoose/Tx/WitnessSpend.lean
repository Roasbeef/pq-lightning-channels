import PqGoose.Tx.WitnessLeaf
import PqGoose.Tx.Join
/-!
  # pqtx's `LeafSpend` against PqChain's `leafWitness`

  `leafSpend_witnesserSpecOn` proves that a Go `LeafSpend` over a tree
  whose leaves hold the requirement lists of a PqChain output meets
  `WitnesserSpecOn` the spends that meet `SpendOk`, against
  `PqChain.Tx.leafWitness` with the keyring's material. It joins
  `wpLeafWitness`, the Go loop against the pure walk `goLeafWitness`, with
  `leafWitness_eq_go`, the pure walk against PqChain's.

  `leafWitness_go` is the one-way refinement: when the Lean function
  returns a witness, the pure walk returns the same one, given `SatAgree`
  alone. Go also returns witnesses where the Lean function returns none: it
  does not refuse an ECC leaf when ECC is disabled, does not check the
  1,000-item stack bound, and does not verify the signatures its signer
  returns. `KeyringSound` and the ECC condition make the two equal
  (`leafWitness_eq_go`), and `leafSpend_witnesserSpecOn`, which takes them,
  is that equality for the Go code.

  `spendOk_plans` discharges `SpendOk` for the spends that `assemble` hands
  the witnessers of coin plans, so `wpSpendTxRepOn` and `wpFundingTxRepOn`
  with `P := SpendOk` take `coin_witnesserSpecOn` for each coin in place of
  a `WitnesserSpec` hypothesis.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-- Every spend `assemble` hands the witnesser of a coin plan meets
`SpendOk`: the index is in range of the transaction's inputs, and every
spent output pays a tree, whose script is 34 bytes. -/
theorem spendOk_plans (rule : BtcLean.Script.Pq.Rule) (lcoins : List _root_.PqChain.Tx.Coin)
    (k : Nat) (tx : BtcLean.Tx) (hk : k < lcoins.length)
    (htx : tx.body.inputs.1.length = lcoins.length) :
    SpendOk ⟨(lcoins.map (_root_.PqChain.Tx.Coin.plan rule)).map LeanScript.InputPlan.spent, k, tx⟩ := by
  refine ⟨by simp only; omega, fun o ho => ?_⟩
  simp only [List.map_map, List.mem_map, Function.comp_apply] at ho
  obtain ⟨c, -, rfl⟩ := ho
  simp only [_root_.PqChain.Tx.Coin.plan, _root_.PqChain.Tx.spendPlan,
    _root_.PqChain.Tx.txOut_scriptPubKey, _root_.PqChain.Tx.scriptPubKey_length]
  omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
variable [bytes.Assumptions]

/-- The persistent resource a `LeafSpend` reads: the signer's resource
`Rs`, the tree's leaves holding `rss`, the secrets, the three error values,
and the packages its callees use initialised. -/
noncomputable def LeafSpendRes (Rs : IProp GF) (tv : pqscript.Tree)
    (ks : List BtcLean.Script.Pq.LeafKind) (rss : List (List _root_.PqGoose.Script.Req))
    (mv : pqtx.Material) (pre : List (List UInt8)) (eNo eSig eU : GoInterface) : IProp GF :=
  iprop(□ Rs ∗ LeavesOf tv ks rss ∗ PreRep mv.Preimages' pre ∗
    globalAddr pqtx.ErrNoLeaf ↦□ eNo ∗ globalAddr pqtx.ErrSigHash ↦□ eSig ∗
    globalAddr pqtx.ErrUnsatisfied ↦□ eU ∗
    isPkgInit pkg_id.fmt ∗ isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary)

instance LeafSpendRes_persistent (Rs : IProp GF) (tv : pqscript.Tree)
    (ks : List BtcLean.Script.Pq.LeafKind) (rss : List (List _root_.PqGoose.Script.Req))
    (mv : pqtx.Material) (pre : List (List UInt8)) (eNo eSig eU : GoInterface) :
    Persistent (LeafSpendRes (GF := GF) Rs tv ks rss mv pre eNo eSig eU) := by
  unfold LeafSpendRes; infer_instance

/-- **The `LeafSpend` refinement.** `LeafSpend{r, tree, i, m}.Witness(ctx)`
returns what `PqChain.Tx.leafWitness` returns for leaf `i` with the
keyring's material, on every spend that meets `SpendOk`, for a tree whose
leaves hold requirement lists `rss` that `SatAgree` with the output, a
sound keyring the signer holds (`SignerSpec`, `KeyringSound`), and leaf `i`
not an ECC leaf under a rule that disables ECC. -/
theorem leafSpend_witnesserSpecOn (Sum : Sum256Contract GF) (Errorf : ErrorfContract GF)
    (hEq : ArrayEq32Contract (GF := GF))
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (tv : pqscript.Tree) (d : LeanScript.Pq.Output) (ks : List BtcLean.Script.Pq.LeafKind)
    (rss : List (List _root_.PqGoose.Script.Req)) (hm : _root_.PqGoose.Script.Matches rss ks d)
    (hagree : _root_.PqGoose.Wit.SatAgree rss d)
    (hsl : ∀ l ∈ d.leaves, l.script.length < 2 ^ 62) (hn : d.leaves.length < 2 ^ 56)
    (i : w64) (hi0 : 0 ≤ sint.Z i)
    (hecc : ∀ h : (sint.Z i).toNat < d.leaves.length,
      d.leaves[(sint.Z i).toNat].kind = .ecc → rule.eccDisabled = false)
    (mv : pqtx.Material) (Rs : IProp GF) (ring : _root_.PqChain.Tx.Keyring)
    (hsig : SignerSpec GF Rs mv.Signer' ring) (hsound : _root_.PqGoose.Wit.KeyringSound rule ring)
    (pre : List (List UInt8))
    (eNo eSig eU : GoInterface) (heNo : eNo ≠ interface.nil) (heSig : eSig ≠ interface.nil) :
    WitnesserSpecOn GF (LeafSpendRes Rs tv ks rss mv pre eNo eSig eU) SpendOk
      (interface.mkOk pqtx.LeafSpend.ty #(pqtx.LeafSpend.mk rv tv i mv))
      (_root_.PqChain.Tx.leafWitness rule d (sint.Z i).toNat (ring.material rule pre)) := by
  have hrsl : ∀ rs ∈ rss, rs.length < 2 ^ 61 := by
    intro rs hrs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrs
    have := hagree.room j hj (by rw [← hagree.length]; exact hj)
    omega
  refine ⟨_, rfl, fun cv ctx hok => ?_⟩
  have hf : (_root_.PqChain.Tx.leafWitness rule d (sint.Z i).toNat (ring.material rule pre)) =
      fun c => _root_.PqGoose.Wit.goLeafWitness rss rule d (sint.Z i).toNat ring pre c := by
    funext c
    exact _root_.PqGoose.Wit.leafWitness_eq_go hagree hsound hecc pre c
  rw [hf]
  wp_start as ⟨#HR, #Hc⟩
  iunfold LeafSpendRes at HR
  icases HR with ⟨#HRs, #Hl, #Hp, #HeNo, #HeS, #HeU, #Hfmt, #Hbytes, #Hbin⟩
  wp_auto
  wp_apply (wpLeafWitness Sum Errorf hEq rv rule hr tv d ks rss hm hsl hn hrsl i hi0 mv Rs ring
    hsig pre cv ctx hok eNo eSig eU heNo heSig) as %ws %err Hout
  · isplitr; · imodintro; iexact HRs
    isplitr; · iexact Hl
    isplitr; · iexact Hp
    isplitr; · iexact Hc
    isplitr; · iexact HeNo
    isplitr; · iexact HeS
    isplitr; · iexact HeU
    isplitr; · iexact Hfmt
    isplitr; · iexact Hbytes
    iexact Hbin
  iapply HΦ
  iexact Hout


/-- A coin's `LeafSpend` meets `WitnesserSpecOn SpendOk` against its Lean
plan's witness producer, for a Lean coin over the output `d`, through the
Go coin's leaf, with the keyring's material. The other hypotheses are
`leafSpend_witnesserSpecOn`'s. -/
theorem coin_witnesserSpecOn (Sum : Sum256Contract GF) (Errorf : ErrorfContract GF)
    (hEq : ArrayEq32Contract (GF := GF))
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (g : pqtx.Coin) (c : _root_.PqChain.Tx.Coin) (ks : List BtcLean.Script.Pq.LeafKind)
    (rss : List (List _root_.PqGoose.Script.Req)) (hm : _root_.PqGoose.Script.Matches rss ks c.tree)
    (hagree : _root_.PqGoose.Wit.SatAgree rss c.tree)
    (hsl : ∀ l ∈ c.tree.leaves, l.script.length < 2 ^ 62) (hn : c.tree.leaves.length < 2 ^ 56)
    (hi0 : 0 ≤ sint.Z g.Leaf') (hleaf : c.leaf = (sint.Z g.Leaf').toNat)
    (hecc : ∀ h : c.leaf < c.tree.leaves.length,
      c.tree.leaves[c.leaf].kind = .ecc → rule.eccDisabled = false)
    (Rs : IProp GF) (ring : _root_.PqChain.Tx.Keyring)
    (hsig : SignerSpec GF Rs g.Material'.Signer' ring)
    (hsound : _root_.PqGoose.Wit.KeyringSound rule ring)
    (pre : List (List UInt8)) (hmat : c.material = ring.material rule pre)
    (eNo eSig eU : GoInterface) (heNo : eNo ≠ interface.nil) (heSig : eSig ≠ interface.nil) :
    WitnesserSpecOn GF (LeafSpendRes Rs g.Tree' ks rss g.Material' pre eNo eSig eU) SpendOk
      (coinWitnesser rv g) (c.plan rule).witness := by
  have hw : (c.plan rule).witness =
      _root_.PqChain.Tx.leafWitness rule c.tree (sint.Z g.Leaf').toNat (ring.material rule pre) := by
    simp only [_root_.PqChain.Tx.Coin.plan, _root_.PqChain.Tx.spendPlan, hleaf, hmat]
  rw [hw]
  exact leafSpend_witnesserSpecOn Sum Errorf hEq rv rule hr g.Tree' c.tree ks rss hm hagree hsl hn
    g.Leaf' hi0 (by rw [← hleaf]; exact hecc) g.Material' Rs ring hsig hsound pre eNo eSig eU
    heNo heSig

end

end PqGoose
end Perennial
