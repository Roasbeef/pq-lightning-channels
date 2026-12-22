import PqGoose.Tx.Spend
import PqGoose.Script.Builders
/-!
  # The tree hypotheses of the pqtx builders, discharged by `TreeRep`

  `TreeAssume` asks what a tree's `ScriptPubKey` returns, and
  `FundingTreeSpec` what `FundingKeys.Tree` returns. The `pqscript`
  proofs give both for a tree that is a PqChain output (`TreeRep`):
  `wpScriptPubKeyTreeRep` and `wpFundingKeysTreeRep`. This module joins
  them, and states the builder theorems with those hypotheses replaced by
  `TreeRep`, `RuleRep`, the key relations, the `Sum256Contract` and the size
  bounds that the `pqscript` proofs take.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions]
variable [pqtx.Assumptions]

/-- The resource a tree's `ScriptPubKey` reads: the two packages it
calls initialised, and the tree being the output `d`. -/
noncomputable def TreeRes (tv : pqscript.Tree) (d : LeanScript.Pq.Output) : IProp GF :=
  iprop(isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗ TreeRep tv d)

/-- **The join.** A tree that is the PqChain output `d` meets `TreeAssume`
for `d`, given `RuleRep`, the `Sum256Contract` and the size bounds of
`wpScriptPubKeyTreeRep`. -/
theorem treeAssume_of_treeRep (Sum : Sum256Contract GF) (tv : pqscript.Tree)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (d : LeanScript.Pq.Output) (hsmall : ∀ l ∈ d.leaves, l.script.length < 2 ^ 62)
    (hn : d.leaves.length < 2 ^ 62) :
    TreeAssume GF iprop(□ TreeRes tv d) tv rv rule d := by
  constructor
  unfold ScriptPubKeySpec
  wp_start_folded as #HP
  unfold TreeRes
  icases HP with ⟨#Hb, #He, #Ht⟩
  iapply wp_fupd
  wp_apply (wpScriptPubKeyTreeRep Sum tv rv rule hr d hsmall hn) $$ [] as %s Hs
  · iexact Ht
  ipersist Hs
  iapply HΦ
  iexact Hs

/-- The leaves of the funding output have scripts under 2^62 bytes. -/
theorem funding_sizes (f : _root_.PqChain.Script.FundingKeys) :
    (∀ l ∈ f.output.leaves, l.script.length < 2 ^ 62) ∧ f.output.leaves.length < 2 ^ 62 := by
  have h := _root_.PqChain.Script.FundingKeys.script_lengths f
  have hl : f.output.leaves = [f.ecc, f.hybrid] := rfl
  rw [hl]
  refine ⟨fun l hl => ?_, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hl
  rcases hl with rfl | rfl
  · rw [h.1]; decide
  · rw [h.2]; decide

/-- `FundingTreeSpec` holds of Go funding keys that hold PqChain's, given
the two packages `ScriptPubKey` calls initialised, by `wpFundingKeysTreeRep`
and the join. -/
theorem fundingTreeSpec_of (Sum : Sum256Contract GF) (fv : pqscript.FundingKeys)
    (f : _root_.PqChain.Script.FundingKeys) (hf : FundingKeysRep fv f) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) :
    FundingTreeSpec GF iprop(isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary)
      fv rv rule f := by
  unfold FundingTreeSpec
  wp_start_folded as #HR
  icases HR with ⟨#Hb, #He⟩
  wp_apply (wpFundingKeysTreeRep Sum fv f hf) as %tv #Ht
  iapply HΦ
  iexists (TreeRes tv f.output)
  isplitr
  · iunfold TreeRes
    isplitr
    · iexact Hb
    isplitr
    · iexact He
    · iexact Ht
  ipureintro
  exact treeAssume_of_treeRep Sum tv rv rule hr f.output (funding_sizes f).1 (funding_sizes f).2

/-- `TreeAssume` holds under a stronger resource. -/
theorem treeAssume_mono {P P' : IProp GF} {tv : pqscript.Tree} {rv : pqscript.Rule}
    {rule : BtcLean.Script.Pq.Rule} {d : LeanScript.Pq.Output}
    (H : TreeAssume GF P tv rv rule d) (h : P' ⊢ P) : TreeAssume GF P' tv rv rule d := by
  constructor
  have hs := H.scriptPubKey
  unfold ScriptPubKeySpec at hs ⊢
  wp_start_folded as HP
  wp_apply hs $$ [HP] as %s #Hs
  · iapply h; iexact HP
  iapply HΦ
  iexact Hs

/-- `WitnesserSpec` holds under a stronger persistent resource. -/
theorem witnesserSpec_mono {R R' : IProp GF} {w : GoInterface}
    {f : BtcLean.Script.SpendContext → Option (List (List UInt8))}
    (H : WitnesserSpec GF R w f) (h : (□ R' : IProp GF) ⊢ □ R) : WitnesserSpec GF R' w f := by
  obtain ⟨ii, hii, hs⟩ := H
  refine ⟨ii, hii, fun cv ctx => ?_⟩
  wp_start_folded as ⟨#HR, #Hc⟩
  wp_apply (hs cv ctx) $$ [] as %ws %err Hout
  · isplitl []
    · iapply h; iexact HR
    · iexact Hc
  iapply HΦ
  iexact Hout

/-- `WitnesserSpecOn` holds under a stronger persistent resource. -/
theorem witnesserSpecOn_mono {R R' : IProp GF} {P : BtcLean.Script.SpendContext → Prop}
    {w : GoInterface} {f : BtcLean.Script.SpendContext → Option (List (List UInt8))}
    (H : WitnesserSpecOn GF R P w f) (h : (□ R' : IProp GF) ⊢ □ R) :
    WitnesserSpecOn GF R' P w f := by
  obtain ⟨ii, hii, hs⟩ := H
  refine ⟨ii, hii, fun cv ctx hp => ?_⟩
  wp_start_folded as ⟨#HR, #Hc⟩
  wp_apply (hs cv ctx hp) $$ [] as %ws %err Hout
  · isplitl []
    · iapply h; iexact HR
    · iexact Hc
  iapply HΦ
  iexact Hout

/-- `FundingTreeSpec` holds under a stronger persistent resource. -/
theorem fundingTreeSpec_mono {R R' : IProp GF} {fv : pqscript.FundingKeys} {rv : pqscript.Rule}
    {rule : BtcLean.Script.Pq.Rule} {f : _root_.PqChain.Script.FundingKeys}
    (H : FundingTreeSpec GF R fv rv rule f) (h : (□ R' : IProp GF) ⊢ □ R) :
    FundingTreeSpec GF R' fv rv rule f := by
  unfold FundingTreeSpec at H ⊢
  wp_start_folded as #HR
  wp_apply H $$ [] as %tv Ht
  · iapply h; iexact HR
  iapply HΦ
  iexact Ht

/-- `TxOutFor(r, tree, value)` returns `txOut rule d value` for a tree that
is the PqChain output `d`. -/
theorem wpTxOutForRep (Sum : Sum256Contract GF) (rv : pqscript.Rule) (tv : pqscript.Tree)
    (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (d : LeanScript.Pq.Output)
    (hsmall : ∀ l ∈ d.leaves, l.script.length < 2 ^ 62) (hn : d.leaves.length < 2 ^ 62)
    (value : w64) :
    {{ (isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗ TreeRep tv d : IProp GF) }}
      (App (App (App (Val #(functions pqtx.TxOutFor [])) (Val #rv)) (Val #tv)) (Val #value))
    {{ (g : pqtx.TxOut), RET #g; TxOutRep g (_root_.PqChain.Tx.txOut rule d ⟨value⟩) }} := by
  wp_start_folded as #Ht
  wp_apply (wpTxOutFor iprop(□ TreeRes tv d) rv tv rule d
    (treeAssume_of_treeRep Sum tv rv rule hr d hsmall hn) value) $$ [] as %g #Hg
  · iunfold TreeRes
    isplitr
    · iassumption
    isplitr
    · iassumption
    · iexact Ht
  iapply HΦ
  iexact Hg

/-- The trees of the coins are the coins' PqChain outputs, with the two
packages `ScriptPubKey` calls initialised. -/
noncomputable def CoinTrees (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin) :
    IProp GF :=
  iprop(isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗
    [∗list] c ∈ gcoins.zip lcoins, TreeRep c.1.Tree' c.2.tree)

/-- One coin's tree resource, from the coins'. -/
theorem coinTrees_res (Rw : IProp GF) (gcoins : List pqtx.Coin)
    (lcoins : List _root_.PqChain.Tx.Coin) (k : Nat) (h1 : k < gcoins.length)
    (h2 : k < lcoins.length) :
    (□ (Rw ∗ CoinTrees gcoins lcoins) : IProp GF) ⊢ □ TreeRes gcoins[k].Tree' lcoins[k].tree := by
  unfold CoinTrees
  iintro #⟨-, Hb, He, Hl⟩
  have hz : (gcoins.zip lcoins)[k]? = some (gcoins[k], lcoins[k]) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2⟩
  ihave #Hk := BigSepL.bigSepL_lookup
    (Φ := fun _ c => TreeRep (GF := GF) c.1.Tree' c.2.tree) hz $$ Hl
  imodintro
  iunfold TreeRes
  isplitr
  · iexact Hb
  isplitr
  · iexact He
  · iexact Hk

/-- `wpSpendTxRep` for witnessers that meet `WitnesserSpecOn` a property
`P` of the spends, when every spend of the coins' plans meets `P`. -/
theorem wpSpendTxRepOn (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (ver lkt : w32)
    (cs : GoSlice) (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin)
    (os : GoSlice) (gouts : List pqtx.TxOut) (louts : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil) (P : BtcLean.Script.SpendContext → Prop)
    (hP : ∀ (k : Nat) (tx : BtcLean.Tx), k < lcoins.length →
      tx.body.inputs.1.length = lcoins.length →
      P ⟨(lcoins.map (_root_.PqChain.Tx.Coin.plan rule)).map LeanScript.InputPlan.spent, k, tx⟩)
    (hC : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length), CoinRep gcoins[k] lcoins[k])
    (hsize : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      (∀ l ∈ lcoins[k].tree.leaves, l.script.length < 2 ^ 62) ∧
        lcoins[k].tree.leaves.length < 2 ^ 62)
    (hW : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpecOn GF Rw P (coinWitnesser rv gcoins[k]) (lcoins[k].plan rule).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗ □ CoinTrees gcoins lcoins ∗
        cs ↦*□ gcoins ∗ ⌜gcoins.length = lcoins.length⌝ ∗
        os ↦*□ gouts ∗ ⌜gouts.length = louts.length⌝ ∗
        ([∗list] p ∈ gouts.zip louts, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (App (Val #(functions pqtx.SpendTx [])) (Val #rv)) (Val #ver))
        (Val #lkt)) (Val #cs)) (Val #os))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ (lcoins.map (_root_.PqChain.Tx.Coin.plan rule)) louts tp err }} := by
  have hT : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      TreeAssume GF iprop(□ (Rw ∗ CoinTrees gcoins lcoins)) gcoins[k].Tree' rv rule
        lcoins[k].tree := fun k h1 h2 =>
    treeAssume_mono (treeAssume_of_treeRep Sum _ rv rule hr _ (hsize k h1 h2).1 (hsize k h1 h2).2)
      (coinTrees_res Rw gcoins lcoins k h1 h2)
  have hW' : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpecOn GF iprop(Rw ∗ CoinTrees gcoins lcoins) P (coinWitnesser rv gcoins[k])
        (lcoins[k].plan rule).witness := fun k h1 h2 =>
    witnesserSpecOn_mono (hW k h1 h2) (by iintro #⟨H, -⟩; imodintro; iexact H)
  wp_start_folded as ⟨#HeI, #HeW, #HR, #HT, #Hcs, %hcl, #Hos, %hol, #Hor⟩
  wp_apply (wpSpendTxOn Errorf iprop(Rw ∗ CoinTrees gcoins lcoins) rv rule ver lkt cs gcoins
    lcoins os gouts louts eNoIn eNoWit hNoIn hNoWit P hP hC hT hW') $$ [] as %tp %err Hout
  · isplitl []; · iexact HeI
    isplitl []; · iexact HeW
    isplitl []
    · imodintro
      isplitr
      · iexact HR
      · iexact HT
    isplitl []; · iexact Hcs
    isplitl []; · ipureintro; exact hcl
    isplitl []; · iexact Hos
    isplitl []; · ipureintro; exact hol
    iexact Hor
  iapply HΦ
  iexact Hout

/-- `SpendTx` returns what `PqChain.Tx.spendTx` returns, with each coin's
tree given as its PqChain output (`CoinTrees`) in place of `TreeAssume`.
Each coin's witnesser stays a hypothesis (`WitnesserSpec`). -/
theorem wpSpendTxRep (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (ver lkt : w32)
    (cs : GoSlice) (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin)
    (os : GoSlice) (gouts : List pqtx.TxOut) (louts : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hC : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length), CoinRep gcoins[k] lcoins[k])
    (hsize : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      (∀ l ∈ lcoins[k].tree.leaves, l.script.length < 2 ^ 62) ∧
        lcoins[k].tree.leaves.length < 2 ^ 62)
    (hW : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpec GF Rw (coinWitnesser rv gcoins[k]) (lcoins[k].plan rule).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗ □ CoinTrees gcoins lcoins ∗
        cs ↦*□ gcoins ∗ ⌜gcoins.length = lcoins.length⌝ ∗
        os ↦*□ gouts ∗ ⌜gouts.length = louts.length⌝ ∗
        ([∗list] p ∈ gouts.zip louts, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (App (Val #(functions pqtx.SpendTx [])) (Val #rv)) (Val #ver))
        (Val #lkt)) (Val #cs)) (Val #os))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ (lcoins.map (_root_.PqChain.Tx.Coin.plan rule)) louts tp err }} :=
  wpSpendTxRepOn Errorf Sum Rw rv rule hr ver lkt cs gcoins lcoins os gouts louts eNoIn eNoWit
    hNoIn hNoWit (fun _ => True) (fun _ _ _ _ => trivial) hC hsize
    (fun k h1 h2 => witnesserSpecOn_of (hW k h1 h2) _)

/-- `wpFundingTxRep` for witnessers that meet `WitnesserSpecOn` a property
`P` of the spends, when every spend of the coins' plans meets `P`. -/
theorem wpFundingTxRepOn (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (ver lkt : w32)
    (cs : GoSlice) (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin)
    (fv : pqscript.FundingKeys) (f : _root_.PqChain.Script.FundingKeys)
    (hf : FundingKeysRep fv f) (value : w64)
    (chs : GoSlice) (gch : List pqtx.TxOut) (lch : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil) (P : BtcLean.Script.SpendContext → Prop)
    (hP : ∀ (k : Nat) (tx : BtcLean.Tx), k < lcoins.length →
      tx.body.inputs.1.length = lcoins.length →
      P ⟨(lcoins.map (_root_.PqChain.Tx.Coin.plan rule)).map LeanScript.InputPlan.spent, k, tx⟩)
    (hC : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length), CoinRep gcoins[k] lcoins[k])
    (hsize : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      (∀ l ∈ lcoins[k].tree.leaves, l.script.length < 2 ^ 62) ∧
        lcoins[k].tree.leaves.length < 2 ^ 62)
    (hW : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpecOn GF Rw P (coinWitnesser rv gcoins[k]) (lcoins[k].plan rule).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗ □ CoinTrees gcoins lcoins ∗
        cs ↦*□ gcoins ∗ ⌜gcoins.length = lcoins.length⌝ ∗
        chs ↦*□ gch ∗ ⌜gch.length = lch.length⌝ ∗
        ([∗list] p ∈ gch.zip lch, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (App (App (App (Val #(functions pqtx.FundingTx [])) (Val #rv))
        (Val #ver)) (Val #lkt)) (Val #cs)) (Val #fv)) (Val #value)) (Val #chs))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ (lcoins.map (_root_.PqChain.Tx.Coin.plan rule))
          (_root_.PqChain.Tx.fundingOut rule f ⟨value⟩ :: lch) tp err }} := by
  have hT : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      TreeAssume GF iprop(□ (Rw ∗ CoinTrees gcoins lcoins)) gcoins[k].Tree' rv rule
        lcoins[k].tree := fun k h1 h2 =>
    treeAssume_mono (treeAssume_of_treeRep Sum _ rv rule hr _ (hsize k h1 h2).1 (hsize k h1 h2).2)
      (coinTrees_res Rw gcoins lcoins k h1 h2)
  have hW' : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpecOn GF iprop(Rw ∗ CoinTrees gcoins lcoins) P (coinWitnesser rv gcoins[k])
        (lcoins[k].plan rule).witness := fun k h1 h2 =>
    witnesserSpecOn_mono (hW k h1 h2) (by iintro #⟨H, -⟩; imodintro; iexact H)
  have hF : FundingTreeSpec GF iprop(Rw ∗ CoinTrees gcoins lcoins) fv rv rule f :=
    fundingTreeSpec_mono (fundingTreeSpec_of Sum fv f hf rv rule hr)
      (by unfold CoinTrees; iintro #⟨-, Hb, He, -⟩; imodintro; isplitr
          · iexact Hb
          · iexact He)
  wp_start_folded as ⟨#HeI, #HeW, #HR, #HT, #Hcs, %hcl, #Hch, %hchl, #Hchr⟩
  wp_apply (wpFundingTxOn Errorf iprop(Rw ∗ CoinTrees gcoins lcoins) rv rule ver lkt cs gcoins
    lcoins fv f value chs gch lch eNoIn eNoWit hNoIn hNoWit P hP hC hT hW' hF)
    $$ [] as %tp %err Hout
  · isplitl []; · iexact HeI
    isplitl []; · iexact HeW
    isplitl []
    · imodintro
      isplitr
      · iexact HR
      · iexact HT
    isplitl []; · iexact Hcs
    isplitl []; · ipureintro; exact hcl
    isplitl []; · iexact Hch
    isplitl []; · ipureintro; exact hchl
    iexact Hchr
  iapply HΦ
  iexact Hout

/-- `FundingTx` returns what `PqChain.Tx.fundingTx` returns, with the coins'
trees given by `CoinTrees` and the funding keys by `FundingKeysRep`, in
place of `TreeAssume` and `FundingTreeSpec`. Each coin's witnesser stays a
hypothesis. -/
theorem wpFundingTxRep (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (ver lkt : w32)
    (cs : GoSlice) (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin)
    (fv : pqscript.FundingKeys) (f : _root_.PqChain.Script.FundingKeys)
    (hf : FundingKeysRep fv f) (value : w64)
    (chs : GoSlice) (gch : List pqtx.TxOut) (lch : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hC : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length), CoinRep gcoins[k] lcoins[k])
    (hsize : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      (∀ l ∈ lcoins[k].tree.leaves, l.script.length < 2 ^ 62) ∧
        lcoins[k].tree.leaves.length < 2 ^ 62)
    (hW : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpec GF Rw (coinWitnesser rv gcoins[k]) (lcoins[k].plan rule).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗ □ CoinTrees gcoins lcoins ∗
        cs ↦*□ gcoins ∗ ⌜gcoins.length = lcoins.length⌝ ∗
        chs ↦*□ gch ∗ ⌜gch.length = lch.length⌝ ∗
        ([∗list] p ∈ gch.zip lch, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (App (App (App (Val #(functions pqtx.FundingTx [])) (Val #rv))
        (Val #ver)) (Val #lkt)) (Val #cs)) (Val #fv)) (Val #value)) (Val #chs))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ (lcoins.map (_root_.PqChain.Tx.Coin.plan rule))
          (_root_.PqChain.Tx.fundingOut rule f ⟨value⟩ :: lch) tp err }} :=
  wpFundingTxRepOn Errorf Sum Rw rv rule hr ver lkt cs gcoins lcoins fv f hf value chs gch lch
    eNoIn eNoWit hNoIn hNoWit (fun _ => True) (fun _ _ _ _ => trivial) hC hsize
    (fun k h1 h2 => witnesserSpecOn_of (hW k h1 h2) _)

end

end PqGoose
end Perennial
