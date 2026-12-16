import PqGoose.Tx.Assemble
import PqChain.Tx.Channel
/-!
  # pqtx's `Coin.Plan` and `SpendTx`

  `SpendTx` makes one plan per coin with `Coin.Plan` and hands them to
  `Assemble`. The theorem here says that it returns what `PqChain.Tx.spendTx`
  returns, given two named hypotheses per coin: `TreeAssume`, what the coin's
  tree's `ScriptPubKey` returns, and `WitnesserSpec`, that the coin's
  `LeafSpend` witnesser returns what the Lean plan's witness producer
  returns. The second is not proved: Go's `LeafWitness` does not refuse an
  ECC leaf under a rule that disables ECC and has no stack room check, so it
  is not equal to `PqChain.Tx.leafWitness`. See the Goose section of
  README.md.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions]

/-- A Go `Coin` holds the outpoint, value and sequence of a Lean coin. Its
tree and witnesser are related by hypotheses. -/
def CoinRep (g : pqtx.Coin) (c : _root_.PqChain.Tx.Coin) : Prop :=
  OutPointRep g.PrevOut' c.prevout ∧ g.Value' = c.value.toBitVec ∧
    g.Sequence' = c.sequence.toBitVec

/-- The Go witnesser of a coin's plan. -/
noncomputable def coinWitnesser (rv : pqscript.Rule) (g : pqtx.Coin) : GoInterface :=
  interface.mkOk pqtx.LeafSpend.ty #(pqtx.LeafSpend.mk rv g.Tree' g.Leaf' g.Material')

/-- `c.Plan(r)` returns a plan that holds the Lean coin's plan, with the
coin's `LeafSpend` as its witnesser. -/
theorem wpCoinPlan (P : IProp GF) (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule)
    (g : pqtx.Coin) (c : _root_.PqChain.Tx.Coin) (hc : CoinRep g c)
    (H : TreeAssume GF P g.Tree' rv rule c.tree) :
    {{ P }}
      (App (Val (g @!! pqtx.Coin.ty @!! go!"Plan")) (Val #rv))
    {{ (p : pqtx.InputPlan), RET #p;
        ⌜p.Witnesser' = coinWitnesser rv g⌝ ∗ PlanRep p (c.plan rule) }} := by
  wp_start as HP
  wp_auto
  wp_apply (wpSpendPlan P rv g.Tree' rule c.tree H g.Leaf' g.PrevOut' g.Sequence' g.Value'
    g.Material') $$ [HP] as %p ⟨%hp, #Hp⟩
  · iexact HP
  try wp_auto
  iapply HΦ
  obtain ⟨h1, h2, h3⟩ := hp
  isplitr
  · ipureintro; exact h3
  iunfold PlanRep
  isplitr
  · ipureintro
    refine ⟨?_, ?_⟩
    · rw [h1]; exact hc.1
    · rw [h2]; exact hc.2.2
  · iExactEq Hp
    simp [hc.2.1, _root_.PqChain.Tx.Coin.plan, _root_.PqChain.Tx.spendPlan]

/-- `wpSpendTx` for witnessers that meet `WitnesserSpecOn` a property `P` of
the spends, when every spend of the coins' plans meets `P`. -/
theorem wpSpendTxOn (Errorf : ErrorfContract GF) (R : IProp GF) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (ver lkt : w32)
    (cs : GoSlice) (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin)
    (os : GoSlice) (gouts : List pqtx.TxOut) (louts : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil) (P : BtcLean.Script.SpendContext → Prop)
    (hP : ∀ (k : Nat) (tx : BtcLean.Tx), k < lcoins.length →
      tx.body.inputs.1.length = lcoins.length →
      P ⟨(lcoins.map (_root_.PqChain.Tx.Coin.plan rule)).map LeanScript.InputPlan.spent, k, tx⟩)
    (hC : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length), CoinRep gcoins[k] lcoins[k])
    (hT : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      TreeAssume GF iprop(□ R) gcoins[k].Tree' rv rule lcoins[k].tree)
    (hW : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpecOn GF R P (coinWitnesser rv gcoins[k]) (lcoins[k].plan rule).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ R ∗
        cs ↦*□ gcoins ∗ ⌜gcoins.length = lcoins.length⌝ ∗
        os ↦*□ gouts ∗ ⌜gouts.length = louts.length⌝ ∗
        ([∗list] p ∈ gouts.zip louts, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (App (Val #(functions pqtx.SpendTx [])) (Val #rv)) (Val #ver))
        (Val #lkt)) (Val #cs)) (Val #os))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ (lcoins.map (_root_.PqChain.Tx.Coin.plan rule)) louts tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #Hcs, %hcl, #Hos, %hol, #Hor⟩
  ihave %Hcsl := ownSlice_len $$ Hcs
  wp_auto
  wp_apply (wp_slice_make2 (V := pqtx.InputPlan) (t := pqtx.InputPlan.ty) cs.len)
    as %ps ⟨Hps, Hpsc⟩
  · ipureintro; exact Hcsl.2
  try wp_auto
  ihave %Hpsl := ownSlice_len $$ Hps
  simp only [List.length_replicate] at Hpsl
  have hpsl : sint.Z ps.len = sint.Z cs.len := by
    have h1 := Hpsl.1; have h2 := Hpsl.2; have h3 := Hcsl.2
    rw [show sint.nat cs.len = (sint.Z cs.len).toNat from rfl,
      show sint.nat ps.len = (sint.Z ps.len).toNat from rfl] at h1
    omega
  rename_i ikey_ptr
  irename : (ikey_ptr ↦ zero_val w64 : IProp GF) => Hkey
  set n := gcoins.length with hn
  have hnz : n = sint.nat cs.len := Hcsl.1
  rw [← hnz] at *
  ihave IH : iprop(∃ (iv : w64) (cv : pqtx.Coin) (kv : w64) (gps : List pqtx.InputPlan),
      "Hiv" ∷ i_ptr ↦ iv ∗ "Hcv" ∷ c_ptr ↦ cv ∗ "Hkv" ∷ ikey_ptr ↦ kv ∗
      "Hps" ∷ ps ↦* (gps ++ List.replicate (n - (sint.Z iv).toNat) (zero_val pqtx.InputPlan)) ∗
      "Hpr" ∷ ([∗list] p ∈ gps.zip ((lcoins.take (sint.Z iv).toNat).map
        (_root_.PqChain.Tx.Coin.plan rule)), PlanRep p.1 p.2) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z cs.len⌝ ∗
      "%Hg" ∷ ⌜gps.length = (sint.Z iv).toNat ∧
        ∀ j (h1 : j < gps.length) (h2 : j < gcoins.length),
          gps[j].Witnesser' = coinWitnesser rv gcoins[j]⌝) $$ [i c Hkey Hps]
  · iexists _, _, _, []
    iframe
    rw [show sint.Z (W64 0) = 0 from rfl]
    simp only [Int.toNat_zero, List.take_zero, List.map_nil, List.zip_nil_left, Nat.sub_zero,
      List.nil_append]
    iframe
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro
    exact ⟨⟨le_refl 0, Hcsl.2⟩, rfl, fun j h1 => by simp at h1⟩
  wp_for IH
  obtain ⟨hgl, hgw⟩ := Hg
  by_cases live : sint.Z iv < sint.Z cs.len
  · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z cs.len :=
      ⟨by word, by word⟩
    simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    set k := (sint.Z iv).toNat with hkdef
    have hk : k < n := by rw [Hcsl.1]; word
    have hkl : k < lcoins.length := by omega
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index cs (sint.Z iv) gcoins DFrac.discard gcoins[k]
      Hi.1 $$ [] as -
    · isplitr
      · iexact Hcs
      ipureintro; exact List.getElem?_eq_getElem hk
    try wp_auto
    rw [method_unfold]
    wp_auto
    wp_apply (wpCoinPlan iprop(□ R) rv rule gcoins[k] lcoins[k] (hC k hk hkl) (hT k hk hkl))
      $$ [] as %p ⟨%hpw, #Hp⟩
    · iexact HR
    try wp_auto
    rw [ite_eq_left ⟨Hi.1, by omega⟩]
    wp_apply (wp_store_slice_index (V := pqtx.InputPlan) (t := pqtx.InputPlan.ty) ps
      (sint.Z iv) _ _) $$ [Hps] as Hps
    · iframe; ipureintro; simp; omega
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, _, (gps ++ [p])
    iframe
    rw [hnext]
    have e1 : (gps ++ List.replicate (n - k) (zero_val pqtx.InputPlan)).set k p =
        (gps ++ [p]) ++ List.replicate (n - (k + 1)) (zero_val pqtx.InputPlan) := by
      have := _root_.PqGoose.Tx.set_append_replicate gps (zero_val pqtx.InputPlan) p n
        (by omega) (by omega)
      rw [hgl] at this
      exact this
    have e2 : (lcoins.take (k + 1)).map (_root_.PqChain.Tx.Coin.plan rule) =
        (lcoins.take k).map (_root_.PqChain.Tx.Coin.plan rule) ++
          [_root_.PqChain.Tx.Coin.plan rule lcoins[k]] := by
      rw [List.take_succ_eq_append_getElem hkl, List.map_append]
      rfl
    have e3 : (gps ++ [p]).zip ((lcoins.take k).map (_root_.PqChain.Tx.Coin.plan rule) ++
          [_root_.PqChain.Tx.Coin.plan rule lcoins[k]]) =
        gps.zip ((lcoins.take k).map (_root_.PqChain.Tx.Coin.plan rule)) ++
          [(p, _root_.PqChain.Tx.Coin.plan rule lcoins[k])] := by
      rw [List.zip_append (by simp; omega)]
      rfl
    rw [e1, e2, e3]
    iframe
    isplitr
    · iapply BigSepL.bigSepL_singleton.2
      iexact Hp
    isplitr
    · ipureintro; exact hbnd
    ipureintro
    refine ⟨by simp; omega, fun j h1 h2 => ?_⟩
    by_cases hjk : j < gps.length
    · rw [List.getElem_append_left hjk]
      exact hgw j hjk h2
    · have hj : j = gps.length := by simp at h1; omega
      subst hj
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      rw [hpw]
      have : gps.length = k := hgl
      simp only [this]
  simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
  have hend : (sint.Z iv).toNat = n := by rw [Hcsl.1]; word
  rw [hend] at hgl
  rw [hend, Nat.sub_self, List.take_of_length_le (by omega)]
  simp only [List.replicate_zero, List.append_nil]
  ipersist Hps
  wp_auto
  have hW' : ∀ k (h1 : k < gps.length) (h2 : k < (lcoins.map (_root_.PqChain.Tx.Coin.plan rule)).length),
      WitnesserSpecOn GF R P gps[k].Witnesser'
        (lcoins.map (_root_.PqChain.Tx.Coin.plan rule))[k].witness := by
    intro k h1 h2
    have h2' : k < lcoins.length := by simpa using h2
    have h3 : k < gcoins.length := by omega
    rw [hgw k h1 h3, List.getElem_map]
    exact hW k h3 h2'
  wp_apply (wpAssembleOn Errorf R ver lkt ps gps (lcoins.map (_root_.PqChain.Tx.Coin.plan rule))
    os gouts louts eNoIn eNoWit hNoIn hNoWit P
    (fun k tx h1 h2 => hP k tx (by simpa using h1) (by simpa using h2)) hW')
    $$ [Hpr] as %tp %err Hout
  · isplitl []; · iexact HeI
    isplitl []; · iexact HeW
    isplitl []; · iexact HR
    isplitl []; · iexact Hps
    isplitl []; · ipureintro; simp; omega
    isplitl [Hpr]; · iexact Hpr
    isplitr; · iexact Hos
    isplitr; · ipureintro; exact hol
    iexact Hor
  try wp_auto
  iapply HΦ
  iexact Hout

/-- `SpendTx(r, version, lockTime, coins, outputs)` returns what
`PqChain.Tx.spendTx`, which is `assemble` over the coins' plans, returns.
The hypotheses per coin: `CoinRep`, its fields; `TreeAssume`, what its tree's
`ScriptPubKey` returns; and `WitnesserSpec`, that its `LeafSpend` returns
what its Lean plan's witness producer returns. -/
theorem wpSpendTx (Errorf : ErrorfContract GF) (R : IProp GF) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (ver lkt : w32)
    (cs : GoSlice) (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin)
    (os : GoSlice) (gouts : List pqtx.TxOut) (louts : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hC : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length), CoinRep gcoins[k] lcoins[k])
    (hT : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      TreeAssume GF iprop(□ R) gcoins[k].Tree' rv rule lcoins[k].tree)
    (hW : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpec GF R (coinWitnesser rv gcoins[k]) (lcoins[k].plan rule).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ R ∗
        cs ↦*□ gcoins ∗ ⌜gcoins.length = lcoins.length⌝ ∗
        os ↦*□ gouts ∗ ⌜gouts.length = louts.length⌝ ∗
        ([∗list] p ∈ gouts.zip louts, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (App (Val #(functions pqtx.SpendTx [])) (Val #rv)) (Val #ver))
        (Val #lkt)) (Val #cs)) (Val #os))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ (lcoins.map (_root_.PqChain.Tx.Coin.plan rule)) louts tp err }} :=
  wpSpendTxOn Errorf R rv rule ver lkt cs gcoins lcoins os gouts louts eNoIn eNoWit hNoIn hNoWit
    (fun _ => True) (fun _ _ _ _ => trivial) hC hT
    (fun k h1 h2 => witnesserSpecOn_of (hW k h1 h2) _)

/-- `FundingOut(r, f, value)` returns the Lean funding output (FO6), given
`FundingTreeSpec`: that `f.Tree()` returns a tree holding `f.output`. -/
theorem wpFundingOut (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule)
    (fv : pqscript.FundingKeys) (f : _root_.PqChain.Script.FundingKeys)
    (R : IProp GF) (hF : FundingTreeSpec GF R fv rv rule f) (value : w64) :
    {{ (□ R : IProp GF) }}
      (App (App (App (Val #(functions pqtx.FundingOut [])) (Val #rv)) (Val #fv)) (Val #value))
    {{ (g : pqtx.TxOut), RET #g;
        TxOutRep g (_root_.PqChain.Tx.fundingOut rule f ⟨value⟩) }} := by
  wp_start as #HR
  wp_auto
  rw [method_unfold]
  wp_auto
  have htree := hF
  unfold FundingTreeSpec at htree
  wp_apply htree $$ [HR] as %tv ⟨%P, #HP, %hT⟩
  · iexact HR
  try wp_auto
  wp_apply (wpTxOutFor iprop(□ P) rv tv rule f.output hT value) $$ [] as %g #Hg
  · iexact HP
  try wp_auto
  iapply HΦ
  iExactEq Hg
  rfl

/-- `wpFundingTx` for witnessers that meet `WitnesserSpecOn` a property `P` of
the spends, when every spend of the coins' plans meets `P`. -/
theorem wpFundingTxOn (Errorf : ErrorfContract GF) (R : IProp GF) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (ver lkt : w32)
    (cs : GoSlice) (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin)
    (fv : pqscript.FundingKeys) (f : _root_.PqChain.Script.FundingKeys) (value : w64)
    (chs : GoSlice) (gch : List pqtx.TxOut) (lch : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil) (P : BtcLean.Script.SpendContext → Prop)
    (hP : ∀ (k : Nat) (tx : BtcLean.Tx), k < lcoins.length →
      tx.body.inputs.1.length = lcoins.length →
      P ⟨(lcoins.map (_root_.PqChain.Tx.Coin.plan rule)).map LeanScript.InputPlan.spent, k, tx⟩)
    (hC : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length), CoinRep gcoins[k] lcoins[k])
    (hT : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      TreeAssume GF iprop(□ R) gcoins[k].Tree' rv rule lcoins[k].tree)
    (hW : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpecOn GF R P (coinWitnesser rv gcoins[k]) (lcoins[k].plan rule).witness)
    (hF : FundingTreeSpec GF R fv rv rule f) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ R ∗
        cs ↦*□ gcoins ∗ ⌜gcoins.length = lcoins.length⌝ ∗
        chs ↦*□ gch ∗ ⌜gch.length = lch.length⌝ ∗
        ([∗list] p ∈ gch.zip lch, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (App (App (App (Val #(functions pqtx.FundingTx [])) (Val #rv))
        (Val #ver)) (Val #lkt)) (Val #cs)) (Val #fv)) (Val #value)) (Val #chs))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ (lcoins.map (_root_.PqChain.Tx.Coin.plan rule))
          (_root_.PqChain.Tx.fundingOut rule f ⟨value⟩ :: lch) tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #Hcs, %hcl, #Hch, %hchl, #Hchr⟩
  wp_auto
  wp_apply (wpFundingOut rv rule fv f R hF value) $$ [] as %g #Hg
  · iexact HR
  try wp_auto
  wp_apply wp_slice_literal (V := pqtx.TxOut) [g]
  isplitr
  · ipureintro; rfl
  iintro %lp ⟨Hl, Hlc⟩
  try wp_auto
  wp_apply (wp_slice_append (V := pqtx.TxOut) (t := pqtx.TxOut.ty) _ [g] chs gch DFrac.discard)
    $$ [Hl Hlc] as %os ⟨Hos, -, -⟩
  · isplitl [Hl]
    · iexact Hl
    isplitl [Hlc]
    · iexact Hlc
    · iexact Hch
  ipersist Hos
  try wp_auto
  wp_apply (wpSpendTxOn Errorf R rv rule ver lkt cs gcoins lcoins os (g :: gch)
    (_root_.PqChain.Tx.fundingOut rule f ⟨value⟩ :: lch) eNoIn eNoWit hNoIn hNoWit P hP hC hT hW)
    as %tp %err Hout
  · isplitl []; · iexact HeI
    isplitl []; · iexact HeW
    isplitl []; · iexact HR
    isplitl []; · iexact Hcs
    isplitl []; · ipureintro; exact hcl
    isplitl []; · iExactEq Hos; rfl
    isplitl []; · ipureintro; simp [hchl]
    rw [List.zip_cons_cons]
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iexact Hg
    · iexact Hchr
  try wp_auto
  iapply HΦ
  iexact Hout


/-- `FundingTx(r, version, lockTime, coins, f, value, change)` returns what
`PqChain.Tx.fundingTx` returns: `spendTx` with the funding output first and
then the change. The hypotheses are `wpSpendTx`'s and `FundingTreeSpec`. -/
theorem wpFundingTx (Errorf : ErrorfContract GF) (R : IProp GF) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (ver lkt : w32)
    (cs : GoSlice) (gcoins : List pqtx.Coin) (lcoins : List _root_.PqChain.Tx.Coin)
    (fv : pqscript.FundingKeys) (f : _root_.PqChain.Script.FundingKeys) (value : w64)
    (chs : GoSlice) (gch : List pqtx.TxOut) (lch : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hC : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length), CoinRep gcoins[k] lcoins[k])
    (hT : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      TreeAssume GF iprop(□ R) gcoins[k].Tree' rv rule lcoins[k].tree)
    (hW : ∀ k (h1 : k < gcoins.length) (h2 : k < lcoins.length),
      WitnesserSpec GF R (coinWitnesser rv gcoins[k]) (lcoins[k].plan rule).witness)
    (hF : FundingTreeSpec GF R fv rv rule f) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ R ∗
        cs ↦*□ gcoins ∗ ⌜gcoins.length = lcoins.length⌝ ∗
        chs ↦*□ gch ∗ ⌜gch.length = lch.length⌝ ∗
        ([∗list] p ∈ gch.zip lch, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (App (App (App (Val #(functions pqtx.FundingTx [])) (Val #rv))
        (Val #ver)) (Val #lkt)) (Val #cs)) (Val #fv)) (Val #value)) (Val #chs))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ (lcoins.map (_root_.PqChain.Tx.Coin.plan rule))
          (_root_.PqChain.Tx.fundingOut rule f ⟨value⟩ :: lch) tp err }} :=
  wpFundingTxOn Errorf R rv rule ver lkt cs gcoins lcoins fv f value chs gch lch eNoIn eNoWit
    hNoIn hNoWit (fun _ => True) (fun _ _ _ _ => trivial) hC hT
    (fun k h1 h2 => witnesserSpecOn_of (hW k h1 h2) _) hF

end

end PqGoose
end Perennial
