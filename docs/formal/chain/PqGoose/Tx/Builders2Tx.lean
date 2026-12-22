import PqGoose.Tx.Builders2
/-!
  # pqtx's second-level, claim, closing, sweep and fee-child builders

  `SecondLevelLeaf`, `SecondLevelTx`, `PtlcClaimTx`, `ClosingTx`,
  `ToLocalSweep`, `ToRemoteSweep` and `FeeChild` against the functions of
  `PqChain.Tx.Channel` of the same names. Each builder makes its trees with
  the `pqscript` builders, whose `TreeRep` theorems give the trees, and
  hands its plans to `Assemble`, whose triple `wpAssemble` gives the
  transaction. What stays a hypothesis is the witnesser of each leaf spend:
  `LeafSpendSpec`, that the Go `LeafSpend` over any tree that holds the
  Lean output returns what the Lean plan's witness producer returns.
-/

namespace Perennial
namespace PqGoose
namespace Builders2

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-! ## Sizes of the channel's trees -/

section
open _root_.PqGoose.Script

/-- The leaves of a tree the Go lists match number as the kinds. -/
theorem matches_leaves_length {rss : List (List Req)} {ks} {d : LeanScript.Pq.Output}
    (hm : Matches rss ks d) : d.leaves.length = ks.length := by
  rw [hm.2.1, List.length_map]

/-- The size bounds `treeAssume_of_treeRep` takes, for an output. -/
def TreeSmall (d : LeanScript.Pq.Output) : Prop :=
  (∀ l ∈ d.leaves, l.script.length < 2 ^ 62) ∧ d.leaves.length < 2 ^ 62

theorem entryTree_small (k : _root_.PqChain.Script.CommitKeys) (e : _root_.PqChain.Tx.Entry) :
    TreeSmall (e.tree k) := by
  rcases e with ⟨off, lock, amt, exp⟩
  cases off <;> cases lock with
  | hash h =>
    simp only [_root_.PqChain.Tx.Entry.tree]
    first
    | exact ⟨receivedHtlc_small k h exp,
        by rw [matches_leaves_length (receivedHtlc_matches k h exp)]; decide⟩
    | exact ⟨offeredHtlc_small k h,
        by rw [matches_leaves_length (offeredHtlc_matches k h)]; decide⟩
  | point =>
    simp only [_root_.PqChain.Tx.Entry.tree]
    first
    | exact ⟨receivedPtlc_small k exp,
        by rw [matches_leaves_length (receivedPtlc_matches k exp)]; decide⟩
    | exact ⟨offeredPtlc_small k,
        by rw [matches_leaves_length (offeredPtlc_matches k)]; decide⟩

theorem offeredPtlc_small' (k : _root_.PqChain.Script.CommitKeys) : TreeSmall k.offeredPtlc :=
  ⟨offeredPtlc_small k, by rw [matches_leaves_length (offeredPtlc_matches k)]; decide⟩

theorem toLocal_small' (k : _root_.PqChain.Script.CommitKeys) : TreeSmall k.toLocalOutput :=
  ⟨toLocal_small k, by rw [matches_leaves_length (toLocal_matches k)]; decide⟩

theorem secondLevel_small' (k : _root_.PqChain.Script.CommitKeys) : TreeSmall k.secondLevel :=
  toLocal_small' k

theorem toRemote_small' (p : _root_.PqChain.Script.PaymentKeys) : TreeSmall p.output :=
  ⟨toRemote_small p, by rw [matches_leaves_length (toRemote_matches p)]; decide⟩

theorem funding_small' (f : _root_.PqChain.Script.FundingKeys) : TreeSmall f.output :=
  ⟨funding_small f, by rw [matches_leaves_length (funding_matches f)]; decide⟩

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions]
variable [pqtx.Assumptions]

/-- What a builder returns against a Lean builder's result `r`: on `some t`
the nil error and a pointer that holds `t`, on `none` a non-nil error. -/
noncomputable def BuildOut (r : Option BtcLean.Tx) (tp : Loc) (err : GoInterface) : IProp GF :=
  match r with
  | some t => iprop(⌜err = interface.nil⌝ ∗ TxRep tp t)
  | none => iprop(⌜err ≠ interface.nil⌝)

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem assembleOut_eq (v l : UInt32) (ps : List LeanScript.InputPlan) (os : List BtcLean.TxOut)
    (tp : Loc) (err : GoInterface) :
    AssembleOut (GF := GF) v l ps os tp err = BuildOut (LeanScript.assemble v l ps os) tp err :=
  rfl

variable (GF) in
/-- The witnesser of a leaf spend holds the Lean witness producer `f`: for
every Go tree that is the Lean output `d`, the `LeafSpend` of the rule, the
tree, the leaf index and the material is a witnesser that holds `f`, given
the persistent resource `Rw` and the tree's. This is the hypothesis each
leaf spend of these builders takes; it is not proved here. -/
def LeafSpendSpec (Rw : IProp GF) (rv : pqscript.Rule) (d : LeanScript.Pq.Output) (i : w64)
    (m : pqtx.Material) (f : BtcLean.Script.SpendContext → Option (List (List UInt8))) : Prop :=
  ∀ tv : pqscript.Tree,
    WitnesserSpec GF iprop(Rw ∗ TreeRes tv d)
      (interface.mkOk pqtx.LeafSpend.ty #(pqtx.LeafSpend.mk rv tv i m)) f

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
/-- `SecondLevelLeaf(e, hybrid)` returns `secondLevelLeaf` (HT6). -/
theorem wpSecondLevelLeaf (g : pqtx.Entry) (e : _root_.PqChain.Tx.Entry)
    (ho : g.Offered' = e.offered) (hybrid : Bool) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions pqtx.SecondLevelLeaf [])) (Val #g)) (Val #hybrid))
    {{ RET #(W64 (_root_.PqChain.Tx.secondLevelLeaf e hybrid)); True }} := by
  wp_start as -
  rcases e with ⟨off, lock, amt, exp⟩
  cases off <;> cases hybrid <;>
    (repeat (first | rw [ho] | wp_auto)) <;>
    simp only [_root_.PqChain.Tx.secondLevelLeaf, Nat.cast_one, Nat.cast_ofNat] <;>
    iapply HΦ <;> itrivial

/-- `SpendPlan(r, tree, i, prevOut, sequence, value, m)` over a tree that is
the PqChain output `d` returns a plan that holds the Lean plan of `d` for
any leaf index, with the `LeafSpend` of its arguments as its witnesser. -/
theorem wpSpendPlanRep (Sum : Sum256Contract GF) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (tv : pqscript.Tree)
    (d : LeanScript.Pq.Output) (hs : TreeSmall d) (i : w64) (prevOut : pqtx.OutPoint)
    (o : BtcLean.OutPoint) (ho : OutPointRep prevOut o) (sequence : w32) (value : w64)
    (m : pqtx.Material) (j : Nat) (lm : _root_.PqChain.Tx.Mat) :
    {{ (isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗ TreeRep tv d : IProp GF) }}
      (App (App (App (App (App (App (App (Val #(functions pqtx.SpendPlan [])) (Val #rv)) (Val #tv))
        (Val #i)) (Val #prevOut)) (Val #sequence)) (Val #value)) (Val #m))
    {{ (p : pqtx.InputPlan), RET #p;
        ⌜p.Witnesser' = interface.mkOk pqtx.LeafSpend.ty #(pqtx.LeafSpend.mk rv tv i m)⌝ ∗
        PlanRep p (_root_.PqChain.Tx.spendPlan rule d j o ⟨sequence⟩ ⟨value⟩ lm) }} := by
  wp_start_folded as #Ht
  wp_apply (wpSpendPlan iprop(□ TreeRes tv d) rv tv rule d
    (treeAssume_of_treeRep Sum tv rv rule hr d hs.1 hs.2) i prevOut sequence value m) $$ []
    as %p ⟨%hp, #Hp⟩
  · iunfold TreeRes
    isplitr
    · iassumption
    isplitr
    · iassumption
    · iexact Ht
  obtain ⟨h1, h2, h3⟩ := hp
  iapply HΦ
  isplitr
  · ipureintro; exact h3
  iunfold PlanRep
  isplitr
  · ipureintro
    exact ⟨h1 ▸ ho, h2⟩
  · iExactEq Hp
    rfl

/-- `Assemble` over one plan: it returns what btclean's `assemble` returns,
given that the plan holds the Lean plan and its witnesser the Lean plan's
witness producer. -/
theorem wpAssemble1 (Errorf : ErrorfContract GF) (R : IProp GF) (ver lkt : w32) (ps : GoSlice)
    (p : pqtx.InputPlan) (lp : LeanScript.InputPlan)
    (hW : WitnesserSpec GF R p.Witnesser' lp.witness)
    (os : GoSlice) (gouts : List pqtx.TxOut) (louts : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ R ∗
        ps ↦*□ [p] ∗ PlanRep p lp ∗
        os ↦*□ gouts ∗ ⌜gouts.length = louts.length⌝ ∗
        ([∗list] q ∈ gouts.zip louts, TxOutRep q.1 q.2) : IProp GF) }}
      (App (App (App (App (Val #(functions pqtx.Assemble [])) (Val #ver)) (Val #lkt))
        (Val #ps)) (Val #os))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        BuildOut (LeanScript.assemble ⟨ver⟩ ⟨lkt⟩ [lp] louts) tp err }} := by
  wp_start_folded as ⟨#HeI, #HeW, #HR, #Hps, #Hp, #Hos, %hol, #Hor⟩
  have hW' : ∀ j (h1 : j < [p].length) (h2 : j < [lp].length),
      WitnesserSpec GF R [p][j].Witnesser' [lp][j].witness := by
    intro j h1 h2
    simp only [List.length_singleton, Nat.lt_one_iff] at h1
    subst h1
    exact hW
  wp_apply (wpAssemble Errorf R ver lkt ps [p] [lp] os gouts louts eNoIn eNoWit hNoIn hNoWit hW')
    $$ [] as %tp %err Hout
  · isplitl []; · iexact HeI
    isplitl []; · iexact HeW
    isplitl []; · iexact HR
    isplitl []; · iexact Hps
    isplitl []; · ipureintro; rfl
    isplitl []
    · rw [List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hp
    isplitl []; · iexact Hos
    isplitl []; · ipureintro; exact hol
    iexact Hor
  iapply HΦ
  iExactEq Hout
  exact assembleOut_eq _ _ _ _ _ _

/-- `SecondLevelTx(r, k, e, prevOut, hybrid, m)` returns what
`PqChain.Tx.secondLevelTx` returns (HT4, HT5, PT11), given `LeafSpendSpec`
for the leaf it spends. -/
theorem wpSecondLevelTx (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (kv : pqscript.CommitKeys) (k : _root_.PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k)
    (g : pqtx.Entry) (e : _root_.PqChain.Tx.Entry)
    (prevOut : pqtx.OutPoint) (o : BtcLean.OutPoint) (ho : OutPointRep prevOut o)
    (hybrid : Bool) (m : pqtx.Material) (lm : _root_.PqChain.Tx.Mat)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hW : LeafSpendSpec GF Rw rv (e.tree k) (W64 (_root_.PqChain.Tx.secondLevelLeaf e hybrid)) m
      (_root_.PqChain.Tx.spendPlan rule (e.tree k) (_root_.PqChain.Tx.secondLevelLeaf e hybrid)
        o 0 e.amount lm).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗
        isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗ EntryRep g e : IProp GF) }}
      (App (App (App (App (App (App (Val #(functions pqtx.SecondLevelTx [])) (Val #rv)) (Val #kv))
        (Val #g)) (Val #prevOut)) (Val #hybrid)) (Val #m))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        BuildOut (_root_.PqChain.Tx.secondLevelTx rule k e o hybrid lm) tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #Hb, #Hbin, #He⟩
  ihave %hf := entryRep_fields g e $$ He
  obtain ⟨hoff, hamt, hx⟩ := hf
  wp_auto
  rw [hoff]
  have hsm := entryTree_small k e
  cases hoe : e.offered
  case' false =>
    wp_auto
    have hl : (⟨W32 0⟩ : UInt32) =
        (if e.offered then UInt32.ofNat e.expiry.1 else 0) := by
      rw [hoe]; rfl
  case' true =>
    wp_auto
    rw [method_unfold]
    wp_auto
    rw [method_unfold]
    wp_auto
    have hl : (⟨g.Expiry'.n'⟩ : UInt32) =
        (if e.offered then UInt32.ofNat e.expiry.1 else 0) := by
      rw [hoe]
      apply UInt32.toNat_inj.mp
      simp [← hx]
  all_goals
    rw [method_unfold]
    wp_auto
    wp_apply (wpEntryTree kv k hk g e) $$ [] as %tv #Htv
    · iexact He
    try wp_auto
    wp_apply (wpSecondLevelLeaf g e hoff hybrid)
    try wp_auto
    wp_apply (wpSpendPlan iprop(□ TreeRes tv (e.tree k)) rv tv rule (e.tree k)
      (treeAssume_of_treeRep Sum tv rv rule hr (e.tree k) hsm.1 hsm.2)
      (W64 (_root_.PqChain.Tx.secondLevelLeaf e hybrid)) prevOut (W32 0)
      g.Amount' m) $$ [] as %p ⟨%hp, #Hp⟩
    · imodintro
      iunfold TreeRes
      isplitr
      · iexact Hb
      isplitr
      · iexact Hbin
      · iexact Htv
    try wp_auto
    wp_apply wp_slice_literal (V := pqtx.InputPlan) [p]
    isplitr
    · ipureintro; rfl
    iintro %ps ⟨Hps, -⟩
    imod ownSlice_persist $$ Hps with #Hps
    try wp_auto
    rw [method_unfold]
    wp_auto
    wp_apply (wpSecondLevelTreeRep kv k hk) as %tv2 #Htv2
    try wp_auto
    have hs2 := secondLevel_small' k
    wp_apply (wpTxOutForRep Sum rv tv2 rule hr k.secondLevel hs2.1 hs2.2 g.Amount') $$ []
      as %go #Hgo
    · iexact Htv2
    try wp_auto
    wp_apply wp_slice_literal (V := pqtx.TxOut) [go]
    isplitr
    · ipureintro; rfl
    iintro %os ⟨Hos, -⟩
    imod ownSlice_persist $$ Hos with #Hos
    try wp_auto
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hW' : ∀ j (h1 : j < [p].length) (h2 : j < [_root_.PqChain.Tx.spendPlan rule (e.tree k)
        (_root_.PqChain.Tx.secondLevelLeaf e hybrid) o 0 e.amount lm].length),
        WitnesserSpec GF iprop(Rw ∗ TreeRes tv (e.tree k)) [p][j].Witnesser'
          [_root_.PqChain.Tx.spendPlan rule (e.tree k)
            (_root_.PqChain.Tx.secondLevelLeaf e hybrid) o 0 e.amount lm][j].witness := by
      intro j h1 h2
      simp only [List.length_singleton, Nat.lt_one_iff] at h1
      subst h1
      simp only [List.getElem_singleton, hp3]
      exact hW tv
    wp_apply (wpAssemble Errorf iprop(Rw ∗ TreeRes tv (e.tree k)) (W32 3) _ _ [p]
      [_root_.PqChain.Tx.spendPlan rule (e.tree k) (_root_.PqChain.Tx.secondLevelLeaf e hybrid)
        o 0 e.amount lm] _ [go] [_root_.PqChain.Tx.txOut rule k.secondLevel e.amount]
      eNoIn eNoWit hNoIn hNoWit hW') $$ [] as %tp %err Hout
    · isplitl []; · iexact HeI
      isplitl []; · iexact HeW
      isplitl []
      · imodintro
        isplitr
        · iexact HR
        iunfold TreeRes
        isplitr
        · iexact Hb
        isplitr
        · iexact Hbin
        · iexact Htv
      isplitl []; · iexact Hps
      isplitl []; · ipureintro; rfl
      isplitl []
      · rw [List.zip_cons_cons, List.zip_nil_right]
        iapply BigSepL.bigSepL_singleton.2
        iunfold PlanRep
        isplitr
        · ipureintro
          exact ⟨hp1 ▸ ho, hp2⟩
        · iExactEq Hp
          simp [hamt, _root_.PqChain.Tx.spendPlan]
      isplitl []; · iexact Hos
      isplitl []; · ipureintro; rfl
      rw [List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iExactEq Hgo
      simp [hamt]
    try wp_auto
    iapply HΦ
    iExactEq Hout
    rw [assembleOut_eq, _root_.PqChain.Tx.secondLevelTx, ← hl]
    rfl

/-- `PtlcClaimTx(r, k, amount, prevOut, hybrid, m)` returns what
`PqChain.Tx.ptlcClaimTx` returns (PT12), given `LeafSpendSpec` for the
claim leaf it spends. -/
theorem wpPtlcClaimTx (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (kv : pqscript.CommitKeys) (k : _root_.PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k)
    (amount : w64) (prevOut : pqtx.OutPoint) (o : BtcLean.OutPoint) (ho : OutPointRep prevOut o)
    (hybrid : Bool) (m : pqtx.Material) (lm : _root_.PqChain.Tx.Mat)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hW : LeafSpendSpec GF Rw rv k.offeredPtlc (W64 ((if hybrid then 5 else 2 : Nat) : Int)) m
      (_root_.PqChain.Tx.spendPlan rule k.offeredPtlc (if hybrid then 5 else 2) o 0 ⟨amount⟩
        lm).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗
        isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary : IProp GF) }}
      (App (App (App (App (App (App (Val #(functions pqtx.PtlcClaimTx [])) (Val #rv)) (Val #kv))
        (Val #amount)) (Val #prevOut)) (Val #hybrid)) (Val #m))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        BuildOut (_root_.PqChain.Tx.ptlcClaimTx rule k ⟨amount⟩ o hybrid lm) tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #Hb, #Hbin⟩
  wp_auto
  generalize hj : (if hybrid then 5 else 2 : Nat) = j at hW
  cases hybrid
  case' false =>
    wp_auto
    rw [show W64 2 = W64 (j : Int) by rw [← hj]; rfl]
  case' true =>
    wp_auto
    rw [show W64 5 = W64 (j : Int) by rw [← hj]; rfl]
  all_goals
    rw [method_unfold]
    wp_auto
    wp_apply (wpOfferedPtlcTreeRep kv k hk) as %tv #Htv
    try wp_auto
    wp_apply (wpSpendPlanRep Sum rv rule hr tv k.offeredPtlc (offeredPtlc_small' k) _ prevOut o ho
      (W32 0) amount m j lm) $$ [] as %p ⟨%hp, #Hp⟩
    · iexact Htv
    try wp_auto
    wp_apply wp_slice_literal (V := pqtx.InputPlan) [p]
    isplitr
    · ipureintro; rfl
    iintro %ps ⟨Hps, -⟩
    imod ownSlice_persist $$ Hps with #Hps
    wp_auto
    rw [method_unfold]
    wp_auto
    wp_apply (wpToRemote kv)
    try wp_auto
    wp_apply (wpPaymentKeysTreeRep _ k.toRemote (toRemote_rep kv k hk)) as %tv2 #Htv2
    try wp_auto
    have hs2 := toRemote_small' k.toRemote
    wp_apply (wpTxOutForRep Sum rv tv2 rule hr k.toRemote.output hs2.1 hs2.2 amount) $$ []
      as %go #Hgo
    · iexact Htv2
    try wp_auto
    wp_apply wp_slice_literal (V := pqtx.TxOut) [go]
    isplitr
    · ipureintro; rfl
    iintro %os ⟨Hos, -⟩
    imod ownSlice_persist $$ Hos with #Hos
    try wp_auto
    wp_apply (wpAssemble1 Errorf iprop(Rw ∗ TreeRes tv k.offeredPtlc) (W32 3) (W32 0) _ p _
      (by rw [hp]; exact hW tv) _ [go] [_root_.PqChain.Tx.txOut rule k.toRemote.output ⟨amount⟩]
      eNoIn eNoWit hNoIn hNoWit) $$ [] as %tp %err Hout
    · isplitl []; · iexact HeI
      isplitl []; · iexact HeW
      isplitl []
      · imodintro
        isplitr
        · iexact HR
        iunfold TreeRes
        isplitr
        · iexact Hb
        isplitr
        · iexact Hbin
        · iexact Htv
      isplitl []; · iexact Hps
      isplitl []; · iExactEq Hp; rfl
      isplitl []; · iexact Hos
      isplitl []; · ipureintro; rfl
      rw [List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hgo
    try wp_auto
    iapply HΦ
    iExactEq Hout
    rw [_root_.PqChain.Tx.ptlcClaimTx, hj]
    rfl

/-- `ClosingTx(r, version, lockTime, sequence, f, funding, value, leaf, m,
outputs)` returns what `PqChain.Tx.closingTx` returns (CL1, CL3), given
`LeafSpendSpec` for the funding leaf it spends. The Go leaf index `leaf` and
the Lean one `j` are tied only through that hypothesis, since neither
builder reads the index for anything but the witness. -/
theorem wpClosingTx (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (ver lkt sequence : w32) (fv : pqscript.FundingKeys) (f : _root_.PqChain.Script.FundingKeys)
    (hf : FundingKeysRep fv f) (funding : pqtx.OutPoint) (o : BtcLean.OutPoint)
    (ho : OutPointRep funding o) (value : w64) (leaf : w64) (j : Nat) (m : pqtx.Material)
    (lm : _root_.PqChain.Tx.Mat) (os : GoSlice) (gouts : List pqtx.TxOut)
    (louts : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hW : LeafSpendSpec GF Rw rv f.output leaf m
      (_root_.PqChain.Tx.spendPlan rule f.output j o ⟨sequence⟩ ⟨value⟩ lm).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗
        isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗
        os ↦*□ gouts ∗ ⌜gouts.length = louts.length⌝ ∗
        ([∗list] q ∈ gouts.zip louts, TxOutRep q.1 q.2) : IProp GF) }}
      (App (App (App (App (App (App (App (App (App (App (Val #(functions pqtx.ClosingTx []))
        (Val #rv)) (Val #ver)) (Val #lkt)) (Val #sequence)) (Val #fv)) (Val #funding))
        (Val #value)) (Val #leaf)) (Val #m)) (Val #os))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        BuildOut (_root_.PqChain.Tx.closingTx rule ⟨ver⟩ ⟨lkt⟩ ⟨sequence⟩ f o ⟨value⟩ j lm louts)
          tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #Hb, #Hbin, #Hos, %hol, #Hor⟩
  wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpFundingKeysTreeRep Sum fv f hf) as %tv #Htv
  try wp_auto
  wp_apply (wpSpendPlanRep Sum rv rule hr tv f.output (funding_small' f) leaf funding o ho
    sequence value m j lm) $$ [] as %p ⟨%hp, #Hp⟩
  · iexact Htv
  try wp_auto
  wp_apply wp_slice_literal (V := pqtx.InputPlan) [p]
  isplitr
  · ipureintro; rfl
  iintro %ps ⟨Hps, -⟩
  imod ownSlice_persist $$ Hps with #Hps
  try wp_auto
  wp_apply (wpAssemble1 Errorf iprop(Rw ∗ TreeRes tv f.output) ver lkt _ p _
    (by rw [hp]; exact hW tv) os gouts louts eNoIn eNoWit hNoIn hNoWit) $$ [] as %tp %err Hout
  · isplitl []; · iexact HeI
    isplitl []; · iexact HeW
    isplitl []
    · imodintro
      isplitr
      · iexact HR
      iunfold TreeRes
      isplitr
      · iexact Hb
      isplitr
      · iexact Hbin
      · iexact Htv
    isplitl []; · iexact Hps
    isplitl []; · iexact Hp
    isplitl []; · iexact Hos
    isplitl []; · ipureintro; exact hol
    iexact Hor
  try wp_auto
  iapply HΦ
  iExactEq Hout
  rfl

/-- `ToLocalSweep(r, version, lockTime, k, prevOut, value, hybrid, m, out)`
returns what `PqChain.Tx.toLocalSweep` returns (section 6.2), given
`LeafSpendSpec` for the delay leaf it spends. -/
theorem wpToLocalSweep (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (ver lkt : w32)
    (kv : pqscript.CommitKeys) (k : _root_.PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k)
    (prevOut : pqtx.OutPoint) (o : BtcLean.OutPoint) (ho : OutPointRep prevOut o)
    (value : w64) (hybrid : Bool) (m : pqtx.Material) (lm : _root_.PqChain.Tx.Mat)
    (out : pqtx.TxOut) (lout : BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hW : LeafSpendSpec GF Rw rv k.toLocalOutput (W64 ((if hybrid then 2 else 0 : Nat) : Int)) m
      (_root_.PqChain.Tx.spendPlan rule k.toLocalOutput (if hybrid then 2 else 0) o
        (UInt32.ofNat k.toSelfDelay.1) ⟨value⟩ lm).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗
        isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗
        TxOutRep out lout : IProp GF) }}
      (App (App (App (App (App (App (App (App (App (Val #(functions pqtx.ToLocalSweep []))
        (Val #rv)) (Val #ver)) (Val #lkt)) (Val #kv)) (Val #prevOut)) (Val #value))
        (Val #hybrid)) (Val #m)) (Val #out))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        BuildOut (_root_.PqChain.Tx.toLocalSweep rule ⟨ver⟩ ⟨lkt⟩ k o ⟨value⟩ hybrid lm lout)
          tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #Hb, #Hbin, #Hout⟩
  wp_auto
  generalize hj : (if hybrid then 2 else 0 : Nat) = j at hW
  cases hybrid
  case' false =>
    wp_auto
    rw [show W64 0 = W64 (j : Int) by rw [← hj]; rfl]
  case' true =>
    wp_auto
    rw [show W64 2 = W64 (j : Int) by rw [← hj]; rfl]
  all_goals
    rw [method_unfold]
    wp_auto
    wp_apply (wpToLocalTreeRep kv k hk) as %tv #Htv
    try wp_auto
    rw [method_unfold]
    wp_auto
    rw [method_unfold]
    wp_auto
    wp_apply wp_slice_literal (V := pqtx.Coin)
      [⟨prevOut, value, tv, W64 (j : Int), kv.ToSelfDelay'.n', m⟩]
    isplitr
    · ipureintro; rfl
    iintro %cs ⟨Hcs, -⟩
    imod ownSlice_persist $$ Hcs with #Hcs
    try wp_auto
    wp_apply wp_slice_literal (V := pqtx.TxOut) [out]
    isplitr
    · ipureintro; rfl
    iintro %os ⟨Hos, -⟩
    imod ownSlice_persist $$ Hos with #Hos
    try wp_auto
    have hs := toLocal_small' k
    have hseq : kv.ToSelfDelay'.n' = (UInt32.ofNat k.toSelfDelay.1).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [← hk.toSelfDelay]
    wp_apply (wpSpendTx Errorf iprop(Rw ∗ TreeRes tv k.toLocalOutput) rv rule ver lkt _
      [⟨prevOut, value, tv, W64 (j : Int), kv.ToSelfDelay'.n', m⟩]
      [⟨o, ⟨value⟩, k.toLocalOutput, j, UInt32.ofNat k.toSelfDelay.1, lm⟩] _ [out] [lout]
      eNoIn eNoWit hNoIn hNoWit
      (fun i h1 _ => by
        simp only [List.length_singleton, Nat.lt_one_iff] at h1
        subst h1
        exact ⟨ho, rfl, hseq⟩)
      (fun i h1 _ => by
        simp only [List.length_singleton, Nat.lt_one_iff] at h1
        subst h1
        exact treeAssume_mono (treeAssume_of_treeRep Sum tv rv rule hr _ hs.1 hs.2)
          (by iintro #⟨-, H⟩; imodintro; iExactEq H; rfl))
      (fun i h1 _ => by
        simp only [List.length_singleton, Nat.lt_one_iff] at h1
        subst h1
        exact hW tv)) $$ [] as %tp %err Hres
    · isplitl []; · iexact HeI
      isplitl []; · iexact HeW
      isplitl []
      · imodintro
        isplitr
        · iexact HR
        iunfold TreeRes
        isplitr
        · iexact Hb
        isplitr
        · iexact Hbin
        · iexact Htv
      isplitl []; · iexact Hcs
      isplitl []; · ipureintro; rfl
      isplitl []; · iexact Hos
      isplitl []; · ipureintro; rfl
      rw [List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hout
    try wp_auto
    iapply HΦ
    iExactEq Hres
    rw [assembleOut_eq, _root_.PqChain.Tx.toLocalSweep, _root_.PqChain.Tx.spendTx, hj]

/-- `ToRemoteSweep(r, version, lockTime, sequence, p, prevOut, value, hybrid,
m, out)` returns what `PqChain.Tx.toRemoteSweep` returns (section 6.2), given
`LeafSpendSpec` for the leaf it spends. -/
theorem wpToRemoteSweep (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (ver lkt sequence : w32)
    (pv : pqscript.PaymentKeys) (pk : _root_.PqChain.Script.PaymentKeys) (hp : PaymentKeysRep pv pk)
    (prevOut : pqtx.OutPoint) (o : BtcLean.OutPoint) (ho : OutPointRep prevOut o)
    (value : w64) (hybrid : Bool) (m : pqtx.Material) (lm : _root_.PqChain.Tx.Mat)
    (out : pqtx.TxOut) (lout : BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hW : LeafSpendSpec GF Rw rv pk.output (W64 ((if hybrid then 1 else 0 : Nat) : Int)) m
      (_root_.PqChain.Tx.spendPlan rule pk.output (if hybrid then 1 else 0) o ⟨sequence⟩
        ⟨value⟩ lm).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗
        isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗
        TxOutRep out lout : IProp GF) }}
      (App (App (App (App (App (App (App (App (App (App (Val #(functions pqtx.ToRemoteSweep []))
        (Val #rv)) (Val #ver)) (Val #lkt)) (Val #sequence)) (Val #pv)) (Val #prevOut))
        (Val #value)) (Val #hybrid)) (Val #m)) (Val #out))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        BuildOut (_root_.PqChain.Tx.toRemoteSweep rule ⟨ver⟩ ⟨lkt⟩ ⟨sequence⟩ pk o ⟨value⟩ hybrid lm
          lout)
          tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #Hb, #Hbin, #Hout⟩
  wp_auto
  generalize hj : (if hybrid then 1 else 0 : Nat) = j at hW
  cases hybrid
  case' false =>
    wp_auto
    rw [show W64 0 = W64 (j : Int) by rw [← hj]; rfl]
  case' true =>
    wp_auto
    rw [show W64 1 = W64 (j : Int) by rw [← hj]; rfl]
  all_goals
    rw [method_unfold]
    wp_auto
    wp_apply (wpPaymentKeysTreeRep pv pk hp) as %tv #Htv
    try wp_auto
    wp_apply wp_slice_literal (V := pqtx.Coin)
      [⟨prevOut, value, tv, W64 (j : Int), sequence, m⟩]
    isplitr
    · ipureintro; rfl
    iintro %cs ⟨Hcs, -⟩
    imod ownSlice_persist $$ Hcs with #Hcs
    try wp_auto
    wp_apply wp_slice_literal (V := pqtx.TxOut) [out]
    isplitr
    · ipureintro; rfl
    iintro %os ⟨Hos, -⟩
    imod ownSlice_persist $$ Hos with #Hos
    try wp_auto
    have hs := toRemote_small' pk
    wp_apply (wpSpendTx Errorf iprop(Rw ∗ TreeRes tv pk.output) rv rule ver lkt _
      [⟨prevOut, value, tv, W64 (j : Int), sequence, m⟩]
      [⟨o, ⟨value⟩, pk.output, j, ⟨sequence⟩, lm⟩] _ [out] [lout]
      eNoIn eNoWit hNoIn hNoWit
      (fun i h1 _ => by
        simp only [List.length_singleton, Nat.lt_one_iff] at h1
        subst h1
        exact ⟨ho, rfl, rfl⟩)
      (fun i h1 _ => by
        simp only [List.length_singleton, Nat.lt_one_iff] at h1
        subst h1
        exact treeAssume_mono (treeAssume_of_treeRep Sum tv rv rule hr _ hs.1 hs.2)
          (by iintro #⟨-, H⟩; imodintro; iExactEq H; rfl))
      (fun i h1 _ => by
        simp only [List.length_singleton, Nat.lt_one_iff] at h1
        subst h1
        exact hW tv)) $$ [] as %tp %err Hres
    · isplitl []; · iexact HeI
      isplitl []; · iexact HeW
      isplitl []
      · imodintro
        isplitr
        · iexact HR
        iunfold TreeRes
        isplitr
        · iexact Hb
        isplitr
        · iexact Hbin
        · iexact Htv
      isplitl []; · iexact Hcs
      isplitl []; · ipureintro; rfl
      isplitl []; · iexact Hos
      isplitl []; · ipureintro; rfl
      rw [List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hout
    try wp_auto
    iapply HΦ
    iExactEq Hres
    rw [assembleOut_eq, _root_.PqChain.Tx.toRemoteSweep, _root_.PqChain.Tx.spendTx, hj]


/-- `FeeChild(r, lockTime, anchor, anchorValue, coin, out)` returns what
`PqChain.Tx.feeChild` returns (FC3): the anchor's plan, whose witnesser
`anchorWitnesser_spec` proves, then the wallet coin's plan, whose witnesser
stays a hypothesis as in `wpSpendTxRep`. -/
theorem wpFeeChild (Errorf : ErrorfContract GF) (Sum : Sum256Contract GF) (Rw : IProp GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (lkt : w32)
    (anchor : pqtx.OutPoint) (ao : BtcLean.OutPoint) (hao : OutPointRep anchor ao)
    (anchorValue : w64) (gc : pqtx.Coin) (lc : _root_.PqChain.Tx.Coin) (hc : CoinRep gc lc)
    (hs : TreeSmall lc.tree) (out : pqtx.TxOut) (lout : BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hW : WitnesserSpec GF Rw (coinWitnesser rv gc) (lc.plan rule).witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ Rw ∗ AnchorRes ∗
        isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗ TreeRep gc.Tree' lc.tree ∗
        TxOutRep out lout : IProp GF) }}
      (App (App (App (App (App (App (Val #(functions pqtx.FeeChild [])) (Val #rv)) (Val #lkt))
        (Val #anchor)) (Val #anchorValue)) (Val #gc)) (Val #out))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        BuildOut (_root_.PqChain.Tx.feeChild rule ⟨lkt⟩ ao ⟨anchorValue⟩ lc lout) tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #HA, #Hb, #Hbin, #Htv, #Hout⟩
  wp_auto
  wp_apply (wpAnchorPlanRep anchor ao hao gc.Sequence' anchorValue) $$ [] as %pa ⟨%hpa, #Hpa⟩
  · iexact HA
  try wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpCoinPlan iprop(□ TreeRes gc.Tree' lc.tree) rv rule gc lc hc
    (treeAssume_of_treeRep Sum gc.Tree' rv rule hr lc.tree hs.1 hs.2)) $$ [] as %pc ⟨%hpc, #Hpc⟩
  · imodintro
    iunfold TreeRes
    isplitr
    · iexact Hb
    isplitr
    · iexact Hbin
    · iexact Htv
  try wp_auto
  wp_apply wp_slice_literal (V := pqtx.InputPlan) [pa, pc]
  isplitr
  · ipureintro; rfl
  iintro %ps ⟨Hps, -⟩
  imod ownSlice_persist $$ Hps with #Hps
  try wp_auto
  wp_apply wp_slice_literal (V := pqtx.TxOut) [out]
  isplitr
  · ipureintro; rfl
  iintro %os ⟨Hos, -⟩
  imod ownSlice_persist $$ Hos with #Hos
  try wp_auto
  have hW' : ∀ j (h1 : j < [pa, pc].length)
      (h2 : j < [_root_.PqChain.Tx.anchorPlan ao lc.sequence ⟨anchorValue⟩,
        lc.plan rule].length),
      WitnesserSpec GF iprop(Rw ∗ TreeRes gc.Tree' lc.tree) [pa, pc][j].Witnesser'
        [_root_.PqChain.Tx.anchorPlan ao lc.sequence ⟨anchorValue⟩, lc.plan rule][j].witness := by
    intro j h1 h2
    match j, h1 with
    | 0, _ =>
      simp only [List.getElem_cons_zero, hpa]
      exact anchorWitnesser_spec _ _ _ _
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, hpc]
      exact witnesserSpec_mono hW (by iintro #⟨H, -⟩; imodintro; iexact H)
  wp_apply (wpAssemble Errorf iprop(Rw ∗ TreeRes gc.Tree' lc.tree) (W32 3) lkt _ [pa, pc]
    [_root_.PqChain.Tx.anchorPlan ao lc.sequence ⟨anchorValue⟩, lc.plan rule] _ [out] [lout]
    eNoIn eNoWit hNoIn hNoWit hW') $$ [] as %tp %err Hres
  · isplitl []; · iexact HeI
    isplitl []; · iexact HeW
    isplitl []
    · imodintro
      isplitr
      · iexact HR
      iunfold TreeRes
      isplitr
      · iexact Hb
      isplitr
      · iexact Hbin
      · iexact Htv
    isplitl []; · iexact Hps
    isplitl []; · ipureintro; rfl
    isplitl []
    · rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_right]
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · iExactEq Hpa
        rw [hc.2.2]
      iapply BigSepL.bigSepL_singleton.2
      iexact Hpc
    isplitl []; · iexact Hos
    isplitl []; · ipureintro; rfl
    rw [List.zip_cons_cons, List.zip_nil_right]
    iapply BigSepL.bigSepL_singleton.2
    iexact Hout
  try wp_auto
  iapply HΦ
  iExactEq Hres
  rfl

end

end Builders2
end PqGoose
end Perennial
