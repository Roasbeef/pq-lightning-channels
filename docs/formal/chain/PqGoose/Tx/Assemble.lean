import PqGoose.Tx.Build
import PqGoose.Tx.AssemblePure
/-!
  # pqtx's `Assemble` against btclean's assembler
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions]

/-- A Go `SpendContext` holds a btclean spend: the spent outputs, held
read-only, the input's index, and a read-only pointer to a transaction whose
body is the spend's. -/
noncomputable def SpendCtxRep (cv : pqtx.SpendContext) (ctx : BtcLean.Script.SpendContext) :
    IProp GF :=
  iprop((∃ gs : List pqtx.TxOut, cv.Spent' ↦*□ gs ∗ ⌜gs.length = ctx.spentOutputs.length⌝ ∗
      [∗list] p ∈ gs.zip ctx.spentOutputs, TxOutRep p.1 p.2) ∗
    ⌜sint.Z cv.Index' = ctx.index⌝ ∗
    (∃ tv : pqtx.Tx, typedPointsto cv.Tx' tv DFrac.discard ∗ TxBodyRep tv ctx.tx.body))

instance SpendCtxRep_persistent (cv : pqtx.SpendContext) (ctx : BtcLean.Script.SpendContext) :
    Persistent (SpendCtxRep (GF := GF) cv ctx) := by
  unfold SpendCtxRep; infer_instance

/-- What a witnesser returns against a Lean witness producer `f` on the spend
`ctx`: on `some w` the nil error and a slice holding a witness stack whose
items are `w`, on `none` a non-nil error. -/
noncomputable def WitnessOut (f : BtcLean.Script.SpendContext → Option (List (List UInt8)))
    (ctx : BtcLean.Script.SpendContext) (ws : GoSlice) (err : GoInterface) : IProp GF :=
  match f ctx with
  | some w => iprop(⌜err = interface.nil⌝ ∗
      ∃ st : BtcLean.WitnessStack, ⌜_root_.PqGoose.Tx.stackItems st = w⌝ ∗ WitRep ws st)
  | none => iprop(⌜err ≠ interface.nil⌝)

variable (GF) in
/-- A Go `Witnesser` holds the Lean witness producer `f`, given the
persistent resource `R`: it is a non-nil interface value whose `Witness`
method, on any Go spend that holds a btclean spend, returns what `f`
returns on it. -/
def WitnesserSpec (R : IProp GF) (w : GoInterface)
    (f : BtcLean.Script.SpendContext → Option (List (List UInt8))) : Prop :=
  ∃ ii : GoInterfaceOk, w = interface.ok ii ∧
    ∀ (cv : pqtx.SpendContext) (ctx : BtcLean.Script.SpendContext),
      {{ (□ R ∗ SpendCtxRep cv ctx : IProp GF) }}
        (App (Val #(methods ii.ty go!"Witness" ii.v)) (Val #cv))
      {{ (ws : GoSlice) (err : GoInterface), RET (PairV #ws #err); WitnessOut f ctx ws err }}

variable (GF) in
/-- `WitnesserSpec` on the spends that meet `P`: the `Witness` method
returns what `f` returns on any Go spend that holds a btclean spend that
meets `P`. A witnesser whose Go code panics on some spends (an input index
out of range, say) can meet this where it cannot meet `WitnesserSpec`. -/
def WitnesserSpecOn (R : IProp GF) (P : BtcLean.Script.SpendContext → Prop) (w : GoInterface)
    (f : BtcLean.Script.SpendContext → Option (List (List UInt8))) : Prop :=
  ∃ ii : GoInterfaceOk, w = interface.ok ii ∧
    ∀ (cv : pqtx.SpendContext) (ctx : BtcLean.Script.SpendContext), P ctx →
      {{ (□ R ∗ SpendCtxRep cv ctx : IProp GF) }}
        (App (Val #(methods ii.ty go!"Witness" ii.v)) (Val #cv))
      {{ (ws : GoSlice) (err : GoInterface), RET (PairV #ws #err); WitnessOut f ctx ws err }}

/-- `WitnesserSpec` is `WitnesserSpecOn` every spend. -/
theorem witnesserSpecOn_of {R : IProp GF} {w : GoInterface}
    {f : BtcLean.Script.SpendContext → Option (List (List UInt8))}
    (H : WitnesserSpec GF R w f) (P : BtcLean.Script.SpendContext → Prop) :
    WitnesserSpecOn GF R P w f := by
  obtain ⟨ii, hii, hs⟩ := H
  exact ⟨ii, hii, fun cv ctx _ => hs cv ctx⟩

/-- A Go `InputPlan` holds the outpoint, sequence and spent output of a
btclean plan. Its witnesser is related by `WitnesserSpec`. -/
noncomputable def PlanRep (g : pqtx.InputPlan) (p : LeanScript.InputPlan) : IProp GF :=
  iprop(⌜OutPointRep g.PrevOut' p.prevout ∧ g.Sequence' = p.sequence.toBitVec⌝ ∗
    TxOutRep g.Spent' p.spent)

instance PlanRep_persistent (g : pqtx.InputPlan) (p : LeanScript.InputPlan) :
    Persistent (PlanRep (GF := GF) g p) := by
  unfold PlanRep; infer_instance

/-- A pointer to a Go `Tx` holds a btclean transaction: its body and its
witness stacks, all read-only. -/
noncomputable def TxRep (tp : Loc) (t : BtcLean.Tx) : IProp GF :=
  iprop(∃ tv : pqtx.Tx, typedPointsto tp tv DFrac.discard ∗ TxBodyRep tv t.body ∗
    WitsRep tv (_root_.PqGoose.Tx.txWitnesses t))

/-- What `Assemble` returns against btclean's `assemble`: on `some t` the
nil error and a pointer that holds `t`, on `none` a non-nil error. -/
noncomputable def AssembleOut (version lockTime : UInt32) (plans : List LeanScript.InputPlan)
    (outputs : List BtcLean.TxOut) (tp : Loc) (err : GoInterface) : IProp GF :=
  match LeanScript.assemble version lockTime plans outputs with
  | some t => iprop(⌜err = interface.nil⌝ ∗ TxRep tp t)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- The unsigned input of a plan: its outpoint and sequence, no witness. -/
def inOf (p : pqtx.InputPlan) : pqtx.TxIn := ⟨p.PrevOut', p.Sequence', slice.nil⟩

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics] [pqtx.Assumptions] in
/-- A big separating conjunction over a zip carries over to the zip of the
mapped lists, for an entailment between the conjuncts. -/
theorem bigSepL_zip_map_mono {A B C D : Type} (f : A → C) (g : B → D) (l1 : List A)
    (l2 : List B) (P : A → B → IProp GF) (Q : C → D → IProp GF)
    (h : ∀ a b, P a b ⊢ Q (f a) (g b)) :
    ([∗list] p ∈ l1.zip l2, P p.1 p.2) ⊢ [∗list] p ∈ (l1.map f).zip (l2.map g), Q p.1 p.2 := by
  rw [List.zip_map, BigSepL.bigSepL_map]
  exact BigSepL.bigSepL_mono_of_forall (fun {_ x} => h x.1 x.2)

/-- `Assemble(version, lockTime, plans, outputs)` returns what btclean's
`assemble` returns, for witnessers that meet `WitnesserSpecOn` a property
`P` of the spends `assemble` hands them, when every such spend meets `P`. -/
theorem wpAssembleOn (Errorf : ErrorfContract GF) (R : IProp GF) (ver lkt : w32)
    (ps : GoSlice) (gplans : List pqtx.InputPlan) (lplans : List LeanScript.InputPlan)
    (os : GoSlice) (gouts : List pqtx.TxOut) (louts : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil) (P : BtcLean.Script.SpendContext → Prop)
    (hP : ∀ (k : Nat) (tx : BtcLean.Tx), k < lplans.length →
      tx.body.inputs.1.length = lplans.length →
      P ⟨lplans.map LeanScript.InputPlan.spent, k, tx⟩)
    (hW : ∀ k (h1 : k < gplans.length) (h2 : k < lplans.length),
      WitnesserSpecOn GF R P gplans[k].Witnesser' lplans[k].witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ R ∗
        ps ↦*□ gplans ∗ ⌜gplans.length = lplans.length⌝ ∗
        ([∗list] p ∈ gplans.zip lplans, PlanRep p.1 p.2) ∗
        os ↦*□ gouts ∗ ⌜gouts.length = louts.length⌝ ∗
        ([∗list] p ∈ gouts.zip louts, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (Val #(functions pqtx.Assemble [])) (Val #ver)) (Val #lkt))
        (Val #ps)) (Val #os))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ lplans louts tp err }} := by
  wp_start as ⟨#HeI, #HeW, #HR, #Hps, %hpl, #Hpr, #Hos, %hol, #Hor⟩
  ihave %Hpsl := ownSlice_len $$ Hps
  ihave %Hosl := ownSlice_len $$ Hos
  wp_auto
  wp_if_destruct
  · have hnil : lplans = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [← hpl, Hpsl.1, Hif]; rfl
    subst hnil
    iapply HΦ
    simp only [AssembleOut, _root_.PqGoose.Tx.assemble_nil]
    ipureintro; exact hNoIn
  wp_apply (wp_slice_make2 (V := pqtx.TxIn) (t := pqtx.TxIn.ty) ps.len) as %ins ⟨Hins, Hinsc⟩
  · ipureintro; exact Hpsl.2
  try wp_auto
  wp_apply (wp_slice_make2 (V := pqtx.TxOut) (t := pqtx.TxOut.ty) ps.len) as %sp ⟨Hsp, Hspc⟩
  · ipureintro; exact Hpsl.2
  try wp_auto
  ihave %Hinl := ownSlice_len $$ Hins
  ihave %Hspl := ownSlice_len $$ Hsp
  simp only [List.length_replicate] at Hinl Hspl
  have hinsl : sint.Z ins.len = sint.Z ps.len := by
    have h1 := Hinl.1; have h2 := Hinl.2; have h3 := Hpsl.2
    rw [show sint.nat ps.len = (sint.Z ps.len).toNat from rfl,
      show sint.nat ins.len = (sint.Z ins.len).toNat from rfl] at h1
    omega
  have hspl : sint.Z sp.len = sint.Z ps.len := by
    have h1 := Hspl.1; have h2 := Hspl.2; have h3 := Hpsl.2
    rw [show sint.nat ps.len = (sint.Z ps.len).toNat from rfl,
      show sint.nat sp.len = (sint.Z sp.len).toNat from rfl] at h1
    omega
  rename_i ikey_ptr
  irename : (ikey_ptr ↦ zero_val w64 : IProp GF) => Hkey
  set n := gplans.length with hn
  have hnz : n = sint.nat ps.len := Hpsl.1
  rw [← hnz] at *
  ihave IH : iprop(∃ (iv : w64) (pv : pqtx.InputPlan) (kv : w64),
      "Hiv" ∷ i_ptr ↦ iv ∗ "Hpv" ∷ p_ptr ↦ pv ∗ "Hkv" ∷ ikey_ptr ↦ kv ∗
      "Hins" ∷ ins ↦* ((gplans.take (sint.Z iv).toNat).map inOf ++
        List.replicate (n - (sint.Z iv).toNat) (zero_val pqtx.TxIn)) ∗
      "Hsp" ∷ sp ↦* ((gplans.take (sint.Z iv).toNat).map (·.Spent') ++
        List.replicate (n - (sint.Z iv).toNat) (zero_val pqtx.TxOut)) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z ps.len⌝) $$ [i p Hkey Hins Hsp]
  · iexists _, _, _
    iframe
    rw [show sint.Z (W64 0) = 0 from rfl]
    simp only [Int.toNat_zero, List.take_zero, List.map_nil, List.nil_append, Nat.sub_zero]
    iframe
    ipureintro
    exact ⟨le_refl 0, Hpsl.2⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z ps.len
  · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z ps.len :=
      ⟨by word, by word⟩
    simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < n := by rw [Hpsl.1]; word
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index ps (sint.Z iv) gplans DFrac.discard gplans[(sint.Z iv).toNat]
      Hi.1 $$ [] as -
    · isplitr
      · iexact Hps
      ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    have hk : (sint.Z iv).toNat < gplans.length := hj
    rw [ite_eq_left ⟨Hi.1, by omega⟩]
    wp_apply (wp_store_slice_index (V := pqtx.TxIn) (t := pqtx.TxIn.ty) ins (sint.Z iv) _ _)
      $$ [Hins] as Hins
    · iframe; ipureintro; simp; omega
    try wp_auto
    rw [ite_eq_left ⟨Hi.1, by omega⟩]
    wp_apply (wp_store_slice_index (V := pqtx.TxOut) (t := pqtx.TxOut.ty) sp (sint.Z iv) _ _)
      $$ [Hsp] as Hsp
    · iframe; ipureintro; simp; omega
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    rw [hnext]
    have e1 : ((gplans.take (sint.Z iv).toNat).map inOf ++
        List.replicate (n - (sint.Z iv).toNat) (zero_val pqtx.TxIn)).set (sint.Z iv).toNat
          ⟨gplans[(sint.Z iv).toNat].PrevOut', gplans[(sint.Z iv).toNat].Sequence', slice.nil⟩ =
        (gplans.take ((sint.Z iv).toNat + 1)).map inOf ++
          List.replicate (n - ((sint.Z iv).toNat + 1)) (zero_val pqtx.TxIn) :=
      _root_.PqGoose.Tx.set_take_replicate inOf gplans _ _ hk
    have e2 : ((gplans.take (sint.Z iv).toNat).map (fun x => x.Spent') ++
        List.replicate (n - (sint.Z iv).toNat) (zero_val pqtx.TxOut)).set (sint.Z iv).toNat
          gplans[(sint.Z iv).toNat].Spent' =
        (gplans.take ((sint.Z iv).toNat + 1)).map (fun x => x.Spent') ++
          List.replicate (n - ((sint.Z iv).toNat + 1)) (zero_val pqtx.TxOut) :=
      _root_.PqGoose.Tx.set_take_replicate (fun x => x.Spent') gplans _ _ hk
    rw [e1, e2]
    iframe
    ipureintro
    exact hbnd
  simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
  have hend : (sint.Z iv).toNat = n := by rw [Hpsl.1]; word
  rw [hend, List.take_length, Nat.sub_self]
  simp only [List.replicate_zero, List.append_nil]
  wp_auto
  ihave Hnil := ownSlice_nil (V := pqtx.TxIn) (GF := GF) (DFrac.own 1)
  ihave Hnc := ownSliceCap_nil (V := pqtx.TxIn) (GF := GF)
  wp_apply (wp_slice_append (V := pqtx.TxIn) (t := pqtx.TxIn.ty) slice.nil [] ins _ (DFrac.own 1))
    $$ [Hnil Hnc Hins] as %uins ⟨Huins, -, Hins⟩
  · isplitr
    · iexact Hnil
    isplitr
    · iexact Hnc
    · iexact Hins
  try wp_auto
  -- The bounds and the Lean unsigned transaction.
  have hn63 : n < 2 ^ 63 := by
    have := Hpsl.1
    rw [show sint.nat ps.len = (sint.Z ps.len).toNat from rfl] at this
    have : sint.Z ps.len < 2 ^ 63 := by word
    omega
  have hp64 : lplans.length < 2 ^ 64 := by omega
  have ho64 : louts.length < 2 ^ 64 := by
    have := Hosl.1
    rw [show sint.nat os.len = (sint.Z os.len).toNat from rfl] at this
    have : sint.Z os.len < 2 ^ 63 := by word
    omega
  have hn0 : n ≠ 0 := by
    intro h0; apply Hif
    have := Hpsl.1
    rw [show sint.nat ps.len = (sint.Z ps.len).toNat from rfl] at this
    have : sint.Z ps.len = 0 := by have := Hpsl.2; omega
    word
  have hne : lplans ≠ [] := by
    intro h0; apply hn0; rw [hpl, h0]; rfl
  set unsU := _root_.PqGoose.Tx.unsignedOf ⟨ver⟩ ⟨lkt⟩ lplans louts hp64 ho64 hne with hunsU
  ipersist Hsp
  ipersist Huins
  ipersist unsigned
  ihave #Hspr : iprop([∗list] p ∈ (gplans.map (fun x => x.Spent')).zip
      (lplans.map LeanScript.InputPlan.spent), TxOutRep p.1 p.2) $$ [Hpr]
  · iapply (bigSepL_zip_map_mono _ _ gplans lplans (fun a b => PlanRep a b)
      (fun a b => TxOutRep a b) (fun a b => by
        unfold PlanRep; iintro ⟨-, #H⟩; iexact H))
    iexact Hpr
  ihave #Hinr : iprop([∗list] p ∈ (gplans.map inOf).zip
      (lplans.map LeanScript.InputPlan.txIn), ⌜TxInRep p.1 p.2⌝) $$ [Hpr]
  · iapply (bigSepL_zip_map_mono _ _ gplans lplans (fun a b => PlanRep a b)
      (fun a b => iprop(⌜TxInRep a b⌝)) (fun a b => by
        unfold PlanRep; iintro ⟨%H, -⟩; ipureintro
        exact ⟨H.1, rfl, H.2⟩))
    iexact Hpr
  ihave #Hbody : iprop(TxBodyRep (pqtx.Tx.mk ver uins os lkt)
      (_root_.PqGoose.Tx.bodyOf ⟨ver⟩ ⟨lkt⟩ lplans louts hp64 ho64)) $$ []
  · iunfold TxBodyRep
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iexists (gplans.map inOf)
      isplitr
      · iExactEq Huins; simp
      isplitr
      · ipureintro; simp [_root_.PqGoose.Tx.bodyOf, n, hpl]
      · iExactEq Hinr; rfl
    · iexists gouts
      isplitr
      · iexact Hos
      isplitr
      · ipureintro; exact hol
      · iExactEq Hor; rfl
  rename_i ikey2_ptr
  irename : (ikey2_ptr ↦ zero_val w64 : IProp GF) => Hkey2
  ihave IH2 : iprop(∃ (iv : w64) (pv : pqtx.InputPlan) (kv : w64) (hw : Bool)
      (gins : List pqtx.TxIn) (sts : List BtcLean.WitnessStack),
      "Hiv" ∷ i_ptr ↦ iv ∗ "Hpv" ∷ p_ptr ↦ pv ∗ "Hkv" ∷ ikey2_ptr ↦ kv ∗
      "Hhw" ∷ hasWitness_ptr ↦ hw ∗ "Hins" ∷ ins ↦* gins ∗
      "Hws" ∷ ([∗list] q ∈ (gins.take (sint.Z iv).toNat).zip sts, WitRep q.1.Witness' q.2) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z ps.len⌝ ∗
      "%Hg" ∷ ⌜gins.length = n ∧
        (∀ j (hj : j < gins.length) (hj' : j < gplans.length),
          gins[j].PrevOut' = gplans[j].PrevOut' ∧ gins[j].Sequence' = gplans[j].Sequence') ∧
        sts.length = (sint.Z iv).toNat ∧
        (∀ j (hj : j < lplans.length) (hs : j < sts.length),
          lplans[j].witness ⟨lplans.map LeanScript.InputPlan.spent, j, unsU⟩ =
            some (_root_.PqGoose.Tx.stackItems sts[j])) ∧
        (hw = true ↔ ∃ st ∈ sts, st.val ≠ [])⌝) $$ [i p Hkey2 hasWitness Hins]
  · iexists _, _, _, _, (gplans.map inOf), []
    iframe
    rw [show sint.Z (W64 0) = 0 from rfl]
    simp only [Int.toNat_zero, List.take_zero, List.zip_nil_left]
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro
    refine ⟨⟨le_refl 0, Hpsl.2⟩, by simp [n], fun j hj hj' => by simp [inOf], rfl,
      fun j _ hs => by simp at hs, by simp⟩
  wp_for IH2
  obtain ⟨hgl, hgeq, hstl, hstw, hhw⟩ := Hg
  by_cases live : sint.Z iv < sint.Z ps.len
  · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z ps.len :=
      ⟨by word, by word⟩
    simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    set k := (sint.Z iv).toNat with hkdef
    have hk : k < n := by rw [Hpsl.1]; word
    have hkl : k < lplans.length := by omega
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index ps (sint.Z iv) gplans DFrac.discard gplans[k]
      Hi.1 $$ [] as -
    · isplitr
      · iexact Hps
      ipureintro; exact List.getElem?_eq_getElem hk
    try wp_auto
    obtain ⟨ii, hii, hspec⟩ := hW k hk hkl
    rw [hii]
    wp_auto
    set ctx : BtcLean.Script.SpendContext := ⟨lplans.map LeanScript.InputPlan.spent, k, unsU⟩
      with hctx
    have hPk : P ctx := hP k unsU hkl (by simp [unsU, _root_.PqGoose.Tx.unsignedOf,
      _root_.PqGoose.Tx.bodyOf, BtcLean.Tx.body])
    wp_apply (hspec ⟨sp, iv, unsigned_ptr⟩ ctx hPk) as %ws %err Hout
    · isplitr
      · iexact HR
      iunfold SpendCtxRep
      isplitr
      · iexists (gplans.map (fun x => x.Spent'))
        isplitr
        · iexact Hsp
        isplitr
        · ipureintro; simp [ctx, n, hpl]
        · iexact Hspr
      isplitr
      · ipureintro; simp only [ctx, k]; omega
      · iexists (pqtx.Tx.mk ver uins os lkt)
        isplitr
        · iexact unsigned
        · iExactEq Hbody; rfl
    have hprev : ∀ j (hj : j < k), ∃ st, lplans[j].witness
        ⟨lplans.map LeanScript.InputPlan.spent, j, unsU⟩ = some (_root_.PqGoose.Tx.stackItems st) :=
      fun j hj => ⟨sts[j]'(by omega), hstw j (by omega) (by omega)⟩
    cases hwit : lplans[k].witness ctx with
    | none =>
      iunfold WitnessOut at Hout
      simp only [hwit]
      icases Hout with %Hne
      cases err with
      | nil => exact absurd rfl Hne
      | ok ie => ?_
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface)
        [interface.mkOk go.int #iv, interface.ok ie]
      isplitr
      · ipureintro; rfl
      iintro %args ⟨Hargs, -⟩
      try wp_auto
      wp_apply (Errorf _ _ _ _) $$ [Hargs] as %e %He0
      · iexact Hargs
      try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      simp only [AssembleOut]
      rw [_root_.PqGoose.Tx.assemble_none_witness _ _ lplans louts hp64 ho64 hne k hkl hprev hwit]
      ipureintro; exact He0
    | some wv =>
      iunfold WitnessOut at Hout
      simp only [hwit]
      icases Hout with ⟨%Hen, %st, %hst, #Hst⟩
      subst Hen
      wp_auto
      have hkg : k < gins.length := by omega
      rw [ite_eq_left ⟨Hi.1, by omega⟩]
      icases ownSlice_elem_acc (sint.Z iv) gins[k] ins (DFrac.own 1) gins Hi.1
        (List.getElem?_eq_getElem hkg) $$ Hins with ⟨Hel, Hclose⟩
      wp_auto
      ihave Hins := Hclose $$ Hel
      ihave #Hst2 := Hst
      iunfold WitRep at Hst2
      icases Hst2 with ⟨%items, #Hitems, %hitl, -⟩
      ihave %Hwl := ownSlice_len $$ Hitems
      have hitems : items.length = st.val.length := by simpa using hitl
      have hlenw : (0 < sint.Z ws.len) ↔ st.val ≠ [] := by
        have h1 := Hwl.1
        rw [show sint.nat ws.len = (sint.Z ws.len).toNat from rfl] at h1
        have h2 := Hwl.2
        rw [← List.length_pos_iff]
        omega
      have hgeq' : ∀ j (hj : j < (gins.set k ⟨gins[k].PrevOut', gins[k].Sequence', ws⟩).length)
          (hj' : j < gplans.length),
          (gins.set k ⟨gins[k].PrevOut', gins[k].Sequence', ws⟩)[j].PrevOut' = gplans[j].PrevOut' ∧
          (gins.set k ⟨gins[k].PrevOut', gins[k].Sequence', ws⟩)[j].Sequence' =
            gplans[j].Sequence' := by
        intro j hj hj'
        rw [List.getElem_set]
        split
        · rename_i hjk
          subst hjk
          exact hgeq _ hkg hj'
        · exact hgeq j (by simpa using hj) hj'
      have hstw' : ∀ j (hj : j < lplans.length) (hs : j < (sts ++ [st]).length),
          lplans[j].witness ⟨lplans.map LeanScript.InputPlan.spent, j, unsU⟩ =
            some (_root_.PqGoose.Tx.stackItems (sts ++ [st])[j]) := by
        intro j hj hs
        by_cases hjk : j < sts.length
        · rw [List.getElem_append_left hjk]
          exact hstw j hj hjk
        · have hjk' : j = k := by simp at hs; omega
          subst hjk'
          rw [List.getElem_append_right (by omega)]
          simp only [hstl, Nat.sub_self, List.getElem_cons_zero, hst]
          exact hwit
      have htake := _root_.PqGoose.Tx.take_succ_set gins k
        ⟨gins[k].PrevOut', gins[k].Sequence', ws⟩ hkg
      have hzip : (gins.take k ++ [(⟨gins[k].PrevOut', gins[k].Sequence', ws⟩ : pqtx.TxIn)]).zip
          (sts ++ [st]) =
          (gins.take k).zip sts ++ [((⟨gins[k].PrevOut', gins[k].Sequence', ws⟩ : pqtx.TxIn), st)] := by
        rw [List.zip_append (by simp; omega)]
        rfl
      cases hw
      all_goals wp_auto
      all_goals
        wp_for_post
        iframe
        iexists _, _, _, _, (gins.set k ⟨gins[k].PrevOut', gins[k].Sequence', ws⟩), (sts ++ [st])
        iframe
        rw [hnext, htake, hzip]
        isplitl [Hws]
        · iapply BigSepL.bigSepL_snoc.2
          isplitl [Hws]
          · iexact Hws
          · iexact Hst
        isplitr
        · ipureintro; exact hbnd
        ipureintro
        refine ⟨by simp; omega, hgeq', by simp; omega, hstw', ?_⟩
      · simp only [decide_eq_true_iff, show sint.Z (W64 0) = 0 from rfl, hlenw]
        constructor
        · intro h; exact ⟨st, by simp, h⟩
        · rintro ⟨s, hs, hne⟩
          simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact absurd (hhw.mpr ⟨s, hs, hne⟩) (by simp)
          · exact hne
      · simp only [true_iff]
        obtain ⟨s, hs, hne⟩ := hhw.mp rfl
        exact ⟨s, by simp [hs], hne⟩
  simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
  have hend : (sint.Z iv).toNat = n := by rw [Hpsl.1]; word
  rw [hend] at hstl
  rw [hend]
  have hstl' : sts.length = lplans.length := by omega
  have hstw2 : ∀ j (hj : j < lplans.length) (hs : j < sts.length),
      lplans[j].witness ⟨lplans.map LeanScript.InputPlan.spent, j,
        _root_.PqGoose.Tx.unsignedOf ⟨ver⟩ ⟨lkt⟩ lplans louts hp64 ho64 hne⟩ =
        some (_root_.PqGoose.Tx.stackItems sts[j]) := hstw
  cases hw with
  | false =>
    have hall : ∀ st ∈ sts, st.val = [] := by
      intro st hst
      by_contra hne'
      exact absurd (hhw.mpr ⟨st, hst, hne'⟩) (by simp)
    wp_auto
    iapply HΦ
    simp only [AssembleOut]
    rw [_root_.PqGoose.Tx.assemble_none_empty _ _ lplans louts hp64 ho64 hne sts hstl' hstw2 hall]
    ipureintro; exact hNoWit
  | true =>
    obtain ⟨t, ht, htb, htw⟩ := _root_.PqGoose.Tx.assemble_some _ _ lplans louts hp64 ho64 hne sts
      hstl' hstw2 (hhw.mp rfl)
    irename : («$r0_ptr» ↦ pqtx.Tx.mk ver ins os lkt : IProp GF) => Htx
    ipersist Htx
    ipersist Hins
    wp_auto
    iapply HΦ
    simp only [AssembleOut, ht]
    isplitr
    · ipureintro; trivial
    iunfold TxRep
    iexists (pqtx.Tx.mk ver ins os lkt)
    isplitr
    · iexact Htx
    rw [htb, htw]
    isplitr
    · iunfold TxBodyRep
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · iexists gins
        isplitr
        · iexact Hins
        isplitr
        · ipureintro; simp [_root_.PqGoose.Tx.bodyOf, hgl, n, hpl]
        · iapply BigSepL.bigSepL_forall_elim
          iintro %j %x %hx
          rw [List.getElem?_zip_eq_some] at hx
          obtain ⟨hx1, hx2⟩ := hx
          have hj : j < gins.length := (List.getElem?_eq_some_iff.mp hx1).1
          have hjp : j < gplans.length := by omega
          have hjl : j < lplans.length := by omega
          have hz : (gplans.zip lplans)[j]? = some (gplans[j], lplans[j]) := by
            rw [List.getElem?_zip_eq_some]
            exact ⟨List.getElem?_eq_getElem hjp, List.getElem?_eq_getElem hjl⟩
          ihave Hpj := BigSepL.bigSepL_lookup
            (Φ := fun _ p => PlanRep (GF := GF) p.1 p.2) hz $$ Hpr
          iunfold PlanRep at Hpj
          icases Hpj with ⟨%hpj, -⟩
          ipureintro
          have e1 : x.1 = gins[j] := (List.getElem?_eq_some_iff.mp hx1).2.symm
          have e2 : x.2 = lplans[j].txIn := by
            have := (List.getElem?_eq_some_iff.mp hx2).2.symm
            simpa [_root_.PqGoose.Tx.bodyOf] using this
          obtain ⟨hp1, hp2⟩ := hgeq j hj hjp
          rw [e1, e2]
          refine ⟨?_, rfl, ?_⟩
          · rw [hp1]; exact hpj.1
          · rw [hp2]; exact hpj.2
      · iexists gouts
        isplitr
        · iexact Hos
        isplitr
        · ipureintro; exact hol
        · iExactEq Hor; rfl
    · iunfold WitsRep
      iexists gins
      isplitr
      · iexact Hins
      isplitr
      · ipureintro; omega
      · rw [show n = gins.length from hgl.symm, List.take_length]
        iexact Hws

/-- `Assemble(version, lockTime, plans, outputs)` returns what btclean's
`assemble` returns, given `WitnesserSpec` for each plan's witnesser. -/
theorem wpAssemble (Errorf : ErrorfContract GF) (R : IProp GF) (ver lkt : w32)
    (ps : GoSlice) (gplans : List pqtx.InputPlan) (lplans : List LeanScript.InputPlan)
    (os : GoSlice) (gouts : List pqtx.TxOut) (louts : List BtcLean.TxOut)
    (eNoIn eNoWit : GoInterface) (hNoIn : eNoIn ≠ interface.nil)
    (hNoWit : eNoWit ≠ interface.nil)
    (hW : ∀ k (h1 : k < gplans.length) (h2 : k < lplans.length),
      WitnesserSpec GF R gplans[k].Witnesser' lplans[k].witness) :
    {{ (isPkgInit pkg_id.fmt ∗ globalAddr pqtx.ErrNoInputs ↦□ eNoIn ∗
        globalAddr pqtx.ErrNoWitness ↦□ eNoWit ∗ □ R ∗
        ps ↦*□ gplans ∗ ⌜gplans.length = lplans.length⌝ ∗
        ([∗list] p ∈ gplans.zip lplans, PlanRep p.1 p.2) ∗
        os ↦*□ gouts ∗ ⌜gouts.length = louts.length⌝ ∗
        ([∗list] p ∈ gouts.zip louts, TxOutRep p.1 p.2) : IProp GF) }}
      (App (App (App (App (Val #(functions pqtx.Assemble [])) (Val #ver)) (Val #lkt))
        (Val #ps)) (Val #os))
    {{ (tp : Loc) (err : GoInterface), RET (PairV #tp #err);
        AssembleOut ⟨ver⟩ ⟨lkt⟩ lplans louts tp err }} :=
  wpAssembleOn Errorf R ver lkt ps gplans lplans os gouts louts eNoIn eNoWit hNoIn hNoWit
    (fun _ => True) (fun _ _ _ _ => trivial)
    (fun k h1 h2 => witnesserSpecOn_of (hW k h1 h2) _)

end

end PqGoose
end Perennial
