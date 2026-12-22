import PqGoose.Tx.Witness
/-!
  # pqtx's `LeafWitness` against the pure Go walk

  `wpLeafWitness` proves that the translated `LeafWitness(r, tree, i, m,
  ctx)` returns `goLeafWitness`, the pure statement of its loop in
  `WitnessPure`, for a tree that holds the requirement lists of an output,
  a signer that holds a keyring (`SignerSpec`), and secrets held read-only
  (`PreRep`). It needs `SpendOk`: the input index in range, which the lock
  checks read, and spent scripts under 2^62 bytes, which `SigHash` reads.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-- What a spend must meet for Go's `LeafWitness` not to panic on it: the
input index is in range of the transaction's inputs, and every spent
output's script is under 2^62 bytes. -/
def SpendOk (ctx : BtcLean.Script.SpendContext) : Prop :=
  ctx.index < ctx.tx.body.inputs.1.length ∧
    ∀ o ∈ ctx.spentOutputs, o.scriptPubKey.code.1.length < 2 ^ 62

/-- The sized secret test of `reqItems` is `findPreimage`'s. -/
theorem witPre_sized (d : List UInt8) :
    (fun x : List UInt8 => x.length == 32 && LeanScript.HashFn.sha256.apply x == d) =
      witPreTest d true := by
  funext x; simp [witPreTest, LeanScript.HashFn.apply]

/-- The unsized secret test of `reqItems` is `findPreimage`'s. -/
theorem witPre_unsized (d : List UInt8) :
    (fun x : List UInt8 => LeanScript.HashFn.sha256.apply x == d) = witPreTest d false := by
  funext x; simp [witPreTest, LeanScript.HashFn.apply]

open _root_.PqGoose.Wit in
/-- One step of Go's walk: the items of the next requirement appended. -/
theorem goItems_step {rule : BtcLean.Script.Pq.Rule} {ring : _root_.PqChain.Tx.Keyring}
    {pre : List (List UInt8)} {ctx : BtcLean.Script.SpendContext} {l : LeanScript.Pq.Leaf}
    {rs : List _root_.PqGoose.Script.Req} {j : Nat} (hj : j < rs.length) {xs : List (List UInt8)}
    (h : goItems rule ring pre ctx l (rs.take j) = some xs) :
    goItems rule ring pre ctx l (rs.take (j + 1)) =
      (reqItems (ring.item rule ctx l) pre ctx.checkLockTime ctx.checkSequence rs[j]).map
        (xs ++ ·) := by
  rw [List.take_succ_eq_append_getElem hj]
  unfold goItems at *
  rw [reqsItems_append, h]
  simp only [Option.bind_some, reqsItems, Option.map_some, List.append_nil]
  cases reqItems (ring.item rule ctx l) pre ctx.checkLockTime ctx.checkSequence rs[j] <;> rfl

open _root_.PqGoose.Wit in
/-- A walk whose prefix fails fails. -/
theorem goItems_none {rule : BtcLean.Script.Pq.Rule} {ring : _root_.PqChain.Tx.Keyring}
    {pre : List (List UInt8)} {ctx : BtcLean.Script.SpendContext} {l : LeanScript.Pq.Leaf}
    {rs : List _root_.PqGoose.Script.Req} {n : Nat}
    (h : goItems rule ring pre ctx l (rs.take n) = none) : goItems rule ring pre ctx l rs = none := by
  rw [← List.take_append_drop n rs]
  unfold goItems at *
  rw [reqsItems_append, h]
  rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
variable [bytes.Assumptions]

/-- Go slices `gs` hold the byte strings `xs`, entry by entry, read-only. -/
noncomputable def ItemsRep (gs : List GoSlice) (xs : List (List UInt8)) : IProp GF :=
  iprop(⌜gs.length = xs.length⌝ ∗ [∗list] p ∈ gs.zip xs, p.1 ↦*□ ofU8 p.2)

instance ItemsRep_persistent (gs : List GoSlice) (xs : List (List UInt8)) :
    Persistent (ItemsRep (GF := GF) gs xs) := by
  unfold ItemsRep; infer_instance

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem itemsRep_nil : ⊢ (ItemsRep (GF := GF) [] [] : IProp GF) := by
  iunfold ItemsRep
  isplitr
  · ipureintro; rfl
  rw [List.zip_nil_left]
  iapply BigSepL.bigSepL_nil.2
  itrivial

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem itemsRep_snoc (gs : List GoSlice) (xs : List (List UInt8)) (g : GoSlice)
    (x : List UInt8) :
    (ItemsRep gs xs ∗ g ↦*□ ofU8 x : IProp GF) ⊢ ItemsRep (gs ++ [g]) (xs ++ [x]) := by
  iintro ⟨#H, #Hg⟩
  iunfold ItemsRep at H
  icases H with ⟨%hl, #Hz⟩
  iunfold ItemsRep
  isplitr
  · ipureintro; simp [hl]
  rw [List.zip_append hl]
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iapply BigSepL.bigSepL_snoc.2
  isplitl []
  · iexact Hz
  iexact Hg

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem itemsRep_cons (gs : List GoSlice) (xs : List (List UInt8)) (g : GoSlice)
    (x : List UInt8) :
    (ItemsRep (g :: gs) (x :: xs) : IProp GF) ⊢ g ↦*□ ofU8 x ∗ ItemsRep gs xs := by
  unfold ItemsRep
  rw [List.zip_cons_cons]
  iintro ⟨%hl, #Hz⟩
  ihave Hz2 := (BigSepL.bigSepL_cons (Φ := fun _ (p : GoSlice × List UInt8) =>
    iprop(p.1 ↦*□ ofU8 p.2 : IProp GF)) (x := (g, x)) (xs := gs.zip xs)).1 $$ Hz
  icases Hz2 with ⟨#Hg, #Hr⟩
  isplitr
  · iexact Hg
  isplitr
  · ipureintro; simpa using hl
  iexact Hr

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem itemsRep_reverse : ∀ (gs : List GoSlice) (xs : List (List UInt8)),
    (ItemsRep gs xs : IProp GF) ⊢ ItemsRep gs.reverse xs.reverse
  | [], [] => by iintro -; simp only [List.reverse_nil]; iapply itemsRep_nil
  | g :: gs, x :: xs => by
    iintro #H
    ihave H2 := itemsRep_cons gs xs g x $$ H
    icases H2 with ⟨#Hg, #Hr⟩
    ihave Hr2 := itemsRep_reverse gs xs $$ Hr
    simp only [List.reverse_cons]
    iapply itemsRep_snoc
    isplitl []
    · iexact Hr2
    iexact Hg
  | [], _ :: _ => by
    iintro #H
    iunfold ItemsRep at H
    icases H with ⟨%hl, -⟩
    simp at hl
  | _ :: _, [] => by
    iintro #H
    iunfold ItemsRep at H
    icases H with ⟨%hl, -⟩
    simp at hl

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics] [pqtx.Assumptions]
  [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem witW8_ne {a b : Nat} (ha : a < 256) (hb : b < 256) (h : a ≠ b) : ¬ (W8 a = W8 b) := by
  intro e
  have := congrArg BitVec.toNat e
  simp [W8, BitVec.toNat_ofInt] at this
  omega

set_option hygiene false in
/-- The `ErrUnsatisfied` return inside `LeafWitness`'s loop: the two
arguments of `fmt.Errorf`, its call, the loop's exit, and the
postcondition left to prove of the error. -/
macro "wit_unsat" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := GoInterface) [_, _]
  isplitr
  · ipureintro; rfl
  iintro %args ⟨Hargs, -⟩
  try wp_auto
  wp_apply (Errorf _ _ _ _) $$ [Hargs] as %e %He0
  · iexact Hargs
  try wp_auto
  wp_for_post
  iapply HΦ))

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem sigOut_none (s : GoSlice) (err : GoInterface) :
    (SigOut none s err : IProp GF) ⊢ ⌜err ≠ interface.nil⌝ := by
  simp only [SigOut]; exact .rfl

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem sigOut_empty (s : GoSlice) (err : GoInterface) :
    (SigOut (some []) s err : IProp GF) ⊢ ⌜err ≠ interface.nil⌝ := by
  simp only [SigOut, ↓reduceIte]; exact .rfl

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem sigOut_some {sig : List UInt8} (h : sig ≠ []) (s : GoSlice) (err : GoInterface) :
    (SigOut (some sig) s err : IProp GF) ⊢ ⌜err = interface.nil⌝ ∗ s ↦*□ ofU8 sig := by
  simp only [SigOut, h, ↓reduceIte]; exact .rfl

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem itemsRep_length (gs : List GoSlice) (xs : List (List UInt8)) :
    (ItemsRep gs xs : IProp GF) ⊢ ⌜gs.length = xs.length⌝ := by
  iintro #H
  iunfold ItemsRep at H
  icases H with ⟨%hl, -⟩
  ipureintro; exact hl

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem itemsRep_lt : ∀ (gs : List GoSlice) (xs : List (List UInt8)),
    (ItemsRep gs xs : IProp GF) ⊢ ⌜∀ x ∈ xs, x.length < 2 ^ 64⌝
  | [], [] => by iintro -; ipureintro; simp
  | g :: gs, x :: xs => by
    iintro #H
    ihave H2 := itemsRep_cons gs xs g x $$ H
    icases H2 with ⟨#Hg, #Hr⟩
    ihave %h1 := ownSlice_len $$ Hg
    ihave %h2 := itemsRep_lt gs xs $$ Hr
    ipureintro
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · simp only [length_ofU8] at h1
      have : sint.Z g.len < 2 ^ 63 := by word
      rw [h1.1, show sint.nat g.len = (sint.Z g.len).toNat from rfl]
      omega
    · exact h2 y hy
  | [], _ :: _ => by
    iintro #H
    ihave %h := itemsRep_length [] _ $$ H
    simp at h
  | _ :: _, [] => by
    iintro #H
    ihave %h := itemsRep_length _ [] $$ H
    simp at h

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
theorem itemsRep_zip : ∀ (gs : List GoSlice) (es : List (BtcLean.Serialize.CountedList UInt8)),
    (ItemsRep gs (es.map Subtype.val) : IProp GF) ⊢ [∗list] q ∈ gs.zip es, q.1 ↦*□ ofU8 q.2.1
  | [], _ => by iintro -; rw [List.zip_nil_left]; iapply BigSepL.bigSepL_nil.2; itrivial
  | _ :: _, [] => by iintro -; rw [List.zip_nil_right]; iapply BigSepL.bigSepL_nil.2; itrivial
  | g :: gs, e :: es => by
    iintro #H
    simp only [List.map_cons]
    ihave H2 := itemsRep_cons gs (es.map Subtype.val) g e.1 $$ H
    icases H2 with ⟨#Hg, #Hr⟩
    ihave Hr2 := itemsRep_zip gs es $$ Hr
    rw [List.zip_cons_cons]
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (q : GoSlice × BtcLean.Serialize.CountedList UInt8) =>
      iprop(q.1 ↦*□ ofU8 q.2.1 : IProp GF))).2
    isplitl []
    · iexact Hg
    iexact Hr2

omit [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
  [bytes.Assumptions] in
/-- A slice whose entries hold byte strings holds a witness stack of them. -/
theorem witRep_of_items (ws : GoSlice) (gs : List GoSlice) (w : List (List UInt8)) :
    (ws ↦*□ gs ∗ ItemsRep gs w : IProp GF) ⊢
      ∃ st : BtcLean.WitnessStack, ⌜_root_.PqGoose.Tx.stackItems st = w⌝ ∗ WitRep ws st := by
  iintro ⟨#Hws, #Hr⟩
  ihave %hlt := itemsRep_lt gs w $$ Hr
  ihave %hgl := itemsRep_length gs w $$ Hr
  ihave %hwl := ownSlice_len $$ Hws
  have hlen : w.length < 2 ^ 64 := by
    have : sint.Z ws.len < 2 ^ 63 := by word
    rw [← hgl, hwl.1, show sint.nat ws.len = (sint.Z ws.len).toNat from rfl]
    omega
  obtain ⟨st, hst⟩ : ∃ st : BtcLean.WitnessStack, st.1.map Subtype.val = w :=
    ⟨⟨w.attach.map fun e => ⟨e.1, hlt _ e.2⟩, by simpa using hlen⟩, by simp⟩
  subst hst
  iexists st
  isplitr
  · ipureintro; rfl
  iunfold WitRep
  iexists gs
  isplitr
  · iexact Hws
  isplitr
  · ipureintro; simpa using hgl
  iapply itemsRep_zip
  iexact Hr

/-- `LeafWitness(r, tree, i, m, ctx)` returns `goLeafWitness`, the pure
statement of its loop, for a tree whose leaves hold the requirement lists
`rss` of an output `d` they match, a signer that holds the keyring `ring`,
the secrets `pre`, and a spend that meets `SpendOk`. -/
theorem wpLeafWitness (Sum : Sum256Contract GF) (Errorf : ErrorfContract GF)
    (hEq : ArrayEq32Contract (GF := GF))
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (tv : pqscript.Tree) (d : LeanScript.Pq.Output) (ks : List BtcLean.Script.Pq.LeafKind)
    (rss : List (List _root_.PqGoose.Script.Req)) (hm : _root_.PqGoose.Script.Matches rss ks d)
    (hsl : ∀ l ∈ d.leaves, l.script.length < 2 ^ 62) (hn : d.leaves.length < 2 ^ 56)
    (hrsl : ∀ rs ∈ rss, rs.length < 2 ^ 61) (i : w64) (hi0 : 0 ≤ sint.Z i)
    (mv : pqtx.Material) (Rs : IProp GF) (ring : _root_.PqChain.Tx.Keyring)
    (hsig : SignerSpec GF Rs mv.Signer' ring) (pre : List (List UInt8))
    (cv : pqtx.SpendContext) (ctx : BtcLean.Script.SpendContext) (hok : SpendOk ctx)
    (eNo eSig eU : GoInterface) (heNo : eNo ≠ interface.nil) (heSig : eSig ≠ interface.nil) :
    {{ (□ Rs ∗ LeavesOf tv ks rss ∗ PreRep mv.Preimages' pre ∗ SpendCtxRep cv ctx ∗
        globalAddr pqtx.ErrNoLeaf ↦□ eNo ∗ globalAddr pqtx.ErrSigHash ↦□ eSig ∗
        globalAddr pqtx.ErrUnsatisfied ↦□ eU ∗
        isPkgInit pkg_id.fmt ∗ isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary :
        IProp GF) }}
      (App (App (App (App (App (Val #(functions pqtx.LeafWitness [])) (Val #rv)) (Val #tv))
        (Val #i)) (Val #mv)) (Val #cv))
    {{ (ws : GoSlice) (err : GoInterface), RET (PairV #ws #err);
        WitnessOut (fun c => _root_.PqGoose.Wit.goLeafWitness rss rule d (sint.Z i).toNat ring pre c)
          ctx ws err }} := by
  wp_start as ⟨#HR, #Hleaves, #Hpre, #Hc, #HeNo, #HeS, #HeU, #Hfmt, #Hbytes, #Hbin⟩
  iunfold LeavesOf at Hleaves
  icases Hleaves with ⟨%lvs, #Hlvs, #Hrep, %hkinds⟩
  ihave %Hlvl := ownSlice_len $$ Hlvs
  obtain ⟨hscr, hks, hbal⟩ := hm
  have hrl : rss.length = d.leaves.length := by
    have := congrArg List.length hscr; simpa using this
  have hll : lvs.length = d.leaves.length := by
    have := congrArg List.length hkinds; rw [hks] at this; simpa using this
  have hpf := _root_.PqGoose.Wit.proofs_balanced (rule := rule) hbal (leafHashOf rv lvs rss)
    (fun j hj => leafHashOf_eq rv rule hr lvs ks rss d hkinds ⟨hscr, hks, hbal⟩ j hj)
  wp_auto
  rw [show sint.Z (W64 0) = 0 from rfl, decide_eq_false (show ¬ sint.Z i < 0 by omega)]
  wp_auto
  wp_if_destruct
  · iapply HΦ
    have hnone : (d.proofs rule)[(sint.Z i).toNat]? = none := by
      apply List.getElem?_eq_none
      rw [hpf.1, ← hll, Hlvl.1]
      show (sint.Z tv.Leaves'.len).toNat ≤ (sint.Z i).toNat
      omega
    simp only [WitnessOut, _root_.PqGoose.Wit.goLeafWitness, hnone]
    ipureintro; exact heNo
  have hi : sint.Z i < sint.Z tv.Leaves'.len := by omega
  set k := (sint.Z i).toNat with hkdef
  have hk : k < lvs.length := by rw [Hlvl.1]; word
  have hkd : k < d.leaves.length := by omega
  have hkr : k < rss.length := by omega
  rw [ite_eq_left ⟨hi0, hi⟩]
  wp_apply wp_load_slice_index tv.Leaves' (sint.Z i) lvs DFrac.discard lvs[k] hi0 $$ [] as -
  · isplitr
    · iexact Hlvs
    ipureintro; exact List.getElem?_eq_getElem hk
  iunfold LeavesRep at Hrep
  icases Hrep with ⟨%hlr, #Hlz⟩
  have hz : (lvs.zip rss)[k]? = some (lvs[k], rss[k]) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkr⟩
  ihave #Hlk := BigSepL.bigSepL_lookup
    (Φ := fun _ p => iprop(∃ gs, p.1.Reqs' ↦*□ gs ∗ ReqsRep gs p.2)) hz $$ Hlz
  icases Hlk with ⟨%gs, #Hgs, #Hrs⟩
  ihave %Hgsl := ownSlice_len $$ Hgs
  simp only at Hgsl
  iunfold ReqsRep at Hrs
  icases Hrs with ⟨%hgr, #Hgz⟩
  try wp_auto
  wp_apply (wp_slice_make3 (V := GoSlice) (W64 0) lvs[k].Reqs'.len ⟨le_refl 0, Hgsl.2⟩)
    as %sl0 ⟨Hsl0, Hcap0, -⟩
  try wp_auto
  rename_i req_ptr items_ptr
  set l := d.leaves[k] with hl
  set rs := rss[k] with hrs
  have hpk := hpf.2 k hkd
  have hgo_none : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none →
      _root_.PqGoose.Wit.goLeafWitness rss rule d k ring pre ctx = none := by
    intro h
    simp only [_root_.PqGoose.Wit.goLeafWitness, hpk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkr, Option.getD_some]
    rw [← hrs, ← hl, h]; rfl
  have hlk : lvs[k].Kind' = kindByte l.kind := by
    have := congrArg (·[k]?) hkinds
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, hks,
      List.getElem?_eq_getElem hkd, Option.map_some, Option.some.injEq] at this
    exact this
  have hls : _root_.PqGoose.Script.leafScript rs = l.script := by
    have := congrArg (·[k]?) hscr
    simp only [List.getElem?_map, List.getElem?_eq_getElem hkr,
      List.getElem?_eq_getElem hkd, Option.map_some, Option.some.injEq] at this
    exact this
  have hlsl : l.script.length < 2 ^ 62 := hsl l (List.getElem_mem hkd)
  ihave IH : iprop(∃ (iv : w64) (rq : pqscript.Req) (isl : GoSlice) (gis : List GoSlice)
      (xs : List (List UInt8)),
      "i" ∷ i_ptr ↦ iv ∗ "req" ∷ req_ptr ↦ rq ∗ "items" ∷ items_ptr ↦ isl ∗
      "Hit" ∷ isl ↦* gis ∗ "Hic" ∷ ownSliceCap GoSlice isl (DFrac.own 1) ∗
      "#Hirep" ∷ ItemsRep gis xs ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z lvs[k].Reqs'.len ∧
        _root_.PqGoose.Wit.goItems rule ring pre ctx l (rs.take (sint.Z iv).toNat) = some xs⌝)
      $$ [i req items Hsl0 Hcap0]
  · iexists (W64 0), _, sl0, [], []
    iframe
    isplitr
    · iapply itemsRep_nil
    ipureintro
    refine ⟨le_refl 0, Hgsl.2, ?_⟩
    simp [_root_.PqGoose.Wit.goItems, _root_.PqGoose.Wit.reqsItems]
  wp_for IH
  by_cases live : sint.Z iv < sint.Z lvs[k].Reqs'.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < gs.length := by rw [Hgsl.1]; word
    have hj' : (sint.Z iv).toNat < rs.length := by rw [← hgr]; exact hj
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index lvs[k].Reqs' (sint.Z iv) gs DFrac.discard
      gs[(sint.Z iv).toNat] Hi.1 $$ [] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact List.getElem?_eq_getElem hj
    set j := (sint.Z iv).toNat with hjdef
    have hzj : (gs.zip rs)[j]? = some (gs[j], rs[j]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
    ihave #Hrj := BigSepL.bigSepL_lookup (Φ := fun _ p => ReqRep (GF := GF) p.1 p.2) hzj $$ Hgz
    have htake : rs.take (j + 1) = rs.take j ++ [rs[j]] := List.take_succ_eq_append_getElem hj'
    have hnext : (sint.Z (iv + W64 1)).toNat = j + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z lvs[k].Reqs'.len :=
      ⟨by word, by word⟩
    have hstep := goItems_step hj' Hi.2.2
    rcases hrj : rs[j] with key | dg | dg | n | n | ⟨key, dg⟩
    · have hzj' : (gs.zip rs)[j]? = some (gs[j], .sig key) := by rw [hzj, hrj]
      ihave #Hrj := BigSepL.bigSepL_lookup (Φ := fun _ p => ReqRep (GF := GF) p.1 p.2) hzj' $$ Hgz
      iunfold ReqRep at Hrj
      icases Hrj with ⟨%hkn, #Hkey⟩
      rw [hkn]
      wp_auto
      wp_apply (wpSigItem Sum Errorf rv rule hr cv ctx hok.2 lvs[k] l gs rs hlk hls hlsl
        gs[j].Key' key mv Rs ring hsig eSig eU heSig) as %sv %err Hso
      · isplitr
        · iexact HR
        isplitr
        · iexact Hc
        isplitr
        · iexact Hgs
        isplitr
        · iunfold ReqsRep
          isplitr
          · ipureintro; exact hgr
          iexact Hgz
        isplitr
        · iexact Hkey
        isplitr
        · iexact HeS
        isplitr
        · iexact HeU
        isplitr
        · iexact Hfmt
        isplitr
        · iexact Hbytes
        iexact Hbin
      cases hit : ring.item rule ctx l key with
      | none =>
        ihave %hne := sigOut_none sv err $$ Hso
        cases err with
        | nil => exact absurd rfl hne
        | ok ie =>
        wp_auto
        wp_for_post
        iapply HΦ
        have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
          apply goItems_none (n := j + 1)
          rw [hstep, hrj]
          simp [_root_.PqGoose.Wit.reqItems, hit]
        simp only [WitnessOut, hgo_none hn]
        ipureintro; exact hne
      | some sig =>
        by_cases hs0 : sig = []
        · subst hs0
          ihave %hne := sigOut_empty sv err $$ Hso
          cases err with
          | nil => exact absurd rfl hne
          | ok ie =>
          wp_auto
          wp_for_post
          iapply HΦ
          have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
            apply goItems_none (n := j + 1)
            rw [hstep, hrj]
            simp [_root_.PqGoose.Wit.reqItems, hit]
          simp only [WitnessOut, hgo_none hn]
          ipureintro; exact hne
        · ihave Hso2 := sigOut_some hs0 sv err $$ Hso
          icases Hso2 with ⟨%he, #Hsv⟩
          subst he
          wp_auto
          wp_apply wp_slice_literal (V := GoSlice) [sv]
          isplitr
          · ipureintro; rfl
          iintro %lit ⟨Hlit, -⟩
          try wp_auto
          wp_apply (wp_slice_append (V := GoSlice) (t := go.byte.SliceType) isl gis _ _
            (DFrac.own 1)) $$ [Hit Hic Hlit] as %s' ⟨Hs', Hcap', -⟩
          · iframe
          try wp_auto
          wp_for_post
          iframe
          iexists (iv + W64 1), _, s', gis ++ [sv], xs ++ [sig]
          iframe
          isplitr
          · iapply itemsRep_snoc
            isplitl []
            · iexact Hirep
            iexact Hsv
          ipureintro
          refine ⟨hbnd.1, hbnd.2, ?_⟩
          rw [hnext, hstep, hrj]
          simp [_root_.PqGoose.Wit.reqItems, hit, hs0]
    · have hzj' : (gs.zip rs)[j]? = some (gs[j], .hash dg) := by rw [hzj, hrj]
      ihave #Hrj := BigSepL.bigSepL_lookup (Φ := fun _ p => ReqRep (GF := GF) p.1 p.2) hzj' $$ Hgz
      iunfold ReqRep at Hrj
      icases Hrj with %hkn
      obtain ⟨hkn, hdg, hdl⟩ := hkn
      wp_if_destruct
      · rw [hkn] at Hif
        exact absurd Hif (witW8_ne (a := 1) (b := 0) (by omega) (by omega) (by omega))
      rw [hkn]
      wp_auto
      try rw [decide_eq_false (witW8_ne (a := 1) (b := 2) (by omega) (by omega) (by omega))]
      try rw [decide_eq_true (rfl : (W8 2 : w8) = W8 2)]
      try wp_auto
      rw [hkn, hdg]
      try rw [decide_eq_true (rfl : (W8 1 : w8) = W8 1)]
      try rw [decide_eq_false (witW8_ne (a := 2) (b := 1) (by omega) (by omega) (by omega))]
      wp_apply (wpFindPreimage Sum hEq mv pre dg hdl true) as %xv %okv Hpo
      · iexact Hpre
      have hreq : _root_.PqGoose.Wit.reqItems (ring.item rule ctx l) pre ctx.checkLockTime
          ctx.checkSequence (.hash dg) = (pre.find? (witPreTest dg true)).map ([·]) := by
        simp only [_root_.PqGoose.Wit.reqItems, witPre_sized]
      cases hfd : pre.find? (witPreTest dg true) with
      | none =>
        iunfold PreOut at Hpo
        rw [hfd]
        icases Hpo with %hok
        subst hok
        wp_auto
        wp_apply wp_slice_literal (V := GoInterface) [_, _]
        isplitr
        · ipureintro; rfl
        iintro %args ⟨Hargs, -⟩
        try wp_auto
        wp_apply (Errorf _ _ _ _) $$ [Hargs] as %e %He0
        · iexact Hargs
        try wp_auto
        wp_for_post
        iapply HΦ
        have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
          apply goItems_none (n := j + 1)
          rw [hstep, hrj, hreq, hfd]; rfl
        simp only [WitnessOut, hgo_none hn]
        ipureintro; exact He0
      | some x =>
        iunfold PreOut at Hpo
        rw [hfd]
        icases Hpo with ⟨%hok, #Hxv⟩
        subst hok
        wp_auto
        wp_apply wp_slice_literal (V := GoSlice) [xv]
        isplitr
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        try wp_auto
        wp_apply (wp_slice_append (V := GoSlice) (t := go.byte.SliceType) isl gis _ _
          (DFrac.own 1)) $$ [Hit Hic Hlit] as %s' ⟨Hs', Hcap', -⟩
        · iframe
        try wp_auto
        wp_for_post
        iframe
        iexists (iv + W64 1), _, s', gis ++ [xv], xs ++ [x]
        iframe
        isplitr
        · iapply itemsRep_snoc
          isplitl []
          · iexact Hirep
          iexact Hxv
        ipureintro
        refine ⟨hbnd.1, hbnd.2, ?_⟩
        rw [hnext, hstep, hrj, hreq, hfd]; rfl
    · have hzj' : (gs.zip rs)[j]? = some (gs[j], .hashUnsized dg) := by rw [hzj, hrj]
      ihave #Hrj := BigSepL.bigSepL_lookup (Φ := fun _ p => ReqRep (GF := GF) p.1 p.2) hzj' $$ Hgz
      iunfold ReqRep at Hrj
      icases Hrj with %hkn
      obtain ⟨hkn, hdg, hdl⟩ := hkn
      wp_if_destruct
      · rw [hkn] at Hif
        exact absurd Hif (witW8_ne (a := 2) (b := 0) (by omega) (by omega) (by omega))
      rw [hkn]
      wp_auto
      try rw [decide_eq_false (witW8_ne (a := 1) (b := 2) (by omega) (by omega) (by omega))]
      try rw [decide_eq_true (rfl : (W8 2 : w8) = W8 2)]
      try wp_auto
      rw [hkn, hdg]
      try rw [decide_eq_true (rfl : (W8 1 : w8) = W8 1)]
      try rw [decide_eq_false (witW8_ne (a := 2) (b := 1) (by omega) (by omega) (by omega))]
      wp_apply (wpFindPreimage Sum hEq mv pre dg hdl false) as %xv %okv Hpo
      · iexact Hpre
      have hreq : _root_.PqGoose.Wit.reqItems (ring.item rule ctx l) pre ctx.checkLockTime
          ctx.checkSequence (.hashUnsized dg) = (pre.find? (witPreTest dg false)).map ([·]) := by
        simp only [_root_.PqGoose.Wit.reqItems, witPre_unsized]
      cases hfd : pre.find? (witPreTest dg false) with
      | none =>
        iunfold PreOut at Hpo
        rw [hfd]
        icases Hpo with %hok
        subst hok
        wp_auto
        wp_apply wp_slice_literal (V := GoInterface) [_, _]
        isplitr
        · ipureintro; rfl
        iintro %args ⟨Hargs, -⟩
        try wp_auto
        wp_apply (Errorf _ _ _ _) $$ [Hargs] as %e %He0
        · iexact Hargs
        try wp_auto
        wp_for_post
        iapply HΦ
        have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
          apply goItems_none (n := j + 1)
          rw [hstep, hrj, hreq, hfd]; rfl
        simp only [WitnessOut, hgo_none hn]
        ipureintro; exact He0
      | some x =>
        iunfold PreOut at Hpo
        rw [hfd]
        icases Hpo with ⟨%hok, #Hxv⟩
        subst hok
        wp_auto
        wp_apply wp_slice_literal (V := GoSlice) [xv]
        isplitr
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        try wp_auto
        wp_apply (wp_slice_append (V := GoSlice) (t := go.byte.SliceType) isl gis _ _
          (DFrac.own 1)) $$ [Hit Hic Hlit] as %s' ⟨Hs', Hcap', -⟩
        · iframe
        try wp_auto
        wp_for_post
        iframe
        iexists (iv + W64 1), _, s', gis ++ [xv], xs ++ [x]
        iframe
        isplitr
        · iapply itemsRep_snoc
          isplitl []
          · iexact Hirep
          iexact Hxv
        ipureintro
        refine ⟨hbnd.1, hbnd.2, ?_⟩
        rw [hnext, hstep, hrj, hreq, hfd]; rfl
    · have hzj' : (gs.zip rs)[j]? = some (gs[j], .older n) := by rw [hzj, hrj]
      ihave #Hrj := BigSepL.bigSepL_lookup (Φ := fun _ p => ReqRep (GF := GF) p.1 p.2) hzj' $$ Hgz
      iunfold ReqRep at Hrj
      icases Hrj with %hkn
      obtain ⟨hkn, hln⟩ := hkn
      rw [hkn]
      wp_auto
      repeat' (first
        | rw [decide_eq_false (witW8_ne (a := 3) (b := 0) (by omega) (by omega) (by omega))]
        | rw [decide_eq_false (witW8_ne (a := 3) (b := 1) (by omega) (by omega) (by omega))]
        | rw [decide_eq_false (witW8_ne (a := 3) (b := 2) (by omega) (by omega) (by omega))]
        | rw [decide_eq_false (witW8_ne (a := 3) (b := 3) (by omega) (by omega) (by omega))]
        | rw [decide_eq_true (rfl : (W8 3 : w8) = W8 3)]
        | wp_auto)
      rw [method_unfold]
      wp_auto
      rw [method_unfold]
      wp_auto
      by_cases h0 : gs[j].Lock'.n' = W32 0
      · rw [decide_eq_true h0]
        wp_auto
        wit_unsat
        have hn0 : n = 0 := by rw [← hln, h0]; rfl
        have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
          apply goItems_none (n := j + 1)
          rw [hstep, hrj]
          simp [_root_.PqGoose.Wit.reqItems, hn0]
        simp only [WitnessOut, hgo_none hn]
        ipureintro; exact He0
      · rw [decide_eq_false h0]
        wp_auto
        wp_apply (wpCheckSequence cv ctx hok.1 gs[j].Lock'.n')
        · iexact Hc
        have hn0 : n ≠ 0 := by
          rw [← hln]; intro h; apply h0; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
        rw [hln]
        cases hcs : ctx.checkSequence (n : Int)
        · wp_auto
          wit_unsat
          have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
            apply goItems_none (n := j + 1)
            rw [hstep, hrj]
            simp [_root_.PqGoose.Wit.reqItems, hcs]
          simp only [WitnessOut, hgo_none hn]
          ipureintro; exact He0
        · wp_auto
          wp_for_post
          iframe
          iexists (iv + W64 1), _, isl, gis, xs
          iframe
          isplitr
          · iexact Hirep
          ipureintro
          refine ⟨hbnd.1, hbnd.2, ?_⟩
          rw [hnext, hstep, hrj]
          simp [_root_.PqGoose.Wit.reqItems, hcs, hn0]
    · have hzj' : (gs.zip rs)[j]? = some (gs[j], .after n) := by rw [hzj, hrj]
      ihave #Hrj := BigSepL.bigSepL_lookup (Φ := fun _ p => ReqRep (GF := GF) p.1 p.2) hzj' $$ Hgz
      iunfold ReqRep at Hrj
      icases Hrj with %hkn
      obtain ⟨hkn, hln⟩ := hkn
      rw [hkn]
      wp_auto
      repeat' (first
        | rw [decide_eq_false (witW8_ne (a := 4) (b := 0) (by omega) (by omega) (by omega))]
        | rw [decide_eq_false (witW8_ne (a := 4) (b := 1) (by omega) (by omega) (by omega))]
        | rw [decide_eq_false (witW8_ne (a := 4) (b := 2) (by omega) (by omega) (by omega))]
        | rw [decide_eq_false (witW8_ne (a := 4) (b := 3) (by omega) (by omega) (by omega))]
        | rw [decide_eq_true (rfl : (W8 4 : w8) = W8 4)]
        | wp_auto)
      rw [method_unfold]
      wp_auto
      rw [method_unfold]
      wp_auto
      by_cases h0 : gs[j].Lock'.n' = W32 0
      · rw [decide_eq_true h0]
        wp_auto
        wit_unsat
        have hn0 : n = 0 := by rw [← hln, h0]; rfl
        have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
          apply goItems_none (n := j + 1)
          rw [hstep, hrj]
          simp [_root_.PqGoose.Wit.reqItems, hn0]
        simp only [WitnessOut, hgo_none hn]
        ipureintro; exact He0
      · rw [decide_eq_false h0]
        wp_auto
        wp_apply (wpCheckLockTime cv ctx hok.1 gs[j].Lock'.n')
        · iexact Hc
        have hn0 : n ≠ 0 := by
          rw [← hln]; intro h; apply h0; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
        rw [hln]
        cases hcs : ctx.checkLockTime (n : Int)
        · wp_auto
          wit_unsat
          have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
            apply goItems_none (n := j + 1)
            rw [hstep, hrj]
            simp [_root_.PqGoose.Wit.reqItems, hcs]
          simp only [WitnessOut, hgo_none hn]
          ipureintro; exact He0
        · wp_auto
          wp_for_post
          iframe
          iexists (iv + W64 1), _, isl, gis, xs
          iframe
          isplitr
          · iexact Hirep
          ipureintro
          refine ⟨hbnd.1, hbnd.2, ?_⟩
          rw [hnext, hstep, hrj]
          simp [_root_.PqGoose.Wit.reqItems, hcs, hn0]
    · have hzj' : (gs.zip rs)[j]? = some (gs[j], .sigByHash key dg) := by rw [hzj, hrj]
      ihave #Hrj := BigSepL.bigSepL_lookup (Φ := fun _ p => ReqRep (GF := GF) p.1 p.2) hzj' $$ Hgz
      iunfold ReqRep at Hrj
      icases Hrj with ⟨%hkn, #Hkey⟩
      obtain ⟨hkn, -, -⟩ := hkn
      rw [hkn]
      wp_auto
      wp_apply (wpSigItem Sum Errorf rv rule hr cv ctx hok.2 lvs[k] l gs rs hlk hls hlsl
        gs[j].Key' key mv Rs ring hsig eSig eU heSig) as %sv %err Hso
      · isplitr
        · iexact HR
        isplitr
        · iexact Hc
        isplitr
        · iexact Hgs
        isplitr
        · iunfold ReqsRep
          isplitr
          · ipureintro; exact hgr
          iexact Hgz
        isplitr
        · iexact Hkey
        isplitr
        · iexact HeS
        isplitr
        · iexact HeU
        isplitr
        · iexact Hfmt
        isplitr
        · iexact Hbytes
        iexact Hbin
      cases hit : ring.item rule ctx l key with
      | none =>
        ihave %hne := sigOut_none sv err $$ Hso
        cases err with
        | nil => exact absurd rfl hne
        | ok ie =>
        wp_auto
        wp_for_post
        iapply HΦ
        have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
          apply goItems_none (n := j + 1)
          rw [hstep, hrj]
          simp [_root_.PqGoose.Wit.reqItems, hit]
        simp only [WitnessOut, hgo_none hn]
        ipureintro; exact hne
      | some sig =>
        by_cases hs0 : sig = []
        · subst hs0
          ihave %hne := sigOut_empty sv err $$ Hso
          cases err with
          | nil => exact absurd rfl hne
          | ok ie =>
          wp_auto
          wp_for_post
          iapply HΦ
          have hn : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = none := by
            apply goItems_none (n := j + 1)
            rw [hstep, hrj]
            simp [_root_.PqGoose.Wit.reqItems, hit]
          simp only [WitnessOut, hgo_none hn]
          ipureintro; exact hne
        · ihave Hso2 := sigOut_some hs0 sv err $$ Hso
          icases Hso2 with ⟨%he, #Hsv⟩
          subst he
          wp_auto
          wp_apply wp_slice_literal (V := GoSlice) [gs[j].Key', sv]
          isplitr
          · ipureintro; rfl
          iintro %lit ⟨Hlit, -⟩
          try wp_auto
          wp_apply (wp_slice_append (V := GoSlice) (t := go.byte.SliceType) isl gis _ _
            (DFrac.own 1)) $$ [Hit Hic Hlit] as %s' ⟨Hs', Hcap', -⟩
          · iframe
          try wp_auto
          wp_for_post
          iframe
          iexists (iv + W64 1), _, s', gis ++ [gs[j].Key', sv], xs ++ [key, sig]
          iframe
          isplitr
          · rw [show gis ++ [gs[j].Key', sv] = (gis ++ [gs[j].Key']) ++ [sv] by simp,
              show xs ++ [key, sig] = (xs ++ [key]) ++ [sig] by simp]
            iapply itemsRep_snoc
            isplitl []
            · iapply itemsRep_snoc
              isplitl []
              · iexact Hirep
              iexact Hkey
            iexact Hsv
          ipureintro
          refine ⟨hbnd.1, hbnd.2, ?_⟩
          rw [hnext, hstep, hrj]
          simp [_root_.PqGoose.Wit.reqItems, hit, hs0]
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    have hiv : (sint.Z iv).toNat = rs.length := by
      rw [← hgr, Hgsl.1]
      have : sint.Z iv = sint.Z lvs[k].Reqs'.len := by omega
      rw [this]
    have hall : _root_.PqGoose.Wit.goItems rule ring pre ctx l rs = some xs := by
      have h := Hi.2.2
      rwa [hiv, List.take_length] at h
    have hxl : xs.length ≤ 2 * rs.length := _root_.PqGoose.Wit.reqsItems_length hall
    have hrsk : rs.length < 2 ^ 61 := hrsl rs (List.getElem_mem hkr)
    ihave %Hgl := ownSlice_len $$ Hit
    ihave %hgx := itemsRep_length gis xs $$ Hirep
    have hisl : sint.Z isl.len = xs.length := by
      have h1 := Hgl.1; have h2 := Hgl.2
      rw [hgx] at h1
      rw [show sint.nat isl.len = (sint.Z isl.len).toNat from rfl] at h1
      omega
    imod ownSlice_persist $$ Hit with #Hit
    wp_auto
    wp_apply (wp_slice_make3 (V := GoSlice) (W64 0) (isl.len + W64 2)
      ⟨le_refl 0, by word⟩) as %wsl0 ⟨Hw0, Hwc0, -⟩
    try wp_auto
    rw [show List.replicate 0 (zero_val GoSlice) = ([] : List GoSlice) from rfl]
    have hj0 : sint.Z (isl.len - W64 1) = xs.length - 1 := by word
    ihave IH2 : iprop(∃ (jv : w64) (wsl : GoSlice),
        "j" ∷ j_ptr ↦ jv ∗ "wit" ∷ wit_ptr ↦ wsl ∗
        "Hw" ∷ wsl ↦* (gis.drop (sint.Z jv + 1).toNat).reverse ∗
        "Hwc" ∷ ownSliceCap GoSlice wsl (DFrac.own 1) ∗
        "%Hj" ∷ ⌜-1 ≤ sint.Z jv ∧ sint.Z jv < gis.length⌝) $$ [j wit Hw0 Hwc0]
    · iexists (isl.len - W64 1), wsl0
      iframe
      have hd : (gis.drop (sint.Z (isl.len - W64 1) + 1).toNat).reverse = [] := by
        rw [hj0]; simp; omega
      rw [hd]
      isplitl [Hw0]
      · iexact Hw0
      ipureintro; omega
    wp_for IH2
    rw [show sint.Z (W64 0) = 0 from rfl]
    by_cases live2 : 0 ≤ sint.Z jv
    · simp only [decide_eq_true live2, ↓reduceIte]
      wp_auto
      set jj := (sint.Z jv).toNat with hjj
      have hjl : jj < gis.length := by omega
      rw [ite_eq_left ⟨live2, by omega⟩]
      wp_apply wp_load_slice_index isl (sint.Z jv) gis DFrac.discard gis[jj] live2 $$ [] as -
      · isplitr
        · iexact Hit
        ipureintro; exact List.getElem?_eq_getElem hjl
      try wp_auto
      wp_apply wp_slice_literal (V := GoSlice) [gis[jj]]
      isplitr
      · ipureintro; rfl
      iintro %lit ⟨Hlit, -⟩
      try wp_auto
      wp_apply (wp_slice_append (V := GoSlice) (t := go.byte.SliceType) wsl _ _ _
        (DFrac.own 1)) $$ [Hw Hwc Hlit] as %w' ⟨Hw', Hwc', -⟩
      · iframe
      try wp_auto
      wp_for_post
      iframe
      iexists (jv - W64 1), w'
      iframe
      have hdj : (sint.Z (jv - W64 1) + 1).toNat = jj := by word
      have hrev : (gis.drop (sint.Z jv + 1).toNat).reverse ++ [gis[jj]] =
          (gis.drop jj).reverse := by
        rw [List.drop_eq_getElem_cons hjl, List.reverse_cons]
        congr 3
        omega
      rw [hdj, ← hrev]
      isplitl [Hw']
      · iexact Hw'
      ipureintro; constructor <;> word
    · simp only [decide_eq_false live2, Bool.false_eq_true, ↓reduceIte]
      have hjm : sint.Z jv = -1 := by omega
      rw [hjm]
      simp only [show ((-1 : Int) + 1).toNat = 0 from rfl, List.drop_zero]
      wp_auto
      rw [method_unfold]
      wp_auto
      wp_apply (wpLeafScript lvs[k] DFrac.discard gs rs) as %so ⟨Hso, -, -⟩
      · isplitr
        · iexact Hgs
        iunfold ReqsRep
        isplitr
        · ipureintro; exact hgr
        iexact Hgz
      imod ownSlice_persist $$ Hso with #Hso
      try wp_auto
      have hsmall : ∀ rs' ∈ rss, (_root_.PqGoose.Script.leafScript rs').length < 2 ^ 62 := by
        intro rs' hmem
        have : _root_.PqGoose.Script.leafScript rs' ∈ d.leaves.map (·.script) := by
          rw [← hscr]; exact List.mem_map_of_mem hmem
        obtain ⟨l', hl', he⟩ := List.mem_map.mp this
        rw [← he]; exact hsl l' hl'
      rw [method_unfold]
      wp_auto
      wp_apply (wpProof Sum tv rv lvs rss hsmall (by omega) i hi0 (by omega)) as %po ⟨Hpo, -⟩
      · imodintro
        iunfold LeavesP
        isplitr
        · iexact Hbin
        isplitr
        · iexact Hlvs
        iunfold LeavesRep
        isplitr
        · ipureintro; exact hlr
        iexact Hlz
      imod ownSlice_persist $$ Hpo with #Hpo
      try wp_auto
      wp_apply wp_slice_literal (V := GoSlice) [so, po]
      isplitr
      · ipureintro; rfl
      iintro %lit ⟨Hlit, -⟩
      try wp_auto
      iapply wp_fupd
      wp_apply (wp_slice_append (V := GoSlice) (t := go.byte.SliceType) wsl _ _ _
        (DFrac.own 1)) $$ [Hw Hwc Hlit] as %w' ⟨Hw', -, -⟩
      · iframe
      try wp_auto
      imod ownSlice_persist $$ Hw' with #Hw'
      imodintro
      iapply HΦ
      have hkv : (Option.map (fun x => x.Kind') lvs[(sint.Z i).toNat]?).getD (W8 0) =
          kindByte l.kind := by
        rw [List.getElem?_eq_getElem hk]; simpa using hlk
      have hiz : sint.Z i = ((k : Nat) : Int) := by omega
      rw [hkv, leafVersion_kindByte rv rule hr, hll, hiz]
      have hgo : _root_.PqGoose.Wit.goLeafWitness rss rule d k ring pre ctx =
          some (xs.reverse ++ [l.script, BtcLean.Script.Pq.MerkleProof.encode
            ⟨rule.leafVersion l.kind,
              _root_.PqGoose.Script.pathRange (leafHashOf rv lvs rss) 0 d.leaves.length k⟩]) := by
        simp only [_root_.PqGoose.Wit.goLeafWitness, hpk, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkr, Option.getD_some]
        rw [← hrs, ← hl, hall]; rfl
      simp only [WitnessOut, hgo]
      isplitr
      · ipureintro; trivial
      iapply witRep_of_items w' (gis.reverse ++ [so, po])
      isplitr
      · iexact Hw'
      ihave Hrev := itemsRep_reverse gis xs $$ Hirep
      rw [show gis.reverse ++ [so, po] = (gis.reverse ++ [so]) ++ [po] by simp,
        show ∀ a b : List UInt8, xs.reverse ++ [a, b] = (xs.reverse ++ [a]) ++ [b] by simp]
      iapply itemsRep_snoc
      isplitl []
      · iapply itemsRep_snoc
        isplitl []
        · iexact Hrev
        rw [← hls]
        iexact Hso
      iexact Hpo

end

end PqGoose
end Perennial
