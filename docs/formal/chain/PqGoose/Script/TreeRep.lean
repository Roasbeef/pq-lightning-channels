import PqGoose.Script.LeafHash
import PqGoose.Script.LeavesPure
/-!
  # A Go `Tree` and the PqChain output it builds

  `TreeRep tv d` says the Go tree `tv` is the PqChain output `d`: its
  leaves slice, held read-only, holds leaves whose kinds and requirement
  lists give `d`'s leaves in order (`PqGoose.Script.Matches`), and `d`'s
  tree is the balanced tree over them. `RuleRep rv rule` says the Go `Rule`
  has the leaf versions and witness version of btclean's `Rule`.

  Checked claims:

  * `leafHashOf_eq`: under `RuleRep`, the leaf hash `wpLeafHash` returns
    for leaf `i` is the TapLeaf hash of leaf `i` of `d` under btclean's
    `Output.leafKey`.
  * `wpRootTreeRep`: the translated `Tree.Root` of a tree that is `d`
    returns `d.root rule`, PqChain's root.
  * `wpScriptPubKey`: the translated `Tree.ScriptPubKey` returns btclean's
    `Script.Pq.scriptPubKey` of the root `Root` returns, under a hypothesis
    on `Root`, and `wpScriptPubKeyTreeRep` discharges it: the output script
    of a tree that is `d` is `d.scriptPubKey rule`.

  Each needs `d`'s leaf scripts under 2^62 bytes, which
  `PqGoose.Script.*_small` proves for each output, and the `sha256.Sum256`
  contract, a named hypothesis.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-- The Go `LeafKind` of a leaf kind: `KindECC` is 0 and `KindPQC` is 1. -/
def kindByte : BtcLean.Script.Pq.LeafKind → w8
  | .ecc => W8 0
  | .pqc => W8 1

section
variable [GooseExts]

/-- The Go `Rule` has the leaf versions and the witness version of
btclean's rule. -/
structure RuleRep (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) : Prop where
  /-- The ECC leaf version. -/
  ecc : UInt8.ofBitVec rv.ECCLeafVersion' = rule.eccLeafVersion
  /-- The PQC leaf version. -/
  pqc : UInt8.ofBitVec rv.PQCLeafVersion' = rule.pqcLeafVersion
  /-- The witness version. -/
  witness : rv.WitnessVersion'.toNat = rule.witnessVersion

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions]

/-- The Go tree `tv` holds leaves of kinds `ks` whose requirement slices
hold `rss`, all read-only: what each builder returns. -/
noncomputable def LeavesOf (tv : pqscript.Tree) (ks : List BtcLean.Script.Pq.LeafKind)
    (rss : List (List _root_.PqGoose.Script.Req)) : IProp GF :=
  iprop(∃ lvs, tv.Leaves' ↦*□ lvs ∗ LeavesRep lvs rss ∗ ⌜lvs.map (·.Kind') = ks.map kindByte⌝)

instance LeavesOf_persistent (tv : pqscript.Tree) (ks : List BtcLean.Script.Pq.LeafKind)
    (rss : List (List _root_.PqGoose.Script.Req)) : Persistent (LeavesOf (GF := GF) tv ks rss) := by
  unfold LeavesOf; infer_instance

/-- The Go tree `tv` is the PqChain output `d`: it holds leaves that match
`d`'s leaves, in order, and `d`'s tree is the balanced tree over them. -/
noncomputable def TreeRep (tv : pqscript.Tree) (d : LeanScript.Pq.Output) : IProp GF :=
  iprop(∃ ks rss, LeavesOf tv ks rss ∗ ⌜_root_.PqGoose.Script.Matches rss ks d⌝)

instance TreeRep_persistent (tv : pqscript.Tree) (d : LeanScript.Pq.Output) :
    Persistent (TreeRep (GF := GF) tv d) := by
  unfold TreeRep; infer_instance

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
/-- Leaves that match the output make the tree the output. -/
theorem treeRep_of_leavesOf (tv : pqscript.Tree) (ks : List BtcLean.Script.Pq.LeafKind)
    (rss : List (List _root_.PqGoose.Script.Req)) (d : LeanScript.Pq.Output)
    (hm : _root_.PqGoose.Script.Matches rss ks d) :
    (LeavesOf tv ks rss : IProp GF) ⊢ TreeRep tv d := by
  iintro #H
  iunfold TreeRep
  iexists ks, rss
  isplitr
  · iexact H
  ipureintro; exact hm

/-! ## Building the representation predicates one entry at a time -/

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem reqsRep_nil : ⊢ (ReqsRep (GF := GF) [] [] : IProp GF) := by
  iunfold ReqsRep
  isplitr
  · ipureintro; rfl
  rw [List.zip_nil_left]
  iapply BigSepL.bigSepL_nil.2
  iempintro

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem reqsRep_cons (g : pqscript.Req) (gs : List pqscript.Req)
    (r : _root_.PqGoose.Script.Req) (rs : List _root_.PqGoose.Script.Req) :
    (ReqRep g r ∗ ReqsRep gs rs : IProp GF) ⊢ ReqsRep (g :: gs) (r :: rs) := by
  iunfold ReqsRep
  iintro ⟨#H1, #⟨%hl, #H2⟩⟩
  isplitr
  · ipureintro; simp [hl]
  rw [List.zip_cons_cons]
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iexact H1
  iexact H2

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem reqRep_sig (g : pqscript.Req) (k : List UInt8) (hk : g.Kind' = W8 0) :
    (g.Key' ↦*□ ofU8 k : IProp GF) ⊢ ReqRep g (.sig k) := by
  iintro #H
  iunfold ReqRep
  isplitr
  · ipureintro; exact hk
  iexact H

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem reqRep_hash (g : pqscript.Req) (d : List UInt8)
    (h : g.Kind' = W8 1 ∧ g.Digest' = array.mk 32 (ofU8 d) ∧ d.length = 32) :
    ⊢ (ReqRep g (.hash d) : IProp GF) := by
  iunfold ReqRep
  ipureintro; exact h

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem reqRep_hashUnsized (g : pqscript.Req) (d : List UInt8)
    (h : g.Kind' = W8 2 ∧ g.Digest' = array.mk 32 (ofU8 d) ∧ d.length = 32) :
    ⊢ (ReqRep g (.hashUnsized d) : IProp GF) := by
  iunfold ReqRep
  ipureintro; exact h

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem reqRep_older (g : pqscript.Req) (n : Nat) (h : g.Kind' = W8 3 ∧ g.Lock'.n'.toNat = n) :
    ⊢ (ReqRep g (.older n) : IProp GF) := by
  iunfold ReqRep
  ipureintro; exact h

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem reqRep_after (g : pqscript.Req) (n : Nat) (h : g.Kind' = W8 4 ∧ g.Lock'.n'.toNat = n) :
    ⊢ (ReqRep g (.after n) : IProp GF) := by
  iunfold ReqRep
  ipureintro; exact h

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem reqRep_sigByHash (g : pqscript.Req) (k d : List UInt8)
    (h : g.Kind' = W8 5 ∧ g.Digest' = array.mk 32 (ofU8 d) ∧ d.length = 32) :
    (g.Key' ↦*□ ofU8 k : IProp GF) ⊢ ReqRep g (.sigByHash k d) := by
  iintro #H
  iunfold ReqRep
  isplitr
  · ipureintro; exact h
  iexact H

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem leavesRep_nil : ⊢ (LeavesRep (GF := GF) [] [] : IProp GF) := by
  iunfold LeavesRep
  isplitr
  · ipureintro; rfl
  rw [List.zip_nil_left]
  iapply BigSepL.bigSepL_nil.2
  iempintro

omit [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
theorem leavesRep_cons (l : pqscript.Leaf) (ls : List pqscript.Leaf) (gs : List pqscript.Req)
    (rs : List _root_.PqGoose.Script.Req) (rss : List (List _root_.PqGoose.Script.Req)) :
    (l.Reqs' ↦*□ gs ∗ ReqsRep gs rs ∗ LeavesRep ls rss : IProp GF) ⊢
      LeavesRep (l :: ls) (rs :: rss) := by
  iunfold LeavesRep
  iintro ⟨#H1, #H2, #⟨%hl, #H3⟩⟩
  isplitr
  · ipureintro; simp [hl]
  rw [List.zip_cons_cons]
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iexists gs
    isplitr
    · iexact H1
    iexact H2
  iexact H3

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
/-- Under `RuleRep`, the version `Rule.LeafVersion` gives a kind's byte is
the rule's leaf version of the kind. -/
theorem leafVersion_kindByte (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule)
    (hr : RuleRep rv rule) (k : BtcLean.Script.Pq.LeafKind) :
    UInt8.ofBitVec (leafVersion rv (kindByte k)) = rule.leafVersion k := by
  cases k
  · simp [leafVersion, kindByte, hr.ecc, BtcLean.Script.Pq.Rule.leafVersion]
  · simp [leafVersion, kindByte, hr.pqc, BtcLean.Script.Pq.Rule.leafVersion]

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
/-- The leaf hash `wpLeafHash` returns for leaf `i` of matching lists is
the TapLeaf hash of leaf `i` of the output. -/
theorem leafHashOf_eq (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (lvs : List pqscript.Leaf) (ks : List BtcLean.Script.Pq.LeafKind)
    (rss : List (List _root_.PqGoose.Script.Req)) (d : LeanScript.Pq.Output)
    (hk : lvs.map (·.Kind') = ks.map kindByte) (hm : _root_.PqGoose.Script.Matches rss ks d)
    (i : Nat) (hi : i < d.leaves.length) :
    leafHashOf rv lvs rss i =
      BtcLean.Script.Taproot.tapLeafHash (LeanScript.Pq.Output.leafKey rule d.leaves[i]).1
        (LeanScript.Pq.Output.leafKey rule d.leaves[i]).2 := by
  obtain ⟨hs, hks, -⟩ := hm
  have hkl : ks.length = d.leaves.length := by rw [hks]; simp
  have hrl : rss.length = d.leaves.length := by
    have := congrArg List.length hs; simpa using this
  have hll : lvs.length = d.leaves.length := by
    have := congrArg List.length hk; simp at this; omega
  have hkind : (lvs[i]?.map (·.Kind')) = some (kindByte d.leaves[i].kind) := by
    have := congrArg (·[i]?) hk
    simp only [List.getElem?_map] at this
    rw [this, hks]; simp [List.getElem?_eq_getElem hi]
  have hscript : _root_.PqGoose.Script.leafScript (rss.getD i []) = d.leaves[i].script := by
    have := congrArg (·[i]?) hs
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simpa using this
  simp only [leafHashOf, leafKeyOf, hkind, Option.getD_some, hscript,
    LeanScript.Pq.Output.leafKey, leafVersion_kindByte rv rule hr]

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
/-- The root of an output whose leaves the Go lists match is `rootRange`
of the leaf hashes `wpLeafHash` returns. -/
theorem root_eq_rootRange (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule)
    (hr : RuleRep rv rule) (lvs : List pqscript.Leaf) (ks : List BtcLean.Script.Pq.LeafKind)
    (rss : List (List _root_.PqGoose.Script.Req)) (d : LeanScript.Pq.Output)
    (hk : lvs.map (·.Kind') = ks.map kindByte) (hm : _root_.PqGoose.Script.Matches rss ks d) :
    d.root rule = _root_.PqGoose.Script.rootRange (leafHashOf rv lvs rss) 0 d.leaves.length :=
  _root_.PqGoose.Script.root_balanced (LeanScript.Pq.Output.leafKey rule) hm.2.2 _
    (fun i hi => leafHashOf_eq rv rule hr lvs ks rss d hk hm i hi)

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
/-- An output whose tree is balanced over its leaves has a leaf. -/
theorem leaves_ne_nil {rss : List (List _root_.PqGoose.Script.Req)}
    {ks : List BtcLean.Script.Pq.LeafKind} {d : LeanScript.Pq.Output}
    (hm : _root_.PqGoose.Script.Matches rss ks d) : 1 ≤ d.leaves.length := by
  have h := hm.2.2
  rcases hd : d.leaves with _ | ⟨a, t⟩
  · rw [hd] at h; simp [LeanScript.TapTree.balanced, LeanScript.TapTree.build] at h
  · simp

/-- The translated `Root` of a tree that is the output `d` returns `d`'s
root under the rule the Go `Rule` stands for. -/
theorem wpRootTreeRep (Sum : Sum256Contract GF) (tv : pqscript.Tree) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (d : LeanScript.Pq.Output)
    (hsmall : ∀ l ∈ d.leaves, l.script.length < 2 ^ 62) (hn : d.leaves.length < 2 ^ 62) :
    {{ (isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗ TreeRep tv d : IProp GF) }}
      (App (Val (tv @!! pqscript.Tree.ty @!! go!"Root")) (Val #rv))
    {{ RET #(array.mk 32 (ofU8 (d.root rule)) : GoArray w8 32); True }} := by
  wp_start_folded as #Hrep
  iunfold TreeRep at Hrep
  icases Hrep with ⟨%ks, %rss, Hl, %hm⟩
  iunfold LeavesOf at Hl
  icases Hl with ⟨%lvs, #Hlvs, #Hlr, %hk⟩
  ihave %Hlen := ownSlice_len $$ Hlvs
  have hll : lvs.length = d.leaves.length := by
    have := congrArg List.length hk; rw [hm.2.1] at this; simpa using this
  have hrs : ∀ rs ∈ rss, (_root_.PqGoose.Script.leafScript rs).length < 2 ^ 62 := by
    intro rs hrs
    have : _root_.PqGoose.Script.leafScript rs ∈ d.leaves.map (·.script) := by
      rw [← hm.1]; exact List.mem_map_of_mem hrs
    obtain ⟨l, hl, he⟩ := List.mem_map.mp this
    rw [← he]; exact hsmall l hl
  have h1 := leaves_ne_nil hm
  have hlen : sint.Z tv.Leaves'.len = lvs.length := by
    have := Hlen.1
    rw [show sint.nat tv.Leaves'.len = (sint.Z tv.Leaves'.len).toNat from rfl] at this
    have := Hlen.2; omega
  wp_apply (wpRootLeaves Sum tv rv lvs rss hrs (by omega) (by omega) hlen)
  · iframe
    iunfold LeavesP
    imodintro
    isplitr
    · iexact Hpkg2
    isplitr
    · iexact Hlvs
    iexact Hlr
  rw [root_eq_rootRange rv rule hr lvs ks rss d hk hm, ← hll]
  iapply HΦ
  itrivial

omit [encoding.binary.Assumptions] [bytes.Assumptions] in
/-- The translated `ScriptPubKey` returns btclean's output script of the
root `Root` returns, given what `Root` returns. -/
theorem wpScriptPubKey (tv : pqscript.Tree) (rv : pqscript.Rule)
    (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule) (root : List UInt8)
    (hroot : root.length = 32) (P : IProp GF)
    (HR : {{ P }} (App (Val (tv @!! pqscript.Tree.ty @!! go!"Root")) (Val #rv))
      {{ RET #(array.mk 32 (ofU8 root) : GoArray w8 32); True }}) :
    {{ P }}
      (App (Val (tv @!! pqscript.Tree.ty @!! go!"ScriptPubKey")) (Val #rv))
    {{ (s : GoSlice), RET #s; s ↦* ofU8 (BtcLean.Script.Pq.scriptPubKey rule root) }} := by
  wp_start_folded as HP
  rw [method_unfold]
  wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply HR $$ [HP]
  · iexact HP
  try wp_auto
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 34) (by decide)) as %sl ⟨Hsl, Hcap, -⟩
  try wp_auto
  wp_apply wp_slice_literal (V := w8) [_]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  try wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) _ _ _ _ (DFrac.own 1))
    $$ [Hsl Hcap Hlit] as %sb ⟨Hb, Hbc, -⟩
  · iframe
  try wp_auto
  rw [slice_arrayIndexRef_zero32]
  ihave Hsr := slice_array (GF := GF) root_ptr 32 (array.mk 32 (ofU8 root)) (by simp [hroot]) $$ root
  wp_apply (wpAppendPush _ _ _ _ (DFrac.own 1)) $$ [Hb Hbc Hsr] as %s2 ⟨Hb, -, -⟩
  · iframe
  try wp_auto
  have hv : W8 80 + rv.WitnessVersion' = (UInt8.ofNat (0x50 + rule.witnessVersion)).toBitVec := by
    rw [← hr.witness]
    apply BitVec.eq_of_toNat_eq
    simp [W8, UInt8.toBitVec_ofNat]
  have e : List.replicate 0 (zero_val w8) ++ [W8 80 + rv.WitnessVersion'] ++
      ofU8 (LeanScript.encodeToken (LeanScript.pushToken (toU8 (array.mk 32 (ofU8 root) :
        GoArray w8 32).arr))) = ofU8 (BtcLean.Script.Pq.scriptPubKey rule root) := by
    have ha : (array.mk 32 (ofU8 root) : GoArray w8 32).arr = ofU8 root := rfl
    rw [ha, toU8_ofU8]
    simp only [List.replicate_zero, List.nil_append, LeanScript.encodeToken,
      LeanScript.pushToken, hroot, BtcLean.Script.Pq.scriptPubKey, ofU8, List.map_cons,
      List.singleton_append, hv]
    rfl
  rw [e]
  iapply HΦ
  iexact Hb

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions] in
/-- An output's root is 32 bytes. -/
theorem root_length (d : LeanScript.Pq.Output) (rule : BtcLean.Script.Pq.Rule) :
    (d.root rule).length = 32 := by
  unfold LeanScript.Pq.Output.root
  cases d.tree with
  | leaf a =>
    simp [LeanScript.TapTree.root, BtcLean.Script.Taproot.tapLeafHash,
      BtcLean.Secp256k1.taggedHash, BtcLean.Sha256.sha256_length]
  | branch l r => exact BtcLean.Script.Taproot.tapBranchHash_length _ _

/-- The translated `ScriptPubKey` of a tree that is the output `d` returns
`d`'s output script under the rule the Go `Rule` stands for. -/
theorem wpScriptPubKeyTreeRep (Sum : Sum256Contract GF) (tv : pqscript.Tree)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (d : LeanScript.Pq.Output) (hsmall : ∀ l ∈ d.leaves, l.script.length < 2 ^ 62)
    (hn : d.leaves.length < 2 ^ 62) :
    {{ (isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary ∗ TreeRep tv d : IProp GF) }}
      (App (Val (tv @!! pqscript.Tree.ty @!! go!"ScriptPubKey")) (Val #rv))
    {{ (s : GoSlice), RET #s; s ↦* ofU8 (d.scriptPubKey rule) }} :=
  wpScriptPubKey tv rv rule hr (d.root rule) (root_length d rule) _
    (wpRootTreeRep Sum tv rv rule hr d hsmall hn)

end

end PqGoose
end Perennial
