import PqGoose.Wire.Record
/-!
  # `pqwire.DecodeStream` is `TlvStream.decode`

  Checked claims:

  * `wpDecodeStream`: given read access to a slice holding `bs`, the
    translated `DecodeStream` returns the nil error and a slice of records
    exactly when `PqChain.Wire.TlvStream.decode` returns a stream, the Go
    records matching the Lean ones in order, type for type and value for
    value; and a non-nil error exactly when it returns nothing.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqwire.Assumptions]

-- As in btclean's stack proof: keep one-element slice literals folded so
-- that `wp_slice_literal` applies.
attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- Go records hold Lean records, one for one and in order: the types are
equal, and each Go value is a slice holding the Lean value's bytes. -/
noncomputable def RecsRep (rds : List pqwire.Record) (rs : List _root_.PqChain.Wire.TlvRecord) :
    IProp GF :=
  iprop(⌜rds.map (·.Type') = rs.map (fun r => r.type.toBitVec)⌝ ∗
    [∗list] p ∈ rds.zip rs, p.1.Value' ↦*□ ofU8 p.2.value.1)

instance RecsRep_persistent (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) : Persistent (RecsRep (GF := GF) rds rs) := by
  unfold RecsRep; infer_instance

/-- What `DecodeStream` returns, against the Lean stream decoder. -/
noncomputable def DecodeStreamOut (bs : List w8) (rsl : GoSlice) (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.TlvStream.decode (toU8 bs) with
  | some st => iprop(⌜err = interface.nil⌝ ∗ ∃ rds, rsl ↦* rds ∗ RecsRep rds st.1)
  | none => iprop(⌜err ≠ interface.nil⌝)

set_option hygiene false in
/-- The end of a loop turn that keeps the record: append it to `rs`, move `b`
to the bytes after it, and re-establish the invariant. It expects `Hrs`,
`Hcap`, `Hval`, `Hrest`, `Hvals`, `Htys`, `hty` and `hlt` in context. -/
macro "append_step" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := pqwire.Record) [rd]
  isplitr
  · ipureintro; rfl
  iintro %single ⟨Hsingle, -⟩
  wp_auto
  wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) rsl rds _ [rd]
    (DFrac.own 1) $$ [Hrs Hcap Hsingle] as %grown ⟨Hgrown, Hcap2, -⟩
  · isplitl [Hrs]
    · iexact Hrs
    isplitl [Hcap]
    · iexact Hcap
    iexact Hsingle
  try wp_auto
  wp_for_post
  iframe
  iexists rest, grown, tl, rds ++ [rd], acc ++ [r]
  iframe
  isplitr
  · iexact Hrest
  isplitr
  · iunfold RecsRep
    isplitr
    · ipureintro; simp [Htys, hty]
    have hlen : rds.length = acc.length := by simpa using congrArg List.length Htys
    rw [List.zip_append hlen, List.zip_cons_cons, List.zip_nil_left]
    iapply BigSepL.bigSepL_snoc.2
    isplitr
    · iexact Hvals
    · iexact Hval
  ipureintro
  exact _root_.PqGoose.Wire.streamInv_step _ _ _ _ _ Hinv hne hd hlt))

theorem wpDecodeStream (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List w8)
    (eShort eNon eOrd : GoInterface) (hShort : eShort ≠ interface.nil) :
    {{ (s ↦*□ bs ∗ globalAddr pqwire.ErrShort ↦□ eShort ∗
        globalAddr pqwire.ErrNonMinimal ↦□ eNon ∗ globalAddr pqwire.ErrOrder ↦□ eOrd ∗ isPkgInit pkg_id.fmt : IProp GF) }}
      (App (Val #(functions pqwire.DecodeStream [])) (Val #s))
    {{ (rsl : GoSlice) (err : GoInterface), RET (PairV #rsl #err);
        DecodeStreamOut bs rsl err }} := by
  wp_start as ⟨#Hs, #HeS, #HeN, #HeO, #Hfmt⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := pqwire.Record) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := pqwire.Record) (GF := GF)
  ihave IH : iprop(∃ (bcur rsl : GoSlice) (cur : List UInt8) (rds : List pqwire.Record)
      (acc : List _root_.PqChain.Wire.TlvRecord),
      "b" ∷ b_ptr ↦ bcur ∗ "#Hb" ∷ bcur ↦*□ ofU8 cur ∗
      "rs" ∷ rs_ptr ↦ rsl ∗ "Hrs" ∷ rsl ↦* rds ∗
      "Hcap" ∷ ownSliceCap pqwire.Record rsl (DFrac.own 1) ∗
      "#Hrep" ∷ RecsRep rds acc ∗
      "%Hinv" ∷ ⌜_root_.PqGoose.Wire.StreamInv (toU8 bs) cur acc⌝) $$ [b rs Hnil Hcap]
  · iexists s, slice.nil, toU8 bs, [], []
    rw [ofU8_toU8, show zero_val GoSlice = slice.nil from rfl]
    iframe
    isplitr
    · iexact Hs
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    isplitr
    · simp only [RecsRep, List.zip_nil_left, List.map_nil]
      isplitr
      · ipureintro; trivial
      · iapply BigSepL.bigSepL_nil.2
        iempintro
    ipureintro
    exact _root_.PqGoose.Wire.streamInv_start _
  wp_for IH
  ihave %Hlb := ownSlice_len $$ Hb
  ihave %Hwb := ownSlice_wf $$ Hb
  by_cases hc : sint.Z (W64 0) < sint.Z bcur.len
  · simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    wp_apply (wpReadRecord Errorf bcur (ofU8 cur) eShort eNon hShort) as %rd %rest %err Hout
    · isplitr; iexact Hb; isplitr; iexact HeS; isplitr; iexact HeN; iexact Hfmt
    have hne : cur ≠ [] := by
      intro h; subst h
      have := Hlb.1
      simp only [length_ofU8, List.length_nil] at this
      have h0 : sint.Z (W64 0) = 0 := rfl
      rw [show sint.nat bcur.len = (sint.Z bcur.len).toNat from rfl] at this
      omega
    cases hd : _root_.BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.TlvRecord) cur with
    | none =>
      have hd' : _root_.BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.TlvRecord)
          (toU8 (ofU8 cur)) = none := by rw [toU8_ofU8]; exact hd
      ihave %He := ReadRecordOut_none hd' $$ Hout
      cases err with
      | nil => exact absurd rfl He
      | ok ie => ?_
      wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      simp only [DecodeStreamOut,
        _root_.PqGoose.Wire.streamInv_fail _ _ _ Hinv hne hd]
      ipureintro
      exact He
    | some p =>
      obtain ⟨r, tl⟩ := p
      have hd' : _root_.BtcLean.Serialize.Codec.decode (α := _root_.PqChain.Wire.TlvRecord)
          (toU8 (ofU8 cur)) = some (r, tl) := by rw [toU8_ofU8]; exact hd
      ihave ⟨%He, #Hval, #Hrest⟩ := ReadRecordOut_some hd' $$ Hout
      obtain ⟨rfl, hty⟩ := He
      wp_auto
      iunfold RecsRep at Hrep
      icases Hrep with ⟨%Htys, #Hvals⟩
      ihave %Hlr := ownSlice_len $$ Hrs
      by_cases hr : sint.Z (W64 0) < sint.Z rsl.len
      · simp only [decide_eq_true hr]
        wp_auto
        have Hb2 : 0 ≤ sint.Z (rsl.len - W64 1) ∧ sint.Z (rsl.len - W64 1) < sint.Z rsl.len := by
          have h0 : sint.Z (W64 0) = 0 := rfl
          rw [h0] at hr
          have : sint.Z (rsl.len - W64 1) = sint.Z rsl.len - 1 := by word
          omega
        simp only [Hb2, _root_.and_self, ↓reduceIte]
        have hlast : (sint.Z (rsl.len - W64 1)).toNat < rds.length := by
          rw [Hlr.1, show sint.nat rsl.len = (sint.Z rsl.len).toNat from rfl]; omega
        obtain ⟨rdl, hrdl⟩ : ∃ y, rds[(sint.Z (rsl.len - W64 1)).toNat]? = some y :=
          ⟨_, List.getElem?_eq_getElem hlast⟩
        icases ownSlice_elem_acc (sint.Z (rsl.len - W64 1)) rdl rsl (DFrac.own 1) rds Hb2.1 hrdl
          $$ Hrs with ⟨Hel, Hback⟩
        wp_auto
        have hlenEq : rds.length = acc.length := by
          simpa using congrArg List.length Htys
        have hacc : acc ≠ [] := by
          apply List.ne_nil_of_length_pos; omega
        have hidx : (sint.Z (rsl.len - W64 1)).toNat = acc.length - 1 := by
          have h0 : sint.Z (W64 0) = 0 := rfl
          rw [h0] at hr
          have : sint.Z (rsl.len - W64 1) = sint.Z rsl.len - 1 := by word
          rw [this, ← hlenEq, Hlr.1, show sint.nat rsl.len = (sint.Z rsl.len).toNat from rfl]
          omega
        have hlastTy : rdl.Type' = (acc.getLast hacc).type.toBitVec := by
          have h1 := congrArg (·[(sint.Z (rsl.len - W64 1)).toNat]?) Htys
          simp only [List.getElem?_map, hrdl, Option.map_some] at h1
          rw [hidx, List.getLast_eq_getElem] at *
          rw [List.getElem?_eq_getElem (by omega)] at h1
          simpa using h1
        wp_if_destruct
        · simp only [Hb2, _root_.and_self, ↓reduceIte]
          wp_auto
          wp_apply wp_slice_literal (V := GoInterface)
            [eOrd, interface.mkOk go.uint64 #rd.Type', interface.mkOk go.uint64 #rdl.Type']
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
          have hle : r.type ≤ (acc.getLast hacc).type := by
            rw [hty, hlastTy] at Hif
            rw [UInt64.le_iff_toNat_le]; simpa [uint.Z] using Hif
          simp only [DecodeStreamOut,
            _root_.PqGoose.Wire.streamInv_order _ _ _ _ _ Hinv hne hd hacc hle]
          ipureintro
          exact He0
        ihave Hrs := Hback $$ Hel
        have hset : rds.set (sint.Z (rsl.len - W64 1)).toNat rdl = rds := by
          obtain ⟨hlt', heq⟩ := List.getElem?_eq_some_iff.mp hrdl
          rw [← heq]; exact List.set_getElem_self hlt'
        rw [hset]
        have hlt : ∀ hacc : acc ≠ [], (acc.getLast hacc).type < r.type := by
          intro _
          rw [hty, hlastTy] at Hif
          rw [UInt64.lt_iff_toNat_lt]; simp [uint.Z] at Hif; omega
        append_step
      have hz : rds = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [Hlr.1, show sint.nat rsl.len = (sint.Z rsl.len).toNat from rfl]
        have h0 : sint.Z (W64 0) = 0 := rfl
        rw [h0] at hr; omega
      have hacc0 : acc = [] := by
        apply List.eq_nil_of_length_eq_zero
        have := congrArg List.length Htys
        simp only [List.length_map, hz, List.length_nil] at this
        omega
      simp only [decide_eq_false hr]
      wp_auto
      have hlt : ∀ hacc : acc ≠ [], (acc.getLast hacc).type < r.type :=
        fun h => absurd hacc0 h
      append_step
  simp only [decide_eq_false hc]
  rw [if_neg (by simp)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hcur : cur = [] := by
    have := Hlb.1
    rw [length_ofU8, show sint.nat bcur.len = (sint.Z bcur.len).toNat from rfl] at this
    have h0 : sint.Z (W64 0) = 0 := rfl
    rw [h0] at hc
    apply List.eq_nil_of_length_eq_zero; omega
  subst hcur
  iapply HΦ
  simp only [DecodeStreamOut, _root_.PqGoose.Wire.streamInv_done _ _ Hinv]
  isplitr
  · ipureintro; trivial
  iexists rds
  iframe
  iexact Hrep

end

end PqGoose
end Perennial
