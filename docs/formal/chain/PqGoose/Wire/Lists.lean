import PqGoose.Wire.Values
/-!
  # The pqwire list codecs

  The list values of `pqwire/values.go` against `PqChain.Wire.Fields`: a
  list runs to the end of its TLV value and holds fewer than 2^16 entries.
  The encoders return the bytes of the Lean list's encoding, and the decoders
  return what the Lean decoder `BList.decode` returns.
-/

namespace PqGoose.Wire

open PqChain.Wire BtcLean BtcLean.Serialize

/-- `decodeMany` of the empty input is the empty list. -/
theorem decodeMany_nil {α : Type} [Codec α] : decodeMany (α := α) [] = some [] := by
  simp [decodeMany]

/-- For a codec of fixed width `n`, `decodeMany` reads one entry `e` off the
front of an input of at least `n` bytes when `e` encodes as its first `n`
bytes. -/
theorem decodeMany_fixed_step {α : Type} [Codec α] (n : Nat) (hn : 0 < n) (cur : List UInt8)
    (e : α) (he : Codec.encode e = cur.take n) (h : n ≤ cur.length) :
    decodeMany cur = (decodeMany (cur.drop n)).map (e :: ·) := by
  have hd : Codec.decode (α := α) cur = some (e, cur.drop n) := by
    have := Codec.decode_encode e (cur.drop n)
    rwa [he, List.take_append_drop] at this
  match cur, h, hd with
  | [], h, _ => simp at h; omega
  | b :: bs', h, hd =>
    rw [decodeMany, hd]
    have hlt : (List.drop n (b :: bs')).length < (b :: bs').length := by
      simp only [List.length_drop, List.length_cons]; omega
    simp only [hlt, ↓reduceIte]

/-- For a codec of fixed width `n`, `decodeMany` rejects a non-empty input
shorter than `n`. -/
theorem decodeMany_fixed_short {α : Type} [Codec α] (n : Nat)
    (hlen : ∀ a : α, (Codec.encode a).length = n) (cur : List UInt8) (h0 : cur ≠ [])
    (h : cur.length < n) : decodeMany (α := α) cur = none := by
  match cur, h0, h with
  | b :: bs', _, h =>
    rw [decodeMany]
    cases hd : Codec.decode (α := α) (b :: bs') with
    | none => rfl
    | some p =>
      obtain ⟨a, rest⟩ := p
      have := congrArg List.length (Codec.decode_canonical _ a rest hd)
      rw [List.length_append, hlen a] at this
      omega

/-- The entry of a funding nonce list that the first 166 bytes of `cur`
encode. -/
def fnOf (cur : List UInt8) (h : 166 ≤ cur.length) : FundingNonce :=
  ⟨⟨cur.take 32, by simp; omega⟩, ⟨(cur.take 166).drop 32, by simp; omega⟩⟩

/-- `fnOf` encodes as the first 166 bytes. -/
theorem fnOf_encode (cur : List UInt8) (h : 166 ≤ cur.length) :
    Codec.encode (fnOf cur h) = cur.take 166 := by
  show cur.take 32 ++ (cur.take 166).drop 32 = cur.take 166
  conv_rhs => rw [← List.take_append_drop 32 (cur.take 166)]
  rw [List.take_take, Nat.min_eq_left (by omega)]

end PqGoose.Wire

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqwire.Assumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

omit [pqwire.Assumptions] in
/-- Read access to a slice gives read access to its suffix from `lo`, with
`lo` as a natural number. -/
theorem suffix_nat (s : GoSlice) (bs : List w8) (lo : Nat) (hlo : lo < 2 ^ 63)
    (hlen : lo ≤ bs.length) :
    (s ↦*□ bs : IProp GF) ⊢ slice.slice s w8 (W64 lo) s.len ↦*□ bs.drop lo := by
  iintro #H
  ihave %Hl := ownSlice_len $$ H
  have e1 : sint.Z (W64 (lo : Int)) = lo := by word
  ihave H2 := ownSlice_suffix GF s bs (W64 lo) ⟨by omega, by
    have : (bs.length : Int) = sint.Z s.len := by rw [Hl.1]; word
    omega⟩ $$ H
  have n1 : sint.nat (W64 (lo : Int)) = lo := by
    rw [show sint.nat (W64 (lo : Int)) = (sint.Z (W64 (lo : Int))).toNat from rfl, e1]; simp
  rw [n1]
  iexact H2

/-- A Go `FundingNonce` holds a Lean one: each array holds the bytes of the
Lean part. -/
def FnRep (g : pqwire.FundingNonce) (e : _root_.PqChain.Wire.FundingNonce) : Prop :=
  g.FundingTxid'.arr = ofU8 e.fundingTxid.1 ∧ g.Nonce'.arr = ofU8 e.nonce.1

/-- `encodeFundingNonces` returns the bytes of the Lean list's encoding and
the nil error. -/
theorem wpEncodeFundingNonces (ns : GoSlice) (gs : List pqwire.FundingNonce)
    (l : _root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce)
    (h : List.Forall₂ FnRep gs l.1) :
    {{ (ns ↦*□ gs : IProp GF) }}
      (App (Val #(functions pqwire.encodeFundingNonces [])) (Val #ns))
    {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
        ⌜err = interface.nil⌝ ∗
        b ↦* ofU8 (_root_.PqChain.Wire.encodeMany l.1) ∗ ownSliceCap w8 b (DFrac.own 1) }} := by
  wp_start as #Hns
  ihave %Hl := ownSlice_len $$ Hns
  wp_auto
  have hgl : gs.length = l.1.length := h.length_eq
  have hlt : gs.length < 65536 := by have := l.2; omega
  have hnl : sint.Z ns.len = gs.length := by
    rw [Hl.1, show sint.nat ns.len = (sint.Z ns.len).toNat from rfl]; omega
  rw [decide_eq_false (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
  wp_auto
  have hmul : sint.Z (ns.len * W64 166) = gs.length * 166 := by
    have : sint.Z ns.len < 65536 := by omega
    have h0 : 0 ≤ sint.Z ns.len := Hl.2
    rw [← hnl]; word
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (ns.len * W64 166) ⟨by decide, by rw [hmul, show sint.Z (W64 0) = 0 from rfl]; omega⟩)
    as %sl0 ⟨Hsl, Hcap, -⟩
  try wp_auto
  ihave IH : iprop(∃ (iv : w64) (bcur : GoSlice),
      "i" ∷ i_ptr ↦ iv ∗ "b" ∷ b_ptr ↦ bcur ∗
      "Hsl" ∷ bcur ↦* ofU8 (_root_.PqChain.Wire.encodeMany (l.1.take (sint.Z iv).toNat)) ∗
      "Hcap" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ gs.length⌝) $$ [i b Hsl Hcap]
  · iexists W64 0, sl0
    iframe
    ipureintro
    exact ⟨le_refl 0, by simp⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z ns.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    rw [ite_eq_left ⟨Hi.1, live⟩]
    have hj : (sint.Z iv).toNat < gs.length := by omega
    have hj' : (sint.Z iv).toNat < l.1.length := by omega
    have hrep : FnRep gs[(sint.Z iv).toNat] l.1[(sint.Z iv).toNat] := by
      have := h.get hj hj'
      simpa using this
    wp_apply wp_load_slice_index ns (sint.Z iv) gs DFrac.discard gs[(sint.Z iv).toNat] Hi.1
      $$ [] as -
    · isplitr; iexact Hns; ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    imod (typedPointsto_dfractional n_ptr _).dfractional_persist (DFrac.own 1) $$ n with #Hn
    obtain ⟨h1, h2⟩ := hrep
    icases (pqwire.FundingNonce.FundingNonce_access_load_FundingTxid (GF := GF) n_ptr _
      DFrac.discard).access_strict $$ Hn with ⟨#Hf1, -⟩
    wp_apply (wpAppendArray (GF := GF) bcur _ _ 32 _ (by rw [h1]; simp))
      $$ [Hsl Hcap] as %b1 ⟨Hsl, Hcap⟩
    · iframe; iexact Hf1
    try wp_auto
    icases (pqwire.FundingNonce.FundingNonce_access_load_Nonce (GF := GF) n_ptr _
      DFrac.discard).access_strict $$ Hn with ⟨#Hf2, -⟩
    wp_apply (wpAppendArray (GF := GF) b1 _ _ 134 _ (by rw [h2]; simp))
      $$ [Hsl Hcap] as %b2 ⟨Hsl, Hcap⟩
    · iframe; iexact Hf2
    try wp_auto
    wp_for_post
    iframe
    iexists _, _
    iframe
    have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    rw [hnext, List.take_add_one, List.getElem?_eq_getElem hj']
    simp only [Option.toList_some, _root_.PqChain.Wire.encodeMany, List.flatMap_append,
      List.flatMap_singleton, ofU8_append, List.append_assoc]
    rw [h1, h2]
    rw [show BtcLean.Serialize.Codec.encode l.1[(sint.Z iv).toNat] =
      l.1[(sint.Z iv).toNat].fundingTxid.1 ++ l.1[(sint.Z iv).toNat].nonce.1 from rfl, ofU8_append]
    isplitl [Hsl]
    · iexact Hsl
    ipureintro
    constructor <;> word
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    have hall : (sint.Z iv).toNat = l.1.length := by omega
    rw [hall, List.take_length]
    iframe
    ipureintro; trivial

/-- What `decodeFundingNonces` returns against `BList.decode`: on success
the nil error and a slice of Go entries holding the Lean list, and otherwise
a non-nil error. -/
noncomputable def FnsOut (bs : List UInt8) (nsl : GoSlice) (err : GoInterface) : IProp GF :=
  match _root_.PqChain.Wire.WholeCodec.decode
      (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) bs with
  | some l => iprop(⌜err = interface.nil⌝ ∗ ∃ gs, nsl ↦*□ gs ∗ ⌜List.Forall₂ FnRep gs l.1⌝)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `decodeFundingNonces` returns what the Lean decoder returns. -/
theorem wpDecodeFundingNonces (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ s ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.decodeFundingNonces [])) (Val #s))
    {{ (nsl : GoSlice) (err : GoInterface), RET (PairV #nsl #err); FnsOut (toU8 bs) nsl err }} := by
  wp_start as ⟨#Henv, #Hs⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := pqwire.FundingNonce) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := pqwire.FundingNonce) (GF := GF)
  ihave IH : iprop(∃ (vcur nsl : GoSlice) (cur : List UInt8) (gs : List pqwire.FundingNonce)
      (acc : List _root_.PqChain.Wire.FundingNonce),
      "v" ∷ v_ptr ↦ vcur ∗ "#Hv" ∷ vcur ↦*□ ofU8 cur ∗
      "ns" ∷ ns_ptr ↦ nsl ∗ "Hns" ∷ nsl ↦* gs ∗
      "Hcap" ∷ ownSliceCap pqwire.FundingNonce nsl (DFrac.own 1) ∗
      "%Hinv" ∷ ⌜List.Forall₂ FnRep gs acc ∧
        _root_.PqChain.Wire.decodeMany (toU8 bs) =
          (_root_.PqChain.Wire.decodeMany cur).map (acc ++ ·)⌝) $$ [v ns Hnil Hcap]
  · iexists s, slice.nil, toU8 bs, [], []
    rw [ofU8_toU8, show zero_val GoSlice = slice.nil from rfl]
    iframe
    isplitr
    · iexact Hs
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    ipureintro
    refine ⟨List.Forall₂.nil, ?_⟩
    cases _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.FundingNonce) (toU8 bs) <;> rfl
  wp_for IH
  ihave %Hlv := ownSlice_len $$ Hv
  ihave %Hwv := ownSlice_wf $$ Hv
  have hcl : (cur.length : Int) = sint.Z vcur.len := by
    have := Hlv.1
    rw [length_ofU8, show sint.nat vcur.len = (sint.Z vcur.len).toNat from rfl] at this
    omega
  by_cases hc : sint.Z (W64 0) < sint.Z vcur.len
  · simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    wp_if_destruct
    · wp_apply (wpBadLen Errorf) $$ [] as %e %He
      · iexact Henv
      try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      have hshort : cur.length < 166 := by
        have : sint.Z vcur.len < 166 := by rw [show (166 : Int) = sint.Z (W64 166) from rfl]; exact Hif
        omega
      have hne : cur ≠ [] := by
        intro h0; subst h0
        simp only [List.length_nil, Nat.cast_zero] at hcl
        rw [show sint.Z (W64 0) = 0 from rfl] at hc
        omega
      have hdm : _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.FundingNonce) (toU8 bs) =
          none := by
        rw [Hinv.2, _root_.PqGoose.Wire.decodeMany_fixed_short 166
          _root_.PqChain.Wire.FundingNonce.encode_length cur hne hshort]
        rfl
      simp only [FnsOut]
      rw [show _root_.PqChain.Wire.WholeCodec.decode
          (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) (toU8 bs) =
          _root_.PqChain.Wire.BList.decode (toU8 bs) from rfl]
      simp only [_root_.PqChain.Wire.BList.decode, hdm]
      ipureintro; exact He
    · have hlong : 166 ≤ cur.length := by
        have : ¬ sint.Z vcur.len < 166 := by
          rw [show (166 : Int) = sint.Z (W64 166) from rfl]; exact Hif
        omega
      have hcap : 166 ≤ sint.Z vcur.cap := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
        rw [show sint.Z (W64 32) = 32 from rfl]; omega⟩)]
      icases (pqwire.FundingNonce.FundingNonce_access_store_FundingTxid (GF := GF) n_ptr _
        (array.mk 32 (subslice 0 32 (ofU8 cur)))).access_strict $$ n with ⟨Hfld, Hclose⟩
      wp_apply (wpCopyArray (GF := GF) _ 32 (by norm_num) _ _ (subslice 0 32 (ofU8 cur))
        (by simp [subslice]; omega)) $$ [Hfld] as %k1 Hfld
      · iframe
        iapply (window_nat vcur (ofU8 cur) 0 32 (by norm_num) (by norm_num) (by simp; omega))
        iexact Hv
      ihave n := Hclose $$ Hfld
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
        rw [show sint.Z (W64 166) = 166 from rfl]; omega⟩)]
      icases (pqwire.FundingNonce.FundingNonce_access_store_Nonce (GF := GF) n_ptr _
        (array.mk 134 (subslice 32 166 (ofU8 cur)))).access_strict $$ n with ⟨Hfld, Hclose⟩
      wp_apply (wpCopyArray (GF := GF) _ 134 (by norm_num) _ _ (subslice 32 166 (ofU8 cur))
        (by simp [subslice]; omega)) $$ [Hfld] as %k2 Hfld
      · iframe
        iapply (window_nat vcur (ofU8 cur) 32 166 (by norm_num) (by norm_num) (by simp; omega))
        iexact Hv
      ihave n := Hclose $$ Hfld
      try wp_auto
      wp_apply wp_slice_literal (V := pqwire.FundingNonce)
      isplitr
      · ipureintro; rfl
      iintro %lit ⟨Hlit, -⟩
      try wp_auto
      wp_apply (wp_slice_append (V := pqwire.FundingNonce) (t := pqwire.FundingNonce.ty) nsl gs _ _
        (DFrac.own 1)) $$ [Hns Hcap Hlit] as %nsl' ⟨Hns, Hcap, -⟩
      · iframe
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
        rw [show sint.Z (W64 166) = 166 from rfl]; omega, Hwv.2⟩)]
      try wp_auto
      wp_for_post
      iframe
      ihave #Hv' := suffix_nat vcur (ofU8 cur) 166 (by norm_num) (by simp; omega) $$ Hv
      iexists _, _, cur.drop 166, _, acc ++ [_root_.PqGoose.Wire.fnOf cur hlong]
      iframe
      rw [← ofU8_drop]
      isplitr
      · iexact Hv'
      ipureintro
      constructor
      · apply List.rel_append Hinv.1
        refine List.Forall₂.cons ?_ List.Forall₂.nil
        try simp only [List.set_cons_zero]
        constructor
        · show subslice 0 32 (ofU8 cur) = ofU8 (cur.take 32)
          simp [subslice, ofU8_take]
        · show subslice 32 166 (ofU8 cur) = ofU8 ((cur.take 166).drop 32)
          simp [subslice, ofU8_take, ofU8_drop]
      · rw [Hinv.2, _root_.PqGoose.Wire.decodeMany_fixed_step 166 (by norm_num) cur
          (_root_.PqGoose.Wire.fnOf cur hlong) (_root_.PqGoose.Wire.fnOf_encode cur hlong) hlong,
          Option.map_map]
        congr 1
        funext x
        simp
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hnil : cur = [] := by
      rw [show sint.Z (W64 0) = 0 from rfl] at hc
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hdm : _root_.PqChain.Wire.decodeMany (α := _root_.PqChain.Wire.FundingNonce) (toU8 bs) =
        some acc := by
      rw [Hinv.2, _root_.PqGoose.Wire.decodeMany_nil]; simp
    ihave %Hln := ownSlice_len $$ Hns
    have hgl : gs.length = acc.length := Hinv.1.length_eq
    have hnl : sint.Z nsl.len = gs.length := by
      rw [Hln.1, show sint.nat nsl.len = (sint.Z nsl.len).toNat from rfl]; omega
    imod ownSlice_persist $$ Hns with #Hns
    iunfold WireEnv at Henv
    icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, -, -, -, -, -, -, -, #HeT,
      -, -, -⟩
    wp_auto
    simp only [FnsOut]
    rw [show _root_.PqChain.Wire.WholeCodec.decode
        (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) (toU8 bs) =
        _root_.PqChain.Wire.BList.decode (toU8 bs) from rfl]
    simp only [_root_.PqChain.Wire.BList.decode, hdm]
    by_cases hbig : acc.length < 2 ^ 16
    · rw [decide_eq_false (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
      wp_auto
      iapply HΦ
      simp only [hbig, ↓reduceDIte]
      isplitr
      · ipureintro; trivial
      iexists gs
      isplitr
      · iexact Hns
      ipureintro; exact Hinv.1
    · rw [decide_eq_true (by rw [hnl, show sint.Z (W64 65536) = 65536 from rfl]; omega)]
      wp_auto
      iapply HΦ
      simp only [hbig, ↓reduceDIte]
      ipureintro; exact Hne.2.2

/-- `decodeFundingNonces` on the bytes of a Lean value, as the set decoders
call it on a record's value. -/
theorem wpDecodeFundingNoncesU8 (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodeFundingNonces [])) (Val #s))
    {{ (nsl : GoSlice) (err : GoInterface), RET (PairV #nsl #err); FnsOut bs nsl err }} := by
  have h := wpDecodeFundingNonces Errorf s (ofU8 bs)
  rwa [toU8_ofU8] at h

end

end PqGoose
end Perennial
