import PqGoose.Tx.CodecPure
import PqGoose.Script.Leaf
import PqChain.Tx.Build
/-!
  # pqtx's serializers against btclean's transaction codecs

  Package `pqtx` serializes transactions by hand, with `appendCompactSize`,
  `appendVarBytes`, `appendOutPoint`, `appendTxOut` and `appendBody`. These
  specs say each one appends the bytes of btclean's codec for the value the
  Go value holds, and so that `SerializeNoWitness`, `Serialize`, `TxID`,
  `Weight` and `VSize` return btclean's body encoding, transaction
  encoding, txid, and `PqChain.Tx`'s weight and virtual size.

  How a Go value holds a btclean value:

  * `OutPointRep`, `TxInRep`: equal fields. A `TxIn` has an empty
    `scriptSig`, the only kind pqtx writes.
  * `TxOutRep`, `TxBodyRep`: equal integers, and every byte slice held
    read-only (`↦*□`), entry by entry.
  * `WitsRep`: each input's witness slice holds the witness stack at its
    index, each item read-only.

  Checked claims:

  * `wpTxAppendCompactSize`, `wpAppendVarBytes`, `wpAppendOutPoint`,
    `wpAppendTxOut`, `wpAppendBody`: each appends btclean's encoding.
  * `wpSerializeNoWitness`: `Codec.encode` of the body.
  * `wpTxID`: `TxBody.txid` of the body, under the `Sum256` contract.
  * `wpSerialize`: the BIP 144 bytes of a body and its witness stacks, and
    `wpSerializeSegwit`: `Codec.encode` of a `Tx.segwit`. Go writes the
    marker and flag whatever the witnesses. btclean's codec writes them
    only when some witness is non-empty, so for a transaction whose
    witnesses are all empty `wpSerialize` states Go's bytes and no spec
    ties them to a btclean `Tx`.
  * `wpWeightSegwit`: `PqChain.Tx.weight` modulo 2^64; `wpVSizeSegwit`:
    `PqChain.Tx.vsize` for a weight under 2^62.

  `SigHash` is in `Tx/SigHash.lean`. Not covered here: the builders in
  `channel.go` and `witness.go`. `Build.lean`, `Assemble.lean` and
  `Spend.lean` prove some of the builders; the vectors under
  `testdata/vectors` tie the rest.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqtx.Assumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- pqtx's `appendCompactSize` appends btclean's `CompactSize.encode`, as
pqscript's does. -/
theorem wpTxAppendCompactSize (s : GoSlice) (bs : List w8) (n : w64) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(functions pqtx.appendCompactSize [])) (Val #s)) (Val #n))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (BtcLean.CompactSize.encode ⟨n⟩)) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  compact_size_body

/-- `appendVarBytes(b, d)` appends `d`'s CompactSize length and its bytes,
the encoding btclean gives a script. -/
theorem wpAppendVarBytes (s : GoSlice) (bs : List w8) (d : GoSlice) (ds : List w8) (dq : DFrac) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗
        d ↦*{dq} ds : IProp GF) }}
      (App (App (Val #(functions pqtx.appendVarBytes [])) (Val #s)) (Val #d))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (BtcLean.CompactSize.encode (UInt64.ofNat ds.length) ++ toU8 ds)) ∗
        ownSliceCap w8 s' (DFrac.own 1) ∗ d ↦*{dq} ds }} := by
  wp_start as ⟨Hs, Hcap, Hd⟩
  ihave %Hlen := ownSlice_len $$ Hd
  ihave %Hwf := ownSlice_wf $$ Hd
  wp_auto
  wp_apply (wpTxAppendCompactSize s bs d.len) $$ [Hs Hcap] as %s1 ⟨Hs1, Hcap1⟩
  · iframe
  try wp_auto
  wp_apply (wp_slice_append_dfrac (V := w8) (t := go.byte) s1 _ (DFrac.own 1) d ds dq)
    $$ [Hs1 Hcap1 Hd] as %s2 ⟨Hs2, Hcap2, Hd⟩
  · iframe
    ipureintro; exact DFrac.valid_own_one
  try wp_auto
  have hcs : (⟨d.len⟩ : UInt64) = UInt64.ofNat ds.length := by
    apply UInt64.toNat_inj.mp
    have h2 : uint.Z d.len = sint.Z d.len := by have := Hwf.1; word
    have h3 : (d.len.toNat : Int) = ds.length := by
      rw [Hlen.1, show sint.nat d.len = (sint.Z d.len).toNat from rfl, ← h2]
      simp [uint.Z]
    rw [UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega),
      UInt64.toNat_ofBitVec]
    omega
  iapply HΦ
  rw [hcs, ofU8_append, ofU8_toU8, List.append_assoc]
  iframe

/-- A Go `OutPoint` holds a btclean outpoint. -/
def OutPointRep (g : pqtx.OutPoint) (o : BtcLean.OutPoint) : Prop :=
  g.Txid' = array.mk 32 (ofU8 o.txid.1) ∧ g.Vout' = o.vout.toBitVec

/-- `appendOutPoint(b, p)` appends btclean's encoding of the outpoint. -/
theorem wpAppendOutPoint (s : GoSlice) (bs : List w8) (g : pqtx.OutPoint) (o : BtcLean.OutPoint)
    (h : OutPointRep g o) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(functions pqtx.appendOutPoint [])) (Val #s)) (Val #g))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (BtcLean.Serialize.Codec.encode o)) ∗ ownSliceCap w8 s' (DFrac.own 1) }} := by
  wp_start as ⟨Hs, Hcap⟩
  wp_auto
  obtain ⟨ht, hv⟩ := h
  have hl : (ofU8 o.txid.1).length = 32 := by simp [o.txid.2]
  icases (pqtx.OutPoint.OutPoint_access_load_Txid (GF := GF) p_ptr g (DFrac.own 1)).access_strict
    $$ p with ⟨Ht, Hclose⟩
  rw [slice_arrayIndexRef_zero32, ht]
  ihave Hst := slice_array (GF := GF) _ 32 (array.mk 32 (ofU8 o.txid.1)) (by simp [hl]) $$ Ht
  wp_apply (wp_slice_append (V := w8) (t := go.byte) s bs _ _ (DFrac.own 1))
    $$ [Hs Hcap Hst] as %s1 ⟨Hs1, Hcap1, Hst⟩
  · iframe
  ihave Ht := array_of_slice (GF := GF) _ _ $$ Hst
  ihave p := Hclose $$ [Ht]
  · rw [← ht]; iexact Ht
  try wp_auto
  wp_apply (wpLittleEndianAppendUint32 s1 _ _) $$ [Hs1 Hcap1] as %s2 ⟨Hs2, Hcap2⟩
  · iframe
  try wp_auto
  iapply HΦ
  have e : ofU8 (BtcLean.Serialize.Codec.encode o.vout) = _ :=
    _root_.Perennial.PqGoose.encode_u32 o.vout.toBitVec
  rw [_root_.Perennial.PqGoose.encode_outPoint, ofU8_append, ← List.append_assoc, e, ← hv]
  iframe

/-- A Go `TxOut` holds a btclean output: its value, and its script held
read-only. -/
noncomputable def TxOutRep (g : pqtx.TxOut) (o : BtcLean.TxOut) : IProp GF :=
  iprop(⌜g.Value' = o.value.toBitVec⌝ ∗ g.Script' ↦*□ ofU8 o.scriptPubKey.code.1)

instance TxOutRep_persistent (g : pqtx.TxOut) (o : BtcLean.TxOut) :
    Persistent (TxOutRep (GF := GF) g o) := by
  unfold TxOutRep; infer_instance

/-- `appendTxOut(b, o)` appends btclean's encoding of the output. -/
theorem wpAppendTxOut (s : GoSlice) (bs : List w8) (g : pqtx.TxOut) (o : BtcLean.TxOut) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗
        TxOutRep g o : IProp GF) }}
      (App (App (Val #(functions pqtx.appendTxOut [])) (Val #s)) (Val #g))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (BtcLean.Serialize.Codec.encode o)) ∗ ownSliceCap w8 s' (DFrac.own 1) }} := by
  wp_start as ⟨Hs, Hcap, Hrep⟩
  iunfold TxOutRep at Hrep
  icases Hrep with ⟨%hv, #Hsc⟩
  wp_auto
  wp_apply (wpLittleEndianAppendUint64 s _ _) $$ [Hs Hcap] as %s1 ⟨Hs1, Hcap1⟩
  · iframe
  try wp_auto
  wp_apply (wpAppendVarBytes s1 _ g.Script' _ DFrac.discard) $$ [Hs1 Hcap1] as %s2 ⟨Hs2, Hcap2, -⟩
  · iframe; iexact Hsc
  try wp_auto
  iapply HΦ
  have e : ofU8 (BtcLean.Serialize.Codec.encode o.value) = _ :=
    _root_.Perennial.PqGoose.encode_u64 o.value.toBitVec
  rw [_root_.Perennial.PqGoose.encode_txOut, _root_.Perennial.PqGoose.encode_script, hv]
  simp only [ofU8_append, toU8_ofU8, length_ofU8]
  rw [e, List.append_assoc]
  iframe

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [encoding.binary.Assumptions]
  [pqtx.Assumptions] in
/-- A slice's length as the `UInt64` btclean counts it with. -/
theorem len_u64 (s : GoSlice) (n : Nat) (h1 : n = sint.nat s.len) (h2 : 0 ≤ sint.Z s.len) :
    (⟨s.len⟩ : UInt64) = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  have h3 : uint.Z s.len = sint.Z s.len := by word
  have h4 : (s.len.toNat : Int) = n := by
    rw [h1, show sint.nat s.len = (sint.Z s.len).toNat from rfl, ← h3]
    simp [uint.Z]
  rw [UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega),
    UInt64.toNat_ofBitVec]
  omega

/-- A Go `TxIn` holds a btclean input with an empty `scriptSig`, the only
kind pqtx writes. -/
def TxInRep (g : pqtx.TxIn) (i : BtcLean.TxIn) : Prop :=
  OutPointRep g.PrevOut' i.prevout ∧ i.scriptSig.code.1 = [] ∧ g.Sequence' = i.sequence.toBitVec

/-- A Go `Tx` holds a btclean body: version and lock time, and its input and
output slices held read-only, entry by entry. -/
noncomputable def TxBodyRep (tv : pqtx.Tx) (b : BtcLean.TxBody) : IProp GF :=
  iprop(⌜tv.Version' = b.version.toBitVec ∧ tv.LockTime' = b.lockTime.toBitVec⌝ ∗
    (∃ gins, tv.Inputs' ↦*□ gins ∗ ⌜gins.length = b.inputs.1.length⌝ ∗
      [∗list] p ∈ gins.zip b.inputs.1, ⌜TxInRep p.1 p.2⌝) ∗
    (∃ gouts, tv.Outputs' ↦*□ gouts ∗ ⌜gouts.length = b.outputs.1.length⌝ ∗
      [∗list] p ∈ gouts.zip b.outputs.1, TxOutRep p.1 p.2))

instance TxBodyRep_persistent (tv : pqtx.Tx) (b : BtcLean.TxBody) :
    Persistent (TxBodyRep (GF := GF) tv b) := by
  unfold TxBodyRep; infer_instance

-- The linter misses that `irename` changes the name of a hypothesis.
set_option linter.unusedTactic false in
/-- `t.appendBody(b)` appends btclean's encodings of the input and output
vectors, the part of the body between the version and the lock time. -/
theorem wpAppendBody (tp : Loc) (tv : pqtx.Tx) (b : BtcLean.TxBody)
    (s : GoSlice) (bs : List w8) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ □ typedPointsto tp tv DFrac.discard ∗ □ TxBodyRep tv b ∗
        s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType pqtx.Tx.ty @!! go!"appendBody")) (Val #s))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (BtcLean.Serialize.Codec.encode b.inputs ++
          BtcLean.Serialize.Codec.encode b.outputs)) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  wp_start as ⟨#Htp, #Hrep, Hs, Hcap⟩
  icases (pqtx.Tx.Tx_access_load_Inputs (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hin, -⟩
  icases (pqtx.Tx.Tx_access_load_Outputs (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hout, -⟩
  iunfold TxBodyRep at Hrep
  icases Hrep with ⟨%hvl, ⟨%gins, #Hgins, %hgl, #Hgis⟩, ⟨%gouts, #Hgouts, %hol, #Hgos⟩⟩
  ihave %Hil := ownSlice_len $$ Hgins
  ihave %Hol := ownSlice_len $$ Hgouts
  wp_auto
  wp_apply (wpTxAppendCompactSize s bs tv.Inputs'.len) $$ [Hs Hcap] as %s1 ⟨Hs1, Hcap1⟩
  · iframe
  try wp_auto
  rw [len_u64 _ _ Hil.1 Hil.2, hgl]
  irename «in» => Hinv
  set ins := b.inputs.1 with hins
  ihave IH : iprop(∃ (iv : w64) (bcur : GoSlice) (inv : pqtx.TxIn),
      "Hiv" ∷ i_ptr ↦ iv ∗ "Hbv" ∷ b_ptr ↦ bcur ∗ "Hinv" ∷ in_ptr ↦ inv ∗
      "Hb" ∷ bcur ↦* (bs ++ ofU8 (BtcLean.CompactSize.encode (UInt64.ofNat ins.length)) ++
        ofU8 ((ins.take (sint.Z iv).toNat).flatMap BtcLean.Serialize.Codec.encode)) ∗
      "Hbc" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z tv.Inputs'.len⌝) $$ [i b Hinv Hs1 Hcap1]
  · iexists _, _, _
    iframe
    rw [show sint.Z (W64 0) = 0 from rfl]
    simp only [Int.toNat_zero, List.take_zero, List.flatMap_nil, ofU8, List.map_nil,
      List.append_nil]
    iframe
    ipureintro
    exact ⟨le_refl 0, Hil.2⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z tv.Inputs'.len
  · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z tv.Inputs'.len :=
      ⟨by word, by word⟩
    simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < gins.length := by rw [Hil.1]; word
    have hj' : (sint.Z iv).toNat < ins.length := by rw [← hgl]; exact hj
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index tv.Inputs' (sint.Z iv) gins DFrac.discard gins[(sint.Z iv).toNat]
      Hi.1 $$ [] as -
    · isplitr
      · iexact Hgins
      ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    have hz : (gins.zip ins)[(sint.Z iv).toNat]? =
        some (gins[(sint.Z iv).toNat], ins[(sint.Z iv).toNat]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
    ihave %hr := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(⌜TxInRep p.1 p.2⌝)) hz $$ Hgis
    obtain ⟨hop, hss, hseq⟩ := hr
    wp_apply (wpAppendOutPoint bcur _ _ _ hop) $$ [Hb Hbc] as %s1 ⟨Hs1, Hc1⟩
    · iframe
    try wp_auto
    ihave Hnil := ownSlice_nil (V := w8) (dq := DFrac.own 1)
    wp_apply (wpAppendVarBytes s1 _ slice.nil [] (DFrac.own 1)) $$ [Hs1 Hc1 Hnil] as %s2 ⟨Hs2, Hc2, -⟩
    · iframe; iexact Hnil
    try wp_auto
    wp_apply (wpLittleEndianAppendUint32 s2 _ _) $$ [Hs2 Hc2] as %s3 ⟨Hs3, Hc3⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    rw [hnext, _root_.Perennial.PqGoose.flatMap_take_succ ins _ hj',
      _root_.Perennial.PqGoose.encode_txIn_empty _ hss, ← hseq]
    simp only [List.append_assoc]
    iframe
    ipureintro
    exact hbnd
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    have hend : (sint.Z iv).toNat = ins.length := by rw [← hgl, Hil.1]; word
    rw [hend, List.take_length] at *
    wp_auto
    wp_apply (wpTxAppendCompactSize bcur _ tv.Outputs'.len) $$ [Hb Hbc] as %o1 ⟨Ho1, Hoc1⟩
    · iframe
    try wp_auto
    rw [len_u64 _ _ Hol.1 Hol.2, hol]
    irename o => Hov
    set outs := b.outputs.1 with houts
    set pre := bs ++ ofU8 (BtcLean.CompactSize.encode (UInt64.ofNat ins.length)) ++
      ofU8 (List.flatMap BtcLean.Serialize.Codec.encode ins) with hpre
    ihave IH2 : iprop(∃ (iv : w64) (bcur : GoSlice) (ov : pqtx.TxOut),
        "Hiv" ∷ i_ptr ↦ iv ∗ "Hbv" ∷ b_ptr ↦ bcur ∗ "Hov" ∷ o_ptr ↦ ov ∗
        "Hb" ∷ bcur ↦* (pre ++ ofU8 (BtcLean.CompactSize.encode (UInt64.ofNat outs.length)) ++
          ofU8 ((outs.take (sint.Z iv).toNat).flatMap BtcLean.Serialize.Codec.encode)) ∗
        "Hbc" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z tv.Outputs'.len⌝) $$ [i Hbv Hov Ho1 Hoc1]
    · iexists _, _, _
      iframe
      rw [show sint.Z (W64 0) = 0 from rfl]
      simp only [Int.toNat_zero, List.take_zero, List.flatMap_nil, ofU8, List.map_nil,
        List.append_nil]
      iframe
      ipureintro
      exact ⟨le_refl 0, Hol.2⟩
    wp_for IH2
    by_cases live2 : sint.Z iv < sint.Z tv.Outputs'.len
    · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
      have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z tv.Outputs'.len :=
        ⟨by word, by word⟩
      simp only [decide_eq_true live2, ↓reduceIte]
      wp_auto
      have hj : (sint.Z iv).toNat < gouts.length := by rw [Hol.1]; word
      have hj' : (sint.Z iv).toNat < outs.length := by rw [← hol]; exact hj
      rw [ite_eq_left ⟨Hi.1, live2⟩]
      wp_apply wp_load_slice_index tv.Outputs' (sint.Z iv) gouts DFrac.discard
        gouts[(sint.Z iv).toNat] Hi.1 $$ [] as -
      · isplitr
        · iexact Hgouts
        ipureintro; exact List.getElem?_eq_getElem hj
      try wp_auto
      have hz : (gouts.zip outs)[(sint.Z iv).toNat]? =
          some (gouts[(sint.Z iv).toNat], outs[(sint.Z iv).toNat]) := by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
      ihave #Hr := BigSepL.bigSepL_lookup (Φ := fun _ p => TxOutRep (GF := GF) p.1 p.2) hz $$ Hgos
      wp_apply (wpAppendTxOut bcur _ _ _) $$ [Hb Hbc Hr] as %o2 ⟨Ho2, Hoc2⟩
      · iframe; iexact Hr
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      rw [hnext, _root_.Perennial.PqGoose.flatMap_take_succ outs _ hj']
      simp only [List.append_assoc]
      iframe
      ipureintro
      exact hbnd
    · simp only [decide_eq_false live2, Bool.false_eq_true, ↓reduceIte]
      have hend : (sint.Z iv).toNat = outs.length := by rw [← hol, Hol.1]; word
      rw [hend, List.take_length] at *
      wp_auto
      iapply HΦ
      rw [_root_.Perennial.PqGoose.encode_countedList, _root_.Perennial.PqGoose.encode_countedList]
      simp only [ofU8_append, List.append_assoc, hpre] at *
      iframe

/-- `t.SerializeNoWitness()` returns btclean's encoding of the body, the
bytes the txid commits to. -/
theorem wpSerializeNoWitness (tp : Loc) (tv : pqtx.Tx) (b : BtcLean.TxBody) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ □ typedPointsto tp tv DFrac.discard ∗
        □ TxBodyRep tv b : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType pqtx.Tx.ty @!! go!"SerializeNoWitness")) (Val #()))
    {{ (s' : GoSlice), RET #s';
        s' ↦* ofU8 (BtcLean.Serialize.Codec.encode b) ∗ ownSliceCap w8 s' (DFrac.own 1) }} := by
  rw [method_unfold]
  wp_start as ⟨#Htp, #Hrep⟩
  ihave #Hrep' := Hrep
  iunfold TxBodyRep at Hrep'
  icases Hrep' with ⟨%hvl, -, -⟩
  icases (pqtx.Tx.Tx_access_load_Version (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hver, -⟩
  icases (pqtx.Tx.Tx_access_load_LockTime (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hlt, -⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hnc := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply (wpLittleEndianAppendUint32 slice.nil [] _) $$ [Hnil Hnc] as %s1 ⟨Hs1, Hc1⟩
  · iframe; isplitl; iexact Hnil; iexact Hnc
  try wp_auto
  wp_apply (wpAppendBody tp tv b s1 _) $$ [Hs1 Hc1] as %s2 ⟨Hs2, Hc2⟩
  · iframe
    isplitl
    · imodintro; iexact Htp
    · imodintro; iexact Hrep
  try wp_auto
  wp_apply (wpLittleEndianAppendUint32 s2 _ _) $$ [Hs2 Hc2] as %s3 ⟨Hs3, Hc3⟩
  · iframe
  try wp_auto
  iapply HΦ
  have e1 : ofU8 (BtcLean.Serialize.Codec.encode b.version) = _ :=
    _root_.Perennial.PqGoose.encode_u32 b.version.toBitVec
  have e2 : ofU8 (BtcLean.Serialize.Codec.encode b.lockTime) = _ :=
    _root_.Perennial.PqGoose.encode_u32 b.lockTime.toBitVec
  rw [_root_.Perennial.PqGoose.encode_body]
  simp only [ofU8_append]
  rw [e1, e2, ← hvl.1, ← hvl.2]
  simp only [List.nil_append, List.append_assoc]
  iframe

/-- `t.TxID()` returns btclean's `TxBody.txid` of the body. -/
theorem wpTxID (Sum : Sum256Contract GF) (tp : Loc) (tv : pqtx.Tx) (b : BtcLean.TxBody) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ □ typedPointsto tp tv DFrac.discard ∗
        □ TxBodyRep tv b : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType pqtx.Tx.ty @!! go!"TxID")) (Val #()))
    {{ RET #(array.mk 32 (ofU8 b.txid.1) : GoArray w8 32); True }} := by
  rw [method_unfold]
  wp_start as ⟨#Htp, #Hrep⟩
  wp_auto
  wp_apply (wpSerializeNoWitness tp tv b) $$ [] as %s1 ⟨Hs1, -⟩
  · iframe
    isplitl
    · imodintro; iexact Htp
    · imodintro; iexact Hrep
  wp_apply (Sum s1 _ (DFrac.own 1)) $$ [Hs1] as -
  · iexact Hs1
  try wp_auto
  rw [slice_arrayIndexRef_zero32]
  set h1 := BtcLean.Sha256.sha256 (toU8 (ofU8 (BtcLean.Serialize.Codec.encode b))) with hh1
  have hl : h1.length = 32 := BtcLean.Sha256.sha256_length _
  ihave Hsf := slice_array (GF := GF) _ 32 (array.mk 32 (ofU8 h1)) (by simp [hl]) $$ first
  wp_apply (Sum _ _ (DFrac.own 1)) $$ [Hsf] as -
  · iexact Hsf
  try wp_auto
  have ht : (array.mk 32 (ofU8 h1) : GoArray w8 32).arr = ofU8 h1 := rfl
  rw [ht, toU8_ofU8, hh1, toU8_ofU8]
  have hid : (b.txid.1 : List UInt8) =
      BtcLean.Sha256.sha256 (BtcLean.Sha256.sha256 (BtcLean.Serialize.Codec.encode b)) := rfl
  rw [hid]
  iapply HΦ
  ipureintro; trivial

/-- A Go witness slice holds a btclean witness stack: each item's bytes,
held read-only. -/
noncomputable def WitRep (w : GoSlice) (st : BtcLean.WitnessStack) : IProp GF :=
  iprop(∃ items : List GoSlice, w ↦*□ items ∗ ⌜items.length = st.1.length⌝ ∗
    [∗list] q ∈ items.zip st.1, q.1 ↦*□ ofU8 q.2.1)

instance WitRep_persistent (w : GoSlice) (st : BtcLean.WitnessStack) :
    Persistent (WitRep (GF := GF) w st) := by
  unfold WitRep; infer_instance

/-- A Go `Tx`'s inputs hold the witness stacks `ws`, one per input. -/
noncomputable def WitsRep (tv : pqtx.Tx) (ws : List BtcLean.WitnessStack) : IProp GF :=
  iprop(∃ gins : List pqtx.TxIn, tv.Inputs' ↦*□ gins ∗ ⌜gins.length = ws.length⌝ ∗
    [∗list] p ∈ gins.zip ws, WitRep p.1.Witness' p.2)

instance WitsRep_persistent (tv : pqtx.Tx) (ws : List BtcLean.WitnessStack) :
    Persistent (WitsRep (GF := GF) tv ws) := by
  unfold WitsRep; infer_instance

-- The linter misses that `irename` changes the name of a hypothesis.
set_option linter.unusedTactic false in
/-- `t.Serialize()` returns the BIP 144 bytes: the version, the marker and
flag, the body's input and output vectors, the witness stacks `ws`, and the
lock time. -/
theorem wpSerialize (tp : Loc) (tv : pqtx.Tx) (b : BtcLean.TxBody)
    (ws : List BtcLean.WitnessStack) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ □ typedPointsto tp tv DFrac.discard ∗
        □ TxBodyRep tv b ∗ □ WitsRep tv ws : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType pqtx.Tx.ty @!! go!"Serialize")) (Val #()))
    {{ (s' : GoSlice), RET #s';
        s' ↦* ofU8 (BtcLean.Serialize.Codec.encode b.version ++ 0x00 :: 0x01 ::
          (BtcLean.Serialize.Codec.encode b.inputs ++ BtcLean.Serialize.Codec.encode b.outputs ++
            ws.flatMap BtcLean.Serialize.Codec.encode ++ BtcLean.Serialize.Codec.encode b.lockTime)) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  rw [method_unfold]
  wp_start as ⟨#Htp, #Hrep, #Hws⟩
  ihave #Hrep' := Hrep
  iunfold TxBodyRep at Hrep'
  icases Hrep' with ⟨%hvl, -, -⟩
  iunfold WitsRep at Hws
  icases Hws with ⟨%gins, #Hgins, %hgl, #Hgws⟩
  ihave %Hil := ownSlice_len $$ Hgins
  icases (pqtx.Tx.Tx_access_load_Version (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hver, -⟩
  icases (pqtx.Tx.Tx_access_load_LockTime (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hlt, -⟩
  icases (pqtx.Tx.Tx_access_load_Inputs (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hin, -⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hnc := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply (wpLittleEndianAppendUint32 slice.nil [] _) $$ [Hnil Hnc] as %s1 ⟨Hs1, Hc1⟩
  · iframe; isplitl; iexact Hnil; iexact Hnc
  try wp_auto
  wp_apply wp_slice_literal (V := w8) [_, _]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) s1 _ _ _ (DFrac.own 1))
    $$ [Hs1 Hc1 Hlit] as %s2 ⟨Hs2, Hc2, -⟩
  · iframe
  try wp_auto
  wp_apply (wpAppendBody tp tv b s2 _) $$ [Hs2 Hc2] as %s3 ⟨Hs3, Hc3⟩
  · iframe
    isplitl
    · imodintro; iexact Htp
    · imodintro; iexact Hrep
  try wp_auto
  irename «in» => Hinv
  set pre := [] ++ [W8 (uint.Z tv.Version'), W8 (uint.Z (tv.Version' >>> W64 8)),
    W8 (uint.Z (tv.Version' >>> W64 16)), W8 (uint.Z (tv.Version' >>> W64 24))] ++
    List.replicate 0 (zero_val w8) ++ [W8 0, W8 1] ++
    ofU8 (BtcLean.Serialize.Codec.encode b.inputs ++ BtcLean.Serialize.Codec.encode b.outputs)
    with hpre
  ihave IH : iprop(∃ (iv : w64) (bcur : GoSlice) (inv : pqtx.TxIn),
      "Hiv" ∷ i_ptr ↦ iv ∗ "Hbv" ∷ b_ptr ↦ bcur ∗ "Hinv" ∷ in_ptr ↦ inv ∗
      "Hb" ∷ bcur ↦* (pre ++ ofU8 ((ws.take (sint.Z iv).toNat).flatMap BtcLean.Serialize.Codec.encode)) ∗
      "Hbc" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z tv.Inputs'.len⌝) $$ [i b Hinv Hs3 Hc3]
  · iexists _, _, _
    iframe
    rw [show sint.Z (W64 0) = 0 from rfl]
    simp only [Int.toNat_zero, List.take_zero, List.flatMap_nil, ofU8, List.map_nil,
      List.append_nil]
    iframe
    ipureintro
    exact ⟨le_refl 0, Hil.2⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z tv.Inputs'.len
  · have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z tv.Inputs'.len :=
      ⟨by word, by word⟩
    simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < gins.length := by rw [Hil.1]; word
    have hj' : (sint.Z iv).toNat < ws.length := by rw [← hgl]; exact hj
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index tv.Inputs' (sint.Z iv) gins DFrac.discard gins[(sint.Z iv).toNat]
      Hi.1 $$ [] as -
    · isplitr
      · iexact Hgins
      ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    have hz : (gins.zip ws)[(sint.Z iv).toNat]? =
        some (gins[(sint.Z iv).toNat], ws[(sint.Z iv).toNat]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
    ihave #Hr := BigSepL.bigSepL_lookup (Φ := fun _ p => WitRep (GF := GF) p.1.Witness' p.2) hz $$ Hgws
    iunfold WitRep at Hr
    icases Hr with ⟨%items, #Hitems, %hitl, #Hits⟩
    ihave %Hwl := ownSlice_len $$ Hitems
    set w := ws[(sint.Z iv).toNat] with hw
    set wv := gins[(sint.Z iv).toNat].Witness' with hwv
    wp_apply (wpTxAppendCompactSize bcur _ wv.len) $$ [Hb Hbc] as %c1 ⟨Hc1s, Hc1c⟩
    · iframe
    try wp_auto
    simp only at hitl
    rw [len_u64 _ _ Hwl.1 Hwl.2, hitl]
    set k := (sint.Z iv).toNat with hk
    ihave IH2 : iprop(∃ (jv : w64) (bcur : GoSlice) (itv : GoSlice),
        "Hjv" ∷ i_ptr ↦ jv ∗ "Hbv" ∷ b_ptr ↦ bcur ∗ "Hitv" ∷ item_ptr ↦ itv ∗
        "Hb" ∷ bcur ↦* (pre ++ ofU8 ((ws.take k).flatMap BtcLean.Serialize.Codec.encode) ++
          ofU8 (BtcLean.CompactSize.encode (UInt64.ofNat w.1.length)) ++
          ofU8 ((w.1.take (sint.Z jv).toNat).flatMap _root_.Perennial.PqGoose.itemBytes)) ∗
        "Hbc" ∷ ownSliceCap w8 bcur (DFrac.own 1) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z jv ∧ sint.Z jv ≤ sint.Z wv.len⌝) $$ [i Hbv item Hc1s Hc1c]
    · iexists _, _, _
      iframe
      rw [show sint.Z (W64 0) = 0 from rfl]
      simp only [Int.toNat_zero, List.take_zero, List.flatMap_nil, ofU8, List.map_nil,
        List.append_nil]
      iframe
      ipureintro
      exact ⟨le_refl 0, Hwl.2⟩
    wp_for IH2
    rw [← hwv]
    by_cases live2 : sint.Z jv < sint.Z wv.len
    · have hnext2 : (sint.Z (jv + W64 1)).toNat = (sint.Z jv).toNat + 1 := by word
      have hbnd2 : 0 ≤ sint.Z (jv + W64 1) ∧ sint.Z (jv + W64 1) ≤ sint.Z wv.len :=
        ⟨by word, by word⟩
      simp only [decide_eq_true live2, ↓reduceIte]
      wp_auto
      have hjj : (sint.Z jv).toNat < items.length := by rw [Hwl.1]; word
      have hjj' : (sint.Z jv).toNat < w.1.length := by rw [← hitl]; exact hjj
      rw [ite_eq_left ⟨Hj.1, live2⟩]
      wp_apply wp_load_slice_index wv (sint.Z jv) items DFrac.discard items[(sint.Z jv).toNat]
        Hj.1 $$ [] as -
      · isplitr
        · iexact Hitems
        ipureintro; exact List.getElem?_eq_getElem hjj
      try wp_auto
      have hz2 : (items.zip w.1)[(sint.Z jv).toNat]? =
          some (items[(sint.Z jv).toNat], w.1[(sint.Z jv).toNat]) := by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hjj, List.getElem?_eq_getElem hjj'⟩
      ihave #Hr2 := BigSepL.bigSepL_lookup (Φ := fun _ q => iprop(q.1 ↦*□ ofU8 q.2.1)) hz2 $$ Hits
      wp_apply (wpAppendVarBytes bcur _ items[(sint.Z jv).toNat] (ofU8 w.1[(sint.Z jv).toNat].1)
        DFrac.discard) $$ [Hb Hbc] as %c2 ⟨Hc2s, Hc2c, -⟩
      · iframe; iexact Hr2
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      rw [hnext2, _root_.Perennial.PqGoose.flatMap_take_succ_of _ w.1 _ hjj']
      simp only [length_ofU8, toU8_ofU8, List.append_assoc, _root_.Perennial.PqGoose.itemBytes,
        ofU8_append]
      iframe
      ipureintro
      exact hbnd2
    · simp only [decide_eq_false live2, Bool.false_eq_true, ↓reduceIte]
      have hend2 : (sint.Z jv).toNat = w.1.length := by rw [← hitl, Hwl.1]; word
      rw [hend2, List.take_length]
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      rw [hnext, _root_.Perennial.PqGoose.flatMap_take_succ ws _ hj',
        _root_.Perennial.PqGoose.encode_witness]
      simp only [ofU8_append, List.append_assoc]
      iframe
      ipureintro
      exact hbnd
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    have hend : (sint.Z iv).toNat = ws.length := by rw [← hgl, Hil.1]; word
    rw [hend, List.take_length]
    wp_auto
    wp_apply (wpLittleEndianAppendUint32 bcur _ _) $$ [Hb Hbc] as %e1 ⟨He1, Hec1⟩
    · iframe
    try wp_auto
    iapply HΦ
    have ev : ofU8 (BtcLean.Serialize.Codec.encode b.version) = _ :=
      _root_.Perennial.PqGoose.encode_u32 b.version.toBitVec
    have el : ofU8 (BtcLean.Serialize.Codec.encode b.lockTime) = _ :=
      _root_.Perennial.PqGoose.encode_u32 b.lockTime.toBitVec
    have hmk : ∀ (l : List UInt8), ofU8 (0x00 :: 0x01 :: l) = [W8 0, W8 1] ++ ofU8 l := by
      intro l; rfl
    rw [ofU8_append, hmk, ev]
    simp only [ofU8_append]
    rw [el, ← hvl.1, ← hvl.2, hpre, ofU8_append]
    simp only [List.append_assoc, List.nil_append, List.replicate_zero, List.cons_append]
    iframe

/-- `t.Serialize()` of a SegWit transaction returns btclean's encoding of it,
given the body and the witness stacks in input order. -/
theorem wpSerializeSegwit (tp : Loc) (tv : pqtx.Tx) (v : UInt32)
    (ins : BtcLean.Serialize.CountedList BtcLean.SegwitInput)
    (outs : BtcLean.Serialize.CountedList BtcLean.TxOut) (lt : UInt32)
    (h : ∃ input, input ∈ ins.val ∧ input.witness.NonEmpty) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ □ typedPointsto tp tv DFrac.discard ∗
        □ TxBodyRep tv (BtcLean.Tx.segwit v ins outs lt h).body ∗
        □ WitsRep tv (BtcLean.segwitWitnesses ins) : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType pqtx.Tx.ty @!! go!"Serialize")) (Val #()))
    {{ (s' : GoSlice), RET #s';
        s' ↦* ofU8 (BtcLean.Serialize.Codec.encode (BtcLean.Tx.segwit v ins outs lt h)) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  iintro %Φ ⟨#Hpkg, #Htp, #Hrep, #Hws⟩ HΦ
  wp_apply (wpSerialize tp tv _ _) $$ [] as %s' ⟨Hs, Hc⟩
  · iframe
    isplitl
    · imodintro; iexact Htp
    isplitl
    · imodintro; iexact Hrep
    · imodintro; iexact Hws
  iapply HΦ
  rw [_root_.Perennial.PqGoose.encode_segwit]
  iframe

/-- `t.Weight()` returns the BIP 141 weight of a SegWit transaction, as
`PqChain.Tx.weight` defines it, modulo 2^64. -/
theorem wpWeightSegwit (tp : Loc) (tv : pqtx.Tx) (v : UInt32)
    (ins : BtcLean.Serialize.CountedList BtcLean.SegwitInput)
    (outs : BtcLean.Serialize.CountedList BtcLean.TxOut) (lt : UInt32)
    (h : ∃ input, input ∈ ins.val ∧ input.witness.NonEmpty) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ □ typedPointsto tp tv DFrac.discard ∗
        □ TxBodyRep tv (BtcLean.Tx.segwit v ins outs lt h).body ∗
        □ WitsRep tv (BtcLean.segwitWitnesses ins) : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType pqtx.Tx.ty @!! go!"Weight")) (Val #()))
    {{ RET #(W64 (_root_.PqChain.Tx.weight (BtcLean.Tx.segwit v ins outs lt h))); True }} := by
  rw [method_unfold]
  wp_start as ⟨#Htp, #Hrep, #Hws⟩
  wp_auto
  wp_apply (wpSerializeNoWitness tp tv _) $$ [] as %s1 ⟨Hs1, -⟩
  · iframe
    isplitl
    · imodintro; iexact Htp
    · imodintro; iexact Hrep
  ihave %Hl1 := ownSlice_len $$ Hs1
  try wp_auto
  wp_apply (wpSerializeSegwit tp tv v ins outs lt h) $$ [] as %s2 ⟨Hs2, -⟩
  · iframe
    isplitl
    · imodintro; iexact Htp
    isplitl
    · imodintro; iexact Hrep
    · imodintro; iexact Hws
  ihave %Hl2 := ownSlice_len $$ Hs2
  try wp_auto
  have hw : W64 3 * s1.len + s2.len =
      W64 (_root_.PqChain.Tx.weight (BtcLean.Tx.segwit v ins outs lt h) : ℤ) := by
    have e1 : s1.len = W64 (sint.Z s1.len) := by word
    have e2 : s2.len = W64 (sint.Z s2.len) := by word
    have n1 : sint.Z s1.len = ((BtcLean.Serialize.Codec.encode
        (BtcLean.Tx.segwit v ins outs lt h).body).length : ℤ) := by
      have := Hl1.1; simp only [length_ofU8] at this
      rw [this, show sint.nat s1.len = (sint.Z s1.len).toNat from rfl]; omega
    have n2 : sint.Z s2.len = ((BtcLean.Serialize.Codec.encode
        (BtcLean.Tx.segwit v ins outs lt h)).length : ℤ) := by
      have := Hl2.1; simp only [length_ofU8] at this
      rw [this, show sint.nat s2.len = (sint.Z s2.len).toNat from rfl]; omega
    rw [e1, e2, n1, n2, _root_.PqChain.Tx.weight]
    push_cast
    word
  rw [hw]
  iapply HΦ
  ipureintro; trivial

/-- `t.VSize()` returns the virtual size of a SegWit transaction, as
`PqChain.Tx.vsize` defines it, for a weight under 2^62. -/
theorem wpVSizeSegwit (tp : Loc) (tv : pqtx.Tx) (v : UInt32)
    (ins : BtcLean.Serialize.CountedList BtcLean.SegwitInput)
    (outs : BtcLean.Serialize.CountedList BtcLean.TxOut) (lt : UInt32)
    (h : ∃ input, input ∈ ins.val ∧ input.witness.NonEmpty)
    (small : _root_.PqChain.Tx.weight (BtcLean.Tx.segwit v ins outs lt h) < 2 ^ 62) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ □ typedPointsto tp tv DFrac.discard ∗
        □ TxBodyRep tv (BtcLean.Tx.segwit v ins outs lt h).body ∗
        □ WitsRep tv (BtcLean.segwitWitnesses ins) : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType pqtx.Tx.ty @!! go!"VSize")) (Val #()))
    {{ RET #(W64 (_root_.PqChain.Tx.vsize (BtcLean.Tx.segwit v ins outs lt h))); True }} := by
  rw [method_unfold]
  wp_start as ⟨#Htp, #Hrep, #Hws⟩
  wp_auto
  wp_apply (wpWeightSegwit tp tv v ins outs lt h) $$ []
  · iframe
    isplitl
    · imodintro; iexact Htp
    isplitl
    · imodintro; iexact Hrep
    · imodintro; iexact Hws
  try wp_auto
  have hv : BitVec.sdiv (W64 (_root_.PqChain.Tx.weight (BtcLean.Tx.segwit v ins outs lt h) : ℤ) +
      W64 3) (W64 4) = W64 (_root_.PqChain.Tx.vsize (BtcLean.Tx.segwit v ins outs lt h) : ℤ) := by
    rw [_root_.PqChain.Tx.vsize]
    generalize _root_.PqChain.Tx.weight (BtcLean.Tx.segwit v ins outs lt h) = n at small ⊢
    have hm : (W64 (n : ℤ) + W64 3).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [W64, BitVec.toNat_add]
      omega
    rw [BitVec.sdiv_eq, hm, show (W64 4).msb = false from rfl]
    simp only
    apply BitVec.eq_of_toNat_eq
    simp [W64, BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  rw [hv]
  iapply HΦ
  ipureintro; trivial

end

end PqGoose
end Perennial
