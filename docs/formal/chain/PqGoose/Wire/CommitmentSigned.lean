import PqGoose.Wire.Sigs
import PqGoose.Wire.Closing
/-!
  # The `commitment_signed` TLV set and message

  `pqwire.CommitmentSignedTlvs` against `PqChain.Wire.CommitmentSignedTlvs`
  for a receiver's commitment of a given shape: its encoder returns the bytes
  of the Lean schema's encoding and the nil error, and its strict and lenient
  decoders return what the Lean schema's decoders return. The two claim
  lists are left out when empty, as `Field.optRecord` leaves them out, and
  read as empty when absent, as `Field.lookupList` reads them.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqwire.Assumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- A Go `CommitmentSignedTlvs` holds a Lean one of a shape: the partial
signatures and the key hold the Lean bytes, each slice gives read access to
Go entries that hold the Lean entries, and the SHRINCS slices give read
access to the Lean signatures' bytes. -/
noncomputable def CsigRep (shape : _root_.PqChain.Wire.Shape) (v : pqwire.CommitmentSignedTlvs)
    (r : _root_.PqChain.Wire.CommitmentSignedTlvs shape) : IProp GF :=
  iprop(⌜PswnRep v.PartialSig' r.partialSig.val ∧ PswnRep v.HybridPartialSig' r.hybridPartialSig.val ∧
      v.PqHtlcKey'.arr = ofU8 r.pqHtlcKey.val.1⌝ ∗
    v.PqCommitmentSig'.b' ↦*□ ofU8 r.pqCommitmentSig.val.1 ∗
    (∃ gs, v.P521HtlcSigs' ↦*□ gs ∗
      ⌜List.Forall₂ HtlcRep gs (_root_.PqGoose.Wire.Sigs.toList shape.1 r.p521HtlcSigs.val)⌝) ∗
    (∃ gs, v.PqHtlcSigs' ↦*□ gs ∗ ShRep gs r.pqHtlcSigs.val.1) ∗
    (∃ gs, v.HybridP521HtlcSigs' ↦*□ gs ∗
      ⌜List.Forall₂ HtlcRep gs (_root_.PqGoose.Wire.Sigs.toList shape.1 r.hybridP521HtlcSigs.val)⌝) ∗
    (∃ gs, v.ClaimSigs' ↦*□ gs ∗ ⌜List.Forall₂ PreSigRep gs r.claimSigs.val.1⌝) ∗
    (∃ gs, v.HybridClaimSigs' ↦*□ gs ∗ ⌜List.Forall₂ PreSigRep gs r.hybridClaimSigs.val.1⌝))

instance CsigRep_persistent (shape : _root_.PqChain.Wire.Shape) (v : pqwire.CommitmentSignedTlvs)
    (r : _root_.PqChain.Wire.CommitmentSignedTlvs shape) :
    Persistent (CsigRep (GF := GF) shape v r) := by
  unfold CsigRep; infer_instance

/-- A slice literal of seven elements without keys has seven elements. -/
theorem csig_als7 (e1 e2 e3 e4 e5 e6 e7 : Element) :
    go.arrayLiteralSize [keyed_element.KeyedElement none e1, keyed_element.KeyedElement none e2,
      keyed_element.KeyedElement none e3, keyed_element.KeyedElement none e4,
      keyed_element.KeyedElement none e5, keyed_element.KeyedElement none e6,
      keyed_element.KeyedElement none e7] = 7 := by
  simp [go.arrayLiteralSize]

/-- Go entries holding a Lean tuple of a shape carry the shape's kind bytes. -/
theorem csig_kinds : (ks : List _root_.PqChain.Wire.EntryKind) →
    (t : _root_.PqChain.Wire.SigTuple ks) → (gs : List pqwire.HtlcSig) →
    List.Forall₂ HtlcRep gs (_root_.PqGoose.Wire.Sigs.toList ks t) →
    gs.map (·.Kind') = ks.map kindByte
  | [], _, gs, h => by
    cases h; rfl
  | k :: ks, t, gs, h => by
    cases h with
    | cons hh ht =>
      rename_i g gs'
      simp only [List.map_cons]
      refine congrArg₂ _ ?_ (csig_kinds ks t.2 gs' ht)
      cases k
      · exact hh.1
      · exact hh.1

/-- `(*CommitmentSignedTlvs).records(shape)` returns the nil error and Go
records holding the Lean schema's records of the set the struct holds. -/
theorem wpCsigRecords (Errorf : ErrorfContract GF) (shape : _root_.PqChain.Wire.Shape)
    (sh : GoSlice) (m : Loc) (v : pqwire.CommitmentSignedTlvs)
    (r : _root_.PqChain.Wire.CommitmentSignedTlvs shape) :
    {{ (WireEnv ∗ sh ↦*□ shape.1.map kindByte ∗ m ↦□ v ∗ CsigRep shape v r : IProp GF) }}
      (App (Val #(methods pqwire.CommitmentSignedTlvs.ty.PointerType go!"records" #m)) (Val #sh))
    {{ (rsl : GoSlice) (err : GoInterface), RET (PairV #rsl #err);
        ⌜err = interface.nil⌝ ∗
        ∃ rds, rsl ↦*□ rds ∗
          RecsRep rds ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 }} := by
  wp_start as ⟨#Henv, #Hsh, #Hm, #Hrep⟩
  iunfold CsigRep at Hrep
  icases Hrep with ⟨%h, #Hpc, ⟨%g54, #Hg54, %Hf54⟩, ⟨%g56, #Hg56, #Hr56⟩,
    ⟨%g64, #Hg64, %Hf64⟩, ⟨%g70, #Hg70, %Hf70⟩, ⟨%g72, #Hg72, %Hf72⟩⟩
  obtain ⟨h2, h58, h52⟩ := h
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_P521HtlcSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf54, -⟩
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_HybridP521HtlcSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf64, -⟩
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_PqHtlcSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf56, -⟩
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_ClaimSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf70, -⟩
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_HybridClaimSigs (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf72, -⟩
  wp_auto
  wp_apply (wpCheckShape Errorf v.P521HtlcSigs' sh g54 shape.1) $$ [] as %e1 %He1
  · isplitr; iexact Henv; isplitr; iexact Hg54; iexact Hsh
  obtain rfl := He1.2 (csig_kinds shape.1 _ g54 Hf54)
  try wp_auto
  wp_apply (wpCheckShape Errorf v.HybridP521HtlcSigs' sh g64 shape.1) $$ [] as %e2 %He2
  · isplitr; iexact Henv; isplitr; iexact Hg64; iexact Hsh
  obtain rfl := He2.2 (csig_kinds shape.1 _ g64 Hf64)
  try wp_auto
  ihave #Henv2 : (WireEnv (GF := GF)) $$ []
  · iexact Henv
  iunfold WireEnv at Henv2
  icases Henv2 with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, -, -, -, -, -, -, -, -, -, -, -, #Hbin⟩
  wp_apply (wpEncodeShrincsSigs v.PqHtlcSigs' g56 r.pqHtlcSigs.val) $$ [] as %b56 %e56 ⟨%He56, Hb56, -⟩
  · isplitr; iexact Hg56; iexact Hr56
  subst He56
  imod ownSlice_persist $$ Hb56 with #Hb56
  try wp_auto
  wp_apply (wpEncodePreSigs v.ClaimSigs' g70 r.claimSigs.val Hf70) $$ [] as %b70 %e70 ⟨%He70, Hb70, -⟩
  · iexact Hg70
  subst He70
  imod ownSlice_persist $$ Hb70 with #Hb70
  try wp_auto
  wp_apply (wpEncodePreSigs v.HybridClaimSigs' g72 r.hybridClaimSigs.val Hf72) $$ [] as %b72 %e72 ⟨%He72, Hb72, -⟩
  · iexact Hg72
  subst He72
  imod ownSlice_persist $$ Hb72 with #Hb72
  try wp_auto
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_PartialSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  wp_apply (wpPswnEncodePtr _ v.PartialSig' r.partialSig.val h2) $$ [] as %o2 ⟨Ho2, -⟩
  · iexact Hf2
  imod ownSlice_persist $$ Ho2 with #Ho2
  try wp_auto
  wp_apply wpRec
  try wp_auto
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_PqCommitmentSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf50, -⟩
  icases (pqwire.ShrincsSig.ShrincsSig_access_load_b (GF := GF) _ v.PqCommitmentSig'
    DFrac.discard).access_strict $$ Hf50 with ⟨#Hb50, -⟩
  try wp_auto
  wp_apply wpRec
  try wp_auto
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_PqHtlcKey (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf52, -⟩
  ihave #Hs52 := slice_array_dq (GF := GF) _ 48 v.PqHtlcKey' DFrac.discard
    (by rw [h52]; simp [r.pqHtlcKey.val.2]) $$ Hf52
  rw [slice_arrayIndexRef_zeroW]
  wp_apply wpRec
  try wp_auto
  wp_apply (wpEncodeSigs v.P521HtlcSigs' g54 shape.1 r.p521HtlcSigs.val Hf54) $$ [] as %b54 ⟨Hb54, -⟩
  · iexact Hg54
  imod ownSlice_persist $$ Hb54 with #Hb54
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply wpRec
  try wp_auto
  icases (pqwire.CommitmentSignedTlvs.CommitmentSignedTlvs_access_load_HybridPartialSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf58, -⟩
  wp_apply (wpPswnEncodePtr _ v.HybridPartialSig' r.hybridPartialSig.val h58) $$ [] as %o58 ⟨Ho58, -⟩
  · iexact Hf58
  imod ownSlice_persist $$ Ho58 with #Ho58
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply (wpEncodeSigs v.HybridP521HtlcSigs' g64 shape.1 r.hybridP521HtlcSigs.val Hf64) $$ []
    as %b64 ⟨Hb64, -⟩
  · iexact Hg64
  imod ownSlice_persist $$ Hb64 with #Hb64
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply wp_slice_literal (V := pqwire.Record)
  isplitr
  · ipureintro; rfl
  iintro %rsl0 ⟨Hrsl0, Hcap0⟩
  simp only [csig_als7]
  ihave HA : AccRep (GF := GF) (slice.mk rsl0 (W64 7) (W64 7))
      (_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r)
      $$ [Hrsl0 Hcap0]
  · iunfold AccRep
    iexists _
    isplitl [Hrsl0]
    · iexact Hrsl0
    isplitl [Hcap0]
    · iexact Hcap0
    rw [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1)) = 5 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1 + 1)) = 6 from rfl]
    simp only [List.set_cons_succ, List.set_cons_zero]
    simp only [RecsRep, _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords,
      _root_.PqChain.Wire.Field.toRecord]
    isplitr
    · ipureintro; rfl
    simp only [List.zip_cons_cons, List.zip_nil_left]
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Ho2
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Hpc
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · simp only [_root_.PqChain.Wire.WholeCodec.encode]
      rw [show ofU8 (BtcLean.Serialize.Codec.encode r.pqHtlcKey.val) =
        v.PqHtlcKey'.arr from by rw [h52]; rfl]
      iexact Hs52
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · simp only []
      rw [show _root_.PqChain.Wire.WholeCodec.encode r.p521HtlcSigs.val =
        BtcLean.Serialize.Codec.encode (α := _root_.PqChain.Wire.SigTuple shape.1) r.p521HtlcSigs.val from rfl]
      iexact Hb54
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Hb56
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Ho58
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · simp only []
      rw [show _root_.PqChain.Wire.WholeCodec.encode r.hybridP521HtlcSigs.val =
        BtcLean.Serialize.Codec.encode (α := _root_.PqChain.Wire.SigTuple shape.1) r.hybridP521HtlcSigs.val from rfl]
      iexact Hb64
    iapply BigSepL.bigSepL_nil.2
    iempintro
  try wp_auto
  try wp_auto
  ihave %Hl70 := ownSlice_len $$ Hg70
  have hl70 : sint.Z v.ClaimSigs'.len = r.claimSigs.val.1.length := by
    rw [← Hf70.length_eq, Hl70.1, show sint.nat v.ClaimSigs'.len = (sint.Z v.ClaimSigs'.len).toNat from rfl]
    have := Hl70.2; omega
  by_cases he70 : r.claimSigs.val.1 = []
  · rw [decide_eq_false (by rw [hl70, he70]; simp)]
    ihave HA : AccRep (GF := GF) _ (_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) $$ [HA]
    · rw [show _root_.PqChain.Wire.Field.optRecord r.claimSigs = [] from by
        simp [_root_.PqChain.Wire.Field.optRecord, he70], List.append_nil]
      iexact HA
    try wp_auto
    ihave %Hl72 := ownSlice_len $$ Hg72
    have hl72 : sint.Z v.HybridClaimSigs'.len = r.hybridClaimSigs.val.1.length := by
      rw [← Hf72.length_eq, Hl72.1, show sint.nat v.HybridClaimSigs'.len = (sint.Z v.HybridClaimSigs'.len).toNat from rfl]
      have := Hl72.2; omega
    by_cases he72 : r.hybridClaimSigs.val.1 = []
    · rw [decide_eq_false (by rw [hl72, he72]; simp)]
      ihave HA : AccRep (GF := GF) _ ((_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) ++ _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs) $$ [HA]
      · rw [show _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs = [] from by
          simp [_root_.PqChain.Wire.Field.optRecord, he72], List.append_nil]
        iexact HA
      iunfold AccRep at HA
      icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
      imod ownSlice_persist $$ Hrs with #Hrs
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr
      · iexact Hrs
      rw [show ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 =
        _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++
          _root_.PqChain.Wire.Field.optRecord r.claimSigs ++
          _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs from rfl]
      iexact Hrecs
    · rw [decide_eq_true (by
        rw [hl72, show sint.Z (W64 0) = 0 from rfl]
        have : r.hybridClaimSigs.val.1.length ≠ 0 := by simpa using he72
        omega)]
      try wp_auto
      wp_apply wpRec
      try wp_auto
      wp_apply wp_slice_literal (V := pqwire.Record)
      isplitr
      · ipureintro; rfl
      iintro %single72 ⟨Hsingle72, -⟩
      iunfold AccRep at HA
      icases HA with ⟨%rdsA72, HrsA72, HcapA72, #HrepA72⟩
      try wp_auto
      wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rdsA72 _ _
        (DFrac.own 1) $$ [HrsA72 HcapA72 Hsingle72] as %sl72 ⟨Hg72, Hc72, -⟩
      · isplitl [HrsA72]
        · iexact HrsA72
        isplitl [HcapA72]
        · iexact HcapA72
        iexact Hsingle72
      ihave HA : AccRep (GF := GF) sl72 ((_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) ++ _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs)
          $$ [Hg72 Hc72]
      · rw [show _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs = [r.hybridClaimSigs.toRecord] from by
          simp [_root_.PqChain.Wire.Field.optRecord, he72]]
        iunfold AccRep
        iexists _
        isplitl [Hg72]
        · iexact Hg72
        isplitl [Hc72]
        · iexact Hc72
        iapply (RecsRep_snoc rdsA72 _ _ _ rfl)
        isplitr
        · iexact HrepA72
        rw [show (_root_.PqChain.Wire.Field.toRecord r.hybridClaimSigs).value.1 =
          _root_.PqChain.Wire.encodeMany r.hybridClaimSigs.val.1 from rfl]
        iexact Hb72
      iunfold AccRep at HA
      icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
      imod ownSlice_persist $$ Hrs with #Hrs
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr
      · iexact Hrs
      rw [show ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 =
        _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++
          _root_.PqChain.Wire.Field.optRecord r.claimSigs ++
          _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs from rfl]
      iexact Hrecs
  · rw [decide_eq_true (by
      rw [hl70, show sint.Z (W64 0) = 0 from rfl]
      have : r.claimSigs.val.1.length ≠ 0 := by simpa using he70
      omega)]
    try wp_auto
    wp_apply wpRec
    try wp_auto
    wp_apply wp_slice_literal (V := pqwire.Record)
    isplitr
    · ipureintro; rfl
    iintro %single70 ⟨Hsingle70, -⟩
    iunfold AccRep at HA
    icases HA with ⟨%rdsA70, HrsA70, HcapA70, #HrepA70⟩
    try wp_auto
    wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rdsA70 _ _
      (DFrac.own 1) $$ [HrsA70 HcapA70 Hsingle70] as %sl70 ⟨Hg70, Hc70, -⟩
    · isplitl [HrsA70]
      · iexact HrsA70
      isplitl [HcapA70]
      · iexact HcapA70
      iexact Hsingle70
    ihave HA : AccRep (GF := GF) sl70 (_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs)
        $$ [Hg70 Hc70]
    · rw [show _root_.PqChain.Wire.Field.optRecord r.claimSigs = [r.claimSigs.toRecord] from by
        simp [_root_.PqChain.Wire.Field.optRecord, he70]]
      iunfold AccRep
      iexists _
      isplitl [Hg70]
      · iexact Hg70
      isplitl [Hc70]
      · iexact Hc70
      iapply (RecsRep_snoc rdsA70 _ _ _ rfl)
      isplitr
      · iexact HrepA70
      rw [show (_root_.PqChain.Wire.Field.toRecord r.claimSigs).value.1 =
        _root_.PqChain.Wire.encodeMany r.claimSigs.val.1 from rfl]
      iexact Hb70
    try wp_auto
    ihave %Hl72 := ownSlice_len $$ Hg72
    have hl72 : sint.Z v.HybridClaimSigs'.len = r.hybridClaimSigs.val.1.length := by
      rw [← Hf72.length_eq, Hl72.1, show sint.nat v.HybridClaimSigs'.len = (sint.Z v.HybridClaimSigs'.len).toNat from rfl]
      have := Hl72.2; omega
    by_cases he72 : r.hybridClaimSigs.val.1 = []
    · rw [decide_eq_false (by rw [hl72, he72]; simp)]
      ihave HA : AccRep (GF := GF) _ ((_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) ++ _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs) $$ [HA]
      · rw [show _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs = [] from by
          simp [_root_.PqChain.Wire.Field.optRecord, he72], List.append_nil]
        iexact HA
      iunfold AccRep at HA
      icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
      imod ownSlice_persist $$ Hrs with #Hrs
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr
      · iexact Hrs
      rw [show ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 =
        _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++
          _root_.PqChain.Wire.Field.optRecord r.claimSigs ++
          _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs from rfl]
      iexact Hrecs
    · rw [decide_eq_true (by
        rw [hl72, show sint.Z (W64 0) = 0 from rfl]
        have : r.hybridClaimSigs.val.1.length ≠ 0 := by simpa using he72
        omega)]
      try wp_auto
      wp_apply wpRec
      try wp_auto
      wp_apply wp_slice_literal (V := pqwire.Record)
      isplitr
      · ipureintro; rfl
      iintro %single72 ⟨Hsingle72, -⟩
      iunfold AccRep at HA
      icases HA with ⟨%rdsA72, HrsA72, HcapA72, #HrepA72⟩
      try wp_auto
      wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ rdsA72 _ _
        (DFrac.own 1) $$ [HrsA72 HcapA72 Hsingle72] as %sl72 ⟨Hg72, Hc72, -⟩
      · isplitl [HrsA72]
        · iexact HrsA72
        isplitl [HcapA72]
        · iexact HcapA72
        iexact Hsingle72
      ihave HA : AccRep (GF := GF) sl72 ((_root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++ _root_.PqChain.Wire.Field.optRecord r.claimSigs) ++ _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs)
          $$ [Hg72 Hc72]
      · rw [show _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs = [r.hybridClaimSigs.toRecord] from by
          simp [_root_.PqChain.Wire.Field.optRecord, he72]]
        iunfold AccRep
        iexists _
        isplitl [Hg72]
        · iexact Hg72
        isplitl [Hc72]
        · iexact Hc72
        iapply (RecsRep_snoc rdsA72 _ _ _ rfl)
        isplitr
        · iexact HrepA72
        rw [show (_root_.PqChain.Wire.Field.toRecord r.hybridClaimSigs).value.1 =
          _root_.PqChain.Wire.encodeMany r.hybridClaimSigs.val.1 from rfl]
        iexact Hb72
      iunfold AccRep at HA
      icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
      imod ownSlice_persist $$ Hrs with #Hrs
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr
      · iexact Hrs
      rw [show ((_root_.PqChain.Wire.CommitmentSignedTlvs.schema shape).toStream r).1 =
        _root_.PqChain.Wire.CommitmentSignedTlvs.baseRecords r ++
          _root_.PqChain.Wire.Field.optRecord r.claimSigs ++
          _root_.PqChain.Wire.Field.optRecord r.hybridClaimSigs from rfl]
      iexact Hrecs

end

end PqGoose
end Perennial
