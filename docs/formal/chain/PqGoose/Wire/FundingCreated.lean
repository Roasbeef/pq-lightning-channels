import PqGoose.Wire.Values
/-!
  # The `funding_created` TLV set

  `pqwire.FundingCreatedTlvs` against `PqChain.Wire.FundingCreatedTlvs`, the
  set of `funding_created` and `funding_signed`: its encoder returns the
  bytes of the Lean schema's encoding, and its strict and lenient decoders
  return what the Lean schema's decoders return. The SHRINCS signature it
  carries is checked by `NewShrincsSig`, proved here against the Lean
  whole-value decoder `ShrincsSig.decodeBare`.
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

/-- `ValidShrincsLen(n)` is `ShrincsSig.ValidLen`. -/
theorem wpValidShrincsLen (n : w64) (hn : 0 ≤ sint.Z n) :
    {{ (True : IProp GF) }}
      (App (Val #(functions pqwire.ValidShrincsLen [])) (Val #n))
    {{ RET #(decide (_root_.PqChain.Wire.ShrincsSig.ValidLen (sint.Z n).toNat)); True }} := by
  wp_start as -
  wp_auto
  have e548 : sint.Z (W64 548) = 548 := rfl
  have e4619 : sint.Z (W64 4619) = 4619 := rfl
  have eq5777 : (n = W64 5777) ↔ (sint.Z n).toNat = 5777 := by
    constructor
    · rintro rfl; rfl
    · intro h; have : sint.Z n = 5777 := by omega
      word
  by_cases h1 : sint.Z (W64 548) ≤ sint.Z n
  · rw [decide_eq_true h1]
    wp_auto
    by_cases h2 : sint.Z n ≤ sint.Z (W64 4619)
    · rw [decide_eq_true h2]
      wp_auto
      rw [decide_eq_true (show _root_.PqChain.Wire.ShrincsSig.ValidLen (sint.Z n).toNat from
        Or.inl ⟨by omega, by omega⟩)]
      iapply HΦ; ipureintro; trivial
    · rw [decide_eq_false h2]
      wp_auto
      rw [show decide (n = W64 5777) =
          decide (_root_.PqChain.Wire.ShrincsSig.ValidLen (sint.Z n).toNat) from
        decide_eq_decide.mpr (by unfold _root_.PqChain.Wire.ShrincsSig.ValidLen; rw [eq5777]; omega)]
      iapply HΦ; ipureintro; trivial
  · rw [decide_eq_false h1]
    wp_auto
    rw [show decide (n = W64 5777) =
        decide (_root_.PqChain.Wire.ShrincsSig.ValidLen (sint.Z n).toNat) from
      decide_eq_decide.mpr (by unfold _root_.PqChain.Wire.ShrincsSig.ValidLen; rw [eq5777]; omega)]
    iapply HΦ; ipureintro; trivial

/-- `NewShrincsSig(b)` keeps `b` exactly when `ShrincsSig.decodeBare` accepts
its bytes, and returns an error otherwise. -/
theorem wpNewShrincsSig (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.NewShrincsSig [])) (Val #s))
    {{ (g : pqwire.ShrincsSig) (err : GoInterface), RET (PairV #g #err);
        ⌜match _root_.PqChain.Wire.ShrincsSig.decodeBare bs with
          | some _ => err = interface.nil ∧ g.b' = s
          | none => err ≠ interface.nil⌝ }} := by
  wp_start as ⟨#Henv, #Hs⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_apply (wpValidShrincsLen s.len Hl.2)
  have hlen : (sint.Z s.len).toNat = bs.length := by
    have := Hl.1; simp only [ofU8, List.length_map] at this
    rw [this]
  rw [hlen]
  by_cases hv : _root_.PqChain.Wire.ShrincsSig.ValidLen bs.length
  · rw [decide_eq_true hv]
    try wp_auto
    iapply HΦ
    ipureintro
    simp only [_root_.PqChain.Wire.ShrincsSig.decodeBare, hv, dite_true]
    exact ⟨trivial, trivial⟩
  · rw [decide_eq_false hv]
    try wp_auto
    iunfold WireEnv at Henv
    icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, -, -, -, -, -, -, #HeB, -, -, #Hfmt, -⟩
    try wp_auto
    call_errorf
    iapply HΦ
    ipureintro
    simp only [_root_.PqChain.Wire.ShrincsSig.decodeBare, hv, dite_false]
    exact He0

/-- A whole value `ShrincsSig.decodeBare` accepts is the input bytes. -/
theorem decodeBare_val {bs : List UInt8} {a : _root_.PqChain.Wire.ShrincsSig}
    (h : _root_.PqChain.Wire.ShrincsSig.decodeBare bs = some a) : a.1 = bs := by
  unfold _root_.PqChain.Wire.ShrincsSig.decodeBare at h
  split at h
  · cases h; rfl
  · cases h

/-- A Go `FundingCreatedTlvs` holds a Lean one: both partial signatures hold
the Lean ones, and the SHRINCS signature's slice gives read access to the
Lean signature's bytes. -/
noncomputable def FundRep (v : pqwire.FundingCreatedTlvs) (r : _root_.PqChain.Wire.FundingCreatedTlvs) : IProp GF :=
  iprop(⌜PswnRep v.PartialSig' r.partialSig.val ∧ PswnRep v.HybridPartialSig' r.hybridPartialSig.val⌝ ∗
    v.PqCommitmentSig'.b' ↦*□ ofU8 r.pqCommitmentSig.val.1)

instance FundRep_persistent (v : pqwire.FundingCreatedTlvs) (r : _root_.PqChain.Wire.FundingCreatedTlvs) :
    Persistent (FundRep (GF := GF) v r) := by
  unfold FundRep; infer_instance

/-- `(*FundingCreatedTlvs).records` returns Go records holding the Lean
schema's records of the set the struct holds. -/
theorem wpFundRecords (m : Loc) (v : pqwire.FundingCreatedTlvs) (r : _root_.PqChain.Wire.FundingCreatedTlvs) :
    {{ (m ↦□ v ∗ FundRep v r : IProp GF) }}
      (App (Val #(methods pqwire.FundingCreatedTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice), RET #rsl;
        ∃ rds, rsl ↦*□ rds ∗ RecsRep rds (_root_.PqChain.Wire.FundingCreatedTlvs.schema.toStream r).1 }} := by
  wp_start as H
  icases H with ⟨#Hm, #Hrep⟩
  iunfold FundRep at Hrep
  icases Hrep with ⟨%h, #Hsig⟩
  obtain ⟨h0, h2⟩ := h
  try wp_auto
  icases (pqwire.FundingCreatedTlvs.FundingCreatedTlvs_access_load_PartialSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf0, -⟩
  icases (pqwire.FundingCreatedTlvs.FundingCreatedTlvs_access_load_HybridPartialSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  wp_apply (wpPswnEncodePtr _ v.PartialSig' r.partialSig.val h0) $$ [] as %o0 ⟨Ho0, -⟩
  · iexact Hf0
  imod ownSlice_persist $$ Ho0 with #Ho0
  try wp_auto
  wp_apply wpRec
  try wp_auto
  icases (pqwire.FundingCreatedTlvs.FundingCreatedTlvs_access_load_PqCommitmentSig (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  icases (pqwire.ShrincsSig.ShrincsSig_access_load_b (GF := GF) _ v.PqCommitmentSig'
    DFrac.discard).access_strict $$ Hf1 with ⟨#Hb1, -⟩
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply (wpPswnEncodePtr _ v.HybridPartialSig' r.hybridPartialSig.val h2) $$ [] as %o2 ⟨Ho2, -⟩
  · iexact Hf2
  imod ownSlice_persist $$ Ho2 with #Ho2
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply wp_slice_literal (V := pqwire.Record)
  isplitr
  · ipureintro; rfl
  iintro %rsl ⟨Hrsl, -⟩
  imod ownSlice_persist $$ Hrsl with #Hrsl
  try wp_auto
  iapply HΦ
  iexists _
  isplitr
  · iexact Hrsl
  rw [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl]
  simp only [List.set_cons_succ, List.set_cons_zero]
  simp only [RecsRep, _root_.PqChain.Wire.FundingCreatedTlvs.schema,
    _root_.PqChain.Wire.FundingCreatedTlvs.records, _root_.PqChain.Wire.Field.toRecord]
  isplitr
  · ipureintro; rfl
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iexact Ho0
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iexact Hsig
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iexact Ho2
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- `(*FundingCreatedTlvs).Encode` returns the bytes of `PqChain.Wire`'s
encoding of the set the struct holds. -/
theorem wpFundEncode (m : Loc) (v : pqwire.FundingCreatedTlvs) (r : _root_.PqChain.Wire.FundingCreatedTlvs) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v ∗ FundRep v r : IProp GF) }}
      (App (Val (m @!! pqwire.FundingCreatedTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.FundingCreatedTlvs.schema.encode r) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm, #Hrep⟩
  wp_auto
  wp_apply (wpFundRecords m v r) $$ [] as %rsl ⟨%rds, #Hrs, #Hre⟩
  · isplitr; iexact Hm; iexact Hrep
  try wp_auto
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hre
  try wp_auto
  iapply HΦ
  iframe

/-- What a decoded `FundingCreatedTlvs` gives back: read access to a struct
that holds the Lean set. -/
noncomputable def FundQ (m : Loc) (r : _root_.PqChain.Wire.FundingCreatedTlvs) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ FundRep v r)

/-- `(*FundingCreatedTlvs).fromRecords` reads the set as `PqChain.Wire`'s schema reads it
from the same records, and returns the records of what it read. -/
theorem wpFundFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (m : Loc) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ ∃ v0 : pqwire.FundingCreatedTlvs, m ↦ v0) ∗ rsl ↦*□ rds ∗ RecsRep rds rs :
        IProp GF) }}
      (App (Val #(methods pqwire.FundingCreatedTlvs.ty.PointerType go!"fromRecords" #m)) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut _root_.PqChain.Wire.FundingCreatedTlvs.schema (FundQ m) rs enc err }} := by
  wp_start as ⟨⟨#Henv, %v0, Hm⟩, #Hrs, #Hrep⟩
  try wp_auto
  have hr0 := wpRequired Errorf rsl rds rs 2
  rw [show UInt64.toBitVec 2 = W64 2 from rfl] at hr0
  wp_apply hr0 $$ [] as %s0 %e0 Hr0
  · isplitr; iexact Henv
    isplitr; iexact Hrs; iexact Hrep
  cases hf0 : rs.find? (fun r => r.type == 2) with
  | none =>
    simp only [RequiredOut, hf0]
    icases Hr0 with %He0
    cases e0 with
    | nil => exact absurd rfl He0
    | ok ie => ?_
    try wp_auto
    iapply HΦ
    have hn : _root_.PqChain.Wire.FundingCreatedTlvs.schema.ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.FundingCreatedTlvs.schema]
      rw [_root_.PqGoose.Wire.lookup_eq 2 _ rs, hf0]
      rfl
    simp only [ReadOut, hn]
    ipureintro; exact He0
  | some q0 =>
    simp only [RequiredOut, hf0]
    icases Hr0 with ⟨%He0, #Hv0⟩
    subst He0
    try wp_auto
    wp_apply (wpPswnDecodeU8 Errorf s0 q0.value.1) $$ [] as %x0 %f0 %Hx0
    · isplitr; iexact Henv; iexact Hv0
    cases hd0 : _root_.PqChain.Wire.WholeCodec.decode
        (α := _root_.PqChain.Wire.PartialSigWithNonce) q0.value.1 with
    | none =>
      simp only [ValOut, hd0] at Hx0
      cases f0 with
      | nil => exact absurd rfl Hx0
      | ok ie => ?_
      try wp_auto
      iapply HΦ
      have hn : _root_.PqChain.Wire.FundingCreatedTlvs.schema.ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.FundingCreatedTlvs.schema]
        rw [_root_.PqGoose.Wire.lookup_eq 2 _ rs, hf0]
        simp only [hd0, Option.map_none]
        try rfl
      simp only [ReadOut, hn]
      ipureintro; exact Hx0
    | some a0 =>
      simp only [ValOut, hd0] at Hx0
      obtain ⟨Hf0, Hrep0⟩ := Hx0
      subst Hf0
      have hlk0 : _root_.PqChain.Wire.Field.lookup 2 (_root_.PqChain.Wire.PartialSigWithNonce) rs = some ⟨a0⟩ := by
        rw [_root_.PqGoose.Wire.lookup_eq 2 _ rs, hf0]
        simp only [hd0, Option.map_some]
      try wp_auto
      have hr1 := wpRequired Errorf rsl rds rs 50
      rw [show UInt64.toBitVec 50 = W64 50 from rfl] at hr1
      wp_apply hr1 $$ [] as %s1 %e1 Hr1
      · isplitr; iexact Henv
        isplitr; iexact Hrs; iexact Hrep
      cases hf1 : rs.find? (fun r => r.type == 50) with
      | none =>
        simp only [RequiredOut, hf1]
        icases Hr1 with %He1
        cases e1 with
        | nil => exact absurd rfl He1
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        have hn : _root_.PqChain.Wire.FundingCreatedTlvs.schema.ofRecords rs = none := by
          simp only [_root_.PqChain.Wire.FundingCreatedTlvs.schema]
          rw [hlk0, _root_.PqGoose.Wire.lookup_eq 50 _ rs, hf1]
          rfl
        simp only [ReadOut, hn]
        ipureintro; exact He1
      | some q1 =>
        simp only [RequiredOut, hf1]
        icases Hr1 with ⟨%He1, #Hv1⟩
        subst He1
        try wp_auto
        wp_apply (wpNewShrincsSig Errorf s1 q1.value.1) $$ [] as %x1 %f1 %Hx1
        · isplitr; iexact Henv; iexact Hv1
        cases hd1 : _root_.PqChain.Wire.ShrincsSig.decodeBare q1.value.1 with
        | none =>
          simp only [ValOut, hd1] at Hx1
          cases f1 with
          | nil => exact absurd rfl Hx1
          | ok ie => ?_
          try wp_auto
          iapply HΦ
          have hn : _root_.PqChain.Wire.FundingCreatedTlvs.schema.ofRecords rs = none := by
            simp only [_root_.PqChain.Wire.FundingCreatedTlvs.schema]
            rw [hlk0, _root_.PqGoose.Wire.lookup_eq 50 _ rs, hf1]
            simp only [show _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.ShrincsSig) q1.value.1 = _root_.PqChain.Wire.ShrincsSig.decodeBare q1.value.1 from rfl, hd1, Option.map_none]
            try rfl
          simp only [ReadOut, hn]
          ipureintro; exact Hx1
        | some a1 =>
          simp only [ValOut, hd1] at Hx1
          obtain ⟨Hf1, Hrep1⟩ := Hx1
          subst Hf1
          have hlk1 : _root_.PqChain.Wire.Field.lookup 50 (_root_.PqChain.Wire.ShrincsSig) rs = some ⟨a1⟩ := by
            rw [_root_.PqGoose.Wire.lookup_eq 50 _ rs, hf1]
            simp only [show _root_.PqChain.Wire.WholeCodec.decode (α := _root_.PqChain.Wire.ShrincsSig) q1.value.1 = _root_.PqChain.Wire.ShrincsSig.decodeBare q1.value.1 from rfl, hd1, Option.map_some]
          try wp_auto
          have hr2 := wpRequired Errorf rsl rds rs 58
          rw [show UInt64.toBitVec 58 = W64 58 from rfl] at hr2
          wp_apply hr2 $$ [] as %s2 %e2 Hr2
          · isplitr; iexact Henv
            isplitr; iexact Hrs; iexact Hrep
          cases hf2 : rs.find? (fun r => r.type == 58) with
          | none =>
            simp only [RequiredOut, hf2]
            icases Hr2 with %He2
            cases e2 with
            | nil => exact absurd rfl He2
            | ok ie => ?_
            try wp_auto
            iapply HΦ
            have hn : _root_.PqChain.Wire.FundingCreatedTlvs.schema.ofRecords rs = none := by
              simp only [_root_.PqChain.Wire.FundingCreatedTlvs.schema]
              rw [hlk0, hlk1, _root_.PqGoose.Wire.lookup_eq 58 _ rs, hf2]
              rfl
            simp only [ReadOut, hn]
            ipureintro; exact He2
          | some q2 =>
            simp only [RequiredOut, hf2]
            icases Hr2 with ⟨%He2, #Hv2⟩
            subst He2
            try wp_auto
            wp_apply (wpPswnDecodeU8 Errorf s2 q2.value.1) $$ [] as %x2 %f2 %Hx2
            · isplitr; iexact Henv; iexact Hv2
            cases hd2 : _root_.PqChain.Wire.WholeCodec.decode
                (α := _root_.PqChain.Wire.PartialSigWithNonce) q2.value.1 with
            | none =>
              simp only [ValOut, hd2] at Hx2
              cases f2 with
              | nil => exact absurd rfl Hx2
              | ok ie => ?_
              try wp_auto
              iapply HΦ
              have hn : _root_.PqChain.Wire.FundingCreatedTlvs.schema.ofRecords rs = none := by
                simp only [_root_.PqChain.Wire.FundingCreatedTlvs.schema]
                rw [hlk0, hlk1, _root_.PqGoose.Wire.lookup_eq 58 _ rs, hf2]
                simp only [hd2, Option.map_none]
                try rfl
              simp only [ReadOut, hn]
              ipureintro; exact Hx2
            | some a2 =>
              simp only [ValOut, hd2] at Hx2
              obtain ⟨Hf2, Hrep2⟩ := Hx2
              subst Hf2
              have hlk2 : _root_.PqChain.Wire.Field.lookup 58 (_root_.PqChain.Wire.PartialSigWithNonce) rs = some ⟨a2⟩ := by
                rw [_root_.PqGoose.Wire.lookup_eq 58 _ rs, hf2]
                simp only [hd2, Option.map_some]
              try wp_auto
              imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
              try wp_auto
              let r : _root_.PqChain.Wire.FundingCreatedTlvs := ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩⟩
              have hs : _root_.PqChain.Wire.FundingCreatedTlvs.schema.ofRecords rs = some r := by
                simp only [_root_.PqChain.Wire.FundingCreatedTlvs.schema]
                rw [hlk0, hlk1, hlk2]
                rfl
              wp_apply (wpFundRecords m _ r) $$ [] as %enc ⟨%eds, #Henc, #Herep⟩
              · isplitr; iexact Hm
                iunfold FundRep
                isplitr
                · ipureintro; exact ⟨Hrep0, Hrep2⟩
                rw [Hrep1, decodeBare_val hd1]; iexact Hv1
              try wp_auto
              iapply HΦ
              simp only [ReadOut, hs]
              isplitr
              · ipureintro; trivial
              isplitr
              · iexists eds
                isplitr; iexact Henc
                rw [show _root_.PqChain.Wire.FundingCreatedTlvs.records r =
                  (_root_.PqChain.Wire.FundingCreatedTlvs.schema.toStream r).1 from rfl]
                iexact Herep
              iunfold FundQ
              iexists _
              isplitr
              · iexact Hm
              iunfold FundRep
              isplitr
              · ipureintro; exact ⟨Hrep0, Hrep2⟩
              rw [Hrep1, decodeBare_val hd1]; iexact Hv1

/-- The package variable `fundingCreatedKnown` holds the schema's known types. -/
noncomputable def FundKnownVar : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.fundingCreatedKnown ↦□ ksl ∗
    ksl ↦*□ _root_.PqChain.Wire.FundingCreatedTlvs.schema.known.map UInt64.toBitVec)

instance FundKnownVar_persistent : Persistent (FundKnownVar (GF := GF)) := by
  unfold FundKnownVar; infer_instance

/-- `decodeFundingCreatedTlvs(b, lenient)` is `PqChain.Wire`'s strict or lenient decoder of the
set, as `lenient` says. -/
theorem wpFundDecodeBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ FundKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeFundingCreatedTlvs [])) (Val #b)) (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeOut _root_.PqChain.Wire.FundingCreatedTlvs.schema lenient (FundQ mp) bs err }} := by
  wp_start as ⟨#Henv, Hknown, #Hb⟩
  iunfold FundKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  wp_auto
  wp_apply (wpDecodeWith Errorf _root_.PqChain.Wire.FundingCreatedTlvs.schema
    iprop(WireEnv ∗ ∃ v0 : pqwire.FundingCreatedTlvs, «$r0_ptr» ↦ v0) (FundQ «$r0_ptr»)
    b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      iapply (wpFundFromRecords Errorf Sprintf «$r0_ptr» rsl rds rs)
    isplitr; iexact Henv
    iexists _; iexact «$r0»
  unfold DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy _root_.PqChain.Wire.FundingCreatedTlvs.schema lenient (toU8 bs) with
  | none =>
    simp only [hd]
    icases Hout with %He
    cases err with
    | nil => exact absurd rfl He
    | ok ie => ?_
    wp_auto
    iapply HΦ
    ipureintro; exact He
  | some r =>
    simp only [hd]
    icases Hout with ⟨%He, HQ⟩
    subst He
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; trivial
    iexact HQ

/-- `DecodeFundingCreatedTlvs(b)` is `PqChain.Wire`'s strict decoder of the set: it returns the
nil error and a struct holding the decoded set when `FundingCreatedTlvs.schema.decode`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeFundingCreatedTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ FundKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeFundingCreatedTlvs [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (FundQ mp) (_root_.PqChain.Wire.FundingCreatedTlvs.schema.decode (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpFundDecodeBy Errorf Sprintf b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeFundingCreatedTlvsLenient(b)` is `PqChain.Wire`'s lenient decoder of the set: it returns the
nil error and a struct holding the decoded set when `FundingCreatedTlvs.schema.decodeLenient`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeFundingCreatedTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ FundKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeFundingCreatedTlvsLenient [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (FundQ mp) (_root_.PqChain.Wire.FundingCreatedTlvs.schema.decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpFundDecodeBy Errorf Sprintf b bs true) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

end

end PqGoose
end Perennial
