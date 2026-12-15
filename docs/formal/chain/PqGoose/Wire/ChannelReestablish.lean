import PqGoose.Wire.RevokeAndAck
/-!
  # The `channel_reestablish` TLV set

  `pqwire.ChannelReestablishTlvs` against
  `PqChain.Wire.ChannelReestablishTlvs`: its encoder returns the bytes of the
  Lean schema's encoding, and its strict and lenient decoders return what the
  Lean schema's decoders return. The set carries the two nonce lists and the
  optional flag `turn_unfinished`, whose value must be empty.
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

/-- A Go `ChannelReestablishTlvs` holds a Lean one: each nonce slice holds the
Lean list, and the flag is set exactly when the Lean flag is present. -/
noncomputable def ReestRep (v : pqwire.ChannelReestablishTlvs)
    (r : _root_.PqChain.Wire.ChannelReestablishTlvs) : IProp GF :=
  iprop(⌜v.TurnUnfinished' = r.turnUnfinished.isSome⌝ ∗
    FnsRep v.NextLocalNonces' r.nextLocalNonces.val.1 ∗
    FnsRep v.NextHybridNonces' r.nextHybridNonces.val.1)

instance ReestRep_persistent (v : pqwire.ChannelReestablishTlvs)
    (r : _root_.PqChain.Wire.ChannelReestablishTlvs) : Persistent (ReestRep (GF := GF) v r) := by
  unfold ReestRep; infer_instance

/-- `(*ChannelReestablishTlvs).records` returns the nil error and Go records
holding the Lean schema's records of the set the struct holds. -/
theorem wpReestRecords (m : Loc) (v : pqwire.ChannelReestablishTlvs)
    (r : _root_.PqChain.Wire.ChannelReestablishTlvs) :
    {{ (m ↦□ v ∗ ReestRep v r : IProp GF) }}
      (App (Val #(methods pqwire.ChannelReestablishTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice) (err : GoInterface), RET (PairV #rsl #err);
        ⌜err = interface.nil⌝ ∗
        ∃ rds, rsl ↦*□ rds ∗
          RecsRep rds (_root_.PqChain.Wire.ChannelReestablishTlvs.schema.toStream r).1 }} := by
  wp_start as ⟨#Hm, #Hrep⟩
  iunfold ReestRep at Hrep
  icases Hrep with ⟨%hf, #Hl, #Hh⟩
  iunfold FnsRep at Hl
  iunfold FnsRep at Hh
  icases Hl with ⟨%gl, #Hgl, %Hfl⟩
  icases Hh with ⟨%gh, #Hgh, %Hfh⟩
  icases (pqwire.ChannelReestablishTlvs.ChannelReestablishTlvs_access_load_NextLocalNonces (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hfl, -⟩
  icases (pqwire.ChannelReestablishTlvs.ChannelReestablishTlvs_access_load_NextHybridNonces (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hfh, -⟩
  wp_auto
  wp_apply (wpEncodeFundingNonces v.NextLocalNonces' gl r.nextLocalNonces.val Hfl) $$ []
    as %b1 %e1 ⟨%He1, Hb1, -⟩
  · iexact Hgl
  subst He1
  imod ownSlice_persist $$ Hb1 with #Hb1
  try wp_auto
  wp_apply (wpEncodeFundingNonces v.NextHybridNonces' gh r.nextHybridNonces.val Hfh) $$ []
    as %b2 %e2 ⟨%He2, Hb2, -⟩
  · iexact Hgh
  subst He2
  imod ownSlice_persist $$ Hb2 with #Hb2
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply wp_slice_literal (V := pqwire.Record)
  isplitr
  · ipureintro; rfl
  iintro %rsl ⟨Hrsl, Hcap⟩
  rw [show sint.nat (W64 (0 + 1)) = 1 from rfl] at *
  simp only [List.set_cons_succ, List.set_cons_zero]
  icases (pqwire.ChannelReestablishTlvs.ChannelReestablishTlvs_access_load_TurnUnfinished (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hft, -⟩
  try wp_auto
  have hb : (_root_.PqChain.Wire.ChannelReestablishTlvs.schema.toStream r).1 =
      [r.nextLocalNonces.toRecord, r.nextHybridNonces.toRecord] ++
        _root_.PqChain.Wire.Field.recordOpt r.turnUnfinished := rfl
  rw [hb]
  cases htu : r.turnUnfinished with
  | none =>
    rw [htu] at hf
    rw [hf, show (none : Option (_root_.PqChain.Wire.Field 74 Unit)).isSome = false from rfl]
    imod ownSlice_persist $$ Hrsl with #Hrsl
    try wp_auto
    iapply HΦ
    isplitr
    · ipureintro; trivial
    iexists _
    isplitr
    · iexact Hrsl
    simp only [RecsRep, _root_.PqChain.Wire.Field.recordOpt, _root_.PqChain.Wire.Field.toRecord,
      List.append_nil]
    isplitr
    · ipureintro; rfl
    simp only [List.zip_cons_cons, List.zip_nil_left]
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Hb1
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Hb2
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | some f =>
    rw [htu] at hf
    rw [hf, show (some f).isSome = true from rfl]
    try wp_auto
    wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %e ⟨He, -⟩
    imod ownSlice_persist $$ He with #He
    try wp_auto
    wp_apply wpRec
    try wp_auto
    wp_apply wp_slice_literal (V := pqwire.Record)
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    try wp_auto
    wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) _ _ _ _
      (DFrac.own 1) $$ [Hrsl Hcap Hsingle] as %grown ⟨Hgrown, -, -⟩
    · isplitl [Hrsl]
      · iexact Hrsl
      isplitl [Hcap]
      · iexact Hcap
      iexact Hsingle
    imod ownSlice_persist $$ Hgrown with #Hgrown
    try wp_auto
    iapply HΦ
    isplitr
    · ipureintro; trivial
    iexists _
    isplitr
    · iexact Hgrown
    simp only [RecsRep, _root_.PqChain.Wire.Field.recordOpt, _root_.PqChain.Wire.Field.toRecord]
    isplitr
    · ipureintro; rfl
    simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_left]
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Hb1
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iexact Hb2
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · rw [show List.replicate (go.arrayLiteralSize []).toNat (zero_val w8) = ofU8 [] from rfl]
      iexact He
    iapply BigSepL.bigSepL_nil.2
    iempintro

/-- `(*ChannelReestablishTlvs).Encode` returns the bytes of `PqChain.Wire`'s
encoding of the set the struct holds, and the nil error. -/
theorem wpReestEncode (m : Loc) (v : pqwire.ChannelReestablishTlvs)
    (r : _root_.PqChain.Wire.ChannelReestablishTlvs) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v ∗ ReestRep v r : IProp GF) }}
      (App (Val (m @!! pqwire.ChannelReestablishTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice) (err : GoInterface), RET (PairV #out #err);
        ⌜err = interface.nil⌝ ∗
        out ↦* ofU8 (_root_.PqChain.Wire.ChannelReestablishTlvs.schema.encode r) ∗
          ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm, #Hrep⟩
  wp_auto
  wp_apply (wpReestRecords m v r) $$ [] as %rsl %e ⟨%He, %rds, #Hrs, #Hrecs⟩
  · isplitr; iexact Hm; iexact Hrep
  subst He
  try wp_auto
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hrecs
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro; trivial
  iframe

/-- What a decoded `ChannelReestablishTlvs` gives back: read access to a struct
that holds the Lean set. -/
noncomputable def ReestQ (m : Loc) (r : _root_.PqChain.Wire.ChannelReestablishTlvs) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ ReestRep v r)

/-- `(*ChannelReestablishTlvs).fromRecords` reads the set as `PqChain.Wire`'s schema reads it
from the same records, and returns the records of what it read. It sets the
flag only when the record is present, so it starts from a struct whose flag
is clear, as the decoder's `new(ChannelReestablishTlvs)` is. -/
theorem wpReestFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (m : Loc) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ ∃ v0 : pqwire.ChannelReestablishTlvs, m ↦ v0 ∗ ⌜v0.TurnUnfinished' = false⌝) ∗ rsl ↦*□ rds ∗ RecsRep rds rs :
        IProp GF) }}
      (App (Val #(methods pqwire.ChannelReestablishTlvs.ty.PointerType go!"fromRecords" #m)) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut _root_.PqChain.Wire.ChannelReestablishTlvs.schema (ReestQ m) rs enc err }} := by
  wp_start as ⟨⟨#Henv, %v0, Hm, %Hv0⟩, #Hrs, #Hrep⟩
  try wp_auto
  have hr0 := wpRequired Errorf rsl rds rs 22
  rw [show UInt64.toBitVec 22 = W64 22 from rfl] at hr0
  wp_apply hr0 $$ [] as %s0 %e0 Hr0
  · isplitr; iexact Henv
    isplitr; iexact Hrs; iexact Hrep
  cases hf0 : rs.find? (fun r => r.type == 22) with
  | none =>
    simp only [RequiredOut, hf0]
    icases Hr0 with %He0
    cases e0 with
    | nil => exact absurd rfl He0
    | ok ie => ?_
    try wp_auto
    iapply HΦ
    have hn : _root_.PqChain.Wire.ChannelReestablishTlvs.schema.ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.ChannelReestablishTlvs.schema]
      rw [_root_.PqGoose.Wire.lookup_eq 22 _ rs, hf0]
      rfl
    simp only [ReadOut, hn]
    ipureintro; exact He0
  | some q0 =>
    simp only [RequiredOut, hf0]
    icases Hr0 with ⟨%He0, #Hv0⟩
    subst He0
    try wp_auto
    wp_apply (wpDecodeFundingNoncesU8 Errorf s0 q0.value.1) $$ [] as %n0 %f0 Hn0
    · isplitr; iexact Henv; iexact Hv0
    cases hd0 : _root_.PqChain.Wire.WholeCodec.decode
        (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) q0.value.1 with
    | none =>
      simp only [FnsOut, hd0]
      icases Hn0 with %Hf0
      cases f0 with
      | nil => exact absurd rfl Hf0
      | ok ie => ?_
      try wp_auto
      iapply HΦ
      have hn : _root_.PqChain.Wire.ChannelReestablishTlvs.schema.ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.ChannelReestablishTlvs.schema]
        rw [_root_.PqGoose.Wire.lookup_eq 22 _ rs, hf0]
        simp only [hd0, Option.map_none]
        try rfl
      simp only [ReadOut, hn]
      ipureintro; exact Hf0
    | some l0 =>
      simp only [FnsOut, hd0]
      icases Hn0 with ⟨%Hf0, %g0, #Hg0, %Hfa0⟩
      subst Hf0
      have hlk0 : _root_.PqChain.Wire.Field.lookup 22
          (_root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) rs = some ⟨l0⟩ := by
        rw [_root_.PqGoose.Wire.lookup_eq 22 _ rs, hf0]
        simp only [hd0, Option.map_some]
      try wp_auto
      have hr1 := wpRequired Errorf rsl rds rs 62
      rw [show UInt64.toBitVec 62 = W64 62 from rfl] at hr1
      wp_apply hr1 $$ [] as %s1 %e1 Hr1
      · isplitr; iexact Henv
        isplitr; iexact Hrs; iexact Hrep
      cases hf1 : rs.find? (fun r => r.type == 62) with
      | none =>
        simp only [RequiredOut, hf1]
        icases Hr1 with %He1
        cases e1 with
        | nil => exact absurd rfl He1
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        have hn : _root_.PqChain.Wire.ChannelReestablishTlvs.schema.ofRecords rs = none := by
          simp only [_root_.PqChain.Wire.ChannelReestablishTlvs.schema]
          rw [hlk0, _root_.PqGoose.Wire.lookup_eq 62 _ rs, hf1]
          rfl
        simp only [ReadOut, hn]
        ipureintro; exact He1
      | some q1 =>
        simp only [RequiredOut, hf1]
        icases Hr1 with ⟨%He1, #Hv1⟩
        subst He1
        try wp_auto
        wp_apply (wpDecodeFundingNoncesU8 Errorf s1 q1.value.1) $$ [] as %n1 %f1 Hn1
        · isplitr; iexact Henv; iexact Hv1
        cases hd1 : _root_.PqChain.Wire.WholeCodec.decode
            (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) q1.value.1 with
        | none =>
          simp only [FnsOut, hd1]
          icases Hn1 with %Hf1
          cases f1 with
          | nil => exact absurd rfl Hf1
          | ok ie => ?_
          try wp_auto
          iapply HΦ
          have hn : _root_.PqChain.Wire.ChannelReestablishTlvs.schema.ofRecords rs = none := by
            simp only [_root_.PqChain.Wire.ChannelReestablishTlvs.schema]
            rw [hlk0, _root_.PqGoose.Wire.lookup_eq 62 _ rs, hf1]
            simp only [hd1, Option.map_none]
            try rfl
          simp only [ReadOut, hn]
          ipureintro; exact Hf1
        | some l1 =>
          simp only [FnsOut, hd1]
          icases Hn1 with ⟨%Hf1, %g1, #Hg1, %Hfa1⟩
          subst Hf1
          have hlk1 : _root_.PqChain.Wire.Field.lookup 62
              (_root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) rs = some ⟨l1⟩ := by
            rw [_root_.PqGoose.Wire.lookup_eq 62 _ rs, hf1]
            simp only [hd1, Option.map_some]
          try wp_auto
          have hl2 := wpLookup (GF := GF) rsl rds rs 74
          rw [show UInt64.toBitVec 74 = W64 74 from rfl] at hl2
          wp_apply hl2 $$ [] as %rd2 %ok2 Hlk2
          · isplitr; iexact Hrs; iexact Hrep
          cases hf2 : rs.find? (fun r => r.type == 74) with
          | none =>
            simp only [LookupOut, hf2]
            icases Hlk2 with %Hok2
            subst Hok2
            have hlk2 : _root_.PqChain.Wire.Field.lookupOpt 74 Unit rs = some none := by
              simp only [_root_.PqChain.Wire.Field.lookupOpt, hf2]
            try wp_auto
            imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
            try wp_auto
            let r : _root_.PqChain.Wire.ChannelReestablishTlvs := ⟨⟨l0⟩, ⟨l1⟩, none⟩
            have hs : _root_.PqChain.Wire.ChannelReestablishTlvs.schema.ofRecords rs = some r := by
              simp only [_root_.PqChain.Wire.ChannelReestablishTlvs.schema]
              rw [hlk0, hlk1, hlk2]
              rfl
            wp_apply (wpReestRecords m _ r) $$ [] as %enc %ee ⟨%Hee, %eds, #Henc, #Herep⟩
            · isplitr; iexact Hm
              iunfold ReestRep
              isplitr
              · ipureintro; first | rfl | exact Hv0 | simp [Hv0]
              isplitr
              · iunfold FnsRep; iexists g0; isplitr; iexact Hg0; ipureintro; exact Hfa0
              iunfold FnsRep; iexists g1; isplitr; iexact Hg1; ipureintro; exact Hfa1
            subst Hee
            try wp_auto
            iapply HΦ
            simp only [ReadOut, hs]
            isplitr
            · ipureintro; trivial
            isplitr
            · iexists eds
              isplitr; iexact Henc
              rw [show _root_.PqChain.Wire.ChannelReestablishTlvs.records r =
                (_root_.PqChain.Wire.ChannelReestablishTlvs.schema.toStream r).1 from rfl]
              iexact Herep
            iunfold ReestQ
            iexists _
            isplitr
            · iexact Hm
            iunfold ReestRep
            isplitr
            · ipureintro; first | rfl | exact Hv0 | simp [Hv0]
            isplitr
            · iunfold FnsRep; iexists g0; isplitr; iexact Hg0; ipureintro; exact Hfa0
            iunfold FnsRep; iexists g1; isplitr; iexact Hg1; ipureintro; exact Hfa1
          | some q2 =>
            simp only [LookupOut, hf2]
            icases Hlk2 with ⟨%Hok2, #Hv2⟩
            obtain ⟨Hok2, Hty2⟩ := Hok2
            subst Hok2
            ihave %Hl2 := ownSlice_len $$ Hv2
            have hty2 : q2.type = 74 := by
              have := List.find?_some hf2; simpa using this
            try wp_auto
            by_cases hq2 : q2.value.1 = []
            · have hz : rd2.Value'.len = W64 0 := by
                rw [hq2] at Hl2; simp [ofU8] at Hl2; word
              simp only [hz, decide_true, Bool.not_true]
              try wp_auto
              have hlk2 : _root_.PqChain.Wire.Field.lookupOpt 74 Unit rs = some (some ⟨()⟩) := by
                simp only [_root_.PqChain.Wire.Field.lookupOpt, hf2, _root_.PqChain.Wire.Field.ofRecord, hty2]
                simp [_root_.PqChain.Wire.WholeCodec.decode, hq2]
              imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
              try wp_auto
              let r : _root_.PqChain.Wire.ChannelReestablishTlvs := ⟨⟨l0⟩, ⟨l1⟩, (some ⟨()⟩)⟩
              have hs : _root_.PqChain.Wire.ChannelReestablishTlvs.schema.ofRecords rs = some r := by
                simp only [_root_.PqChain.Wire.ChannelReestablishTlvs.schema]
                rw [hlk0, hlk1, hlk2]
                rfl
              wp_apply (wpReestRecords m _ r) $$ [] as %enc %ee ⟨%Hee, %eds, #Henc, #Herep⟩
              · isplitr; iexact Hm
                iunfold ReestRep
                isplitr
                · ipureintro; first | rfl | exact Hv0 | simp [Hv0]
                isplitr
                · iunfold FnsRep; iexists g0; isplitr; iexact Hg0; ipureintro; exact Hfa0
                iunfold FnsRep; iexists g1; isplitr; iexact Hg1; ipureintro; exact Hfa1
              subst Hee
              try wp_auto
              iapply HΦ
              simp only [ReadOut, hs]
              isplitr
              · ipureintro; trivial
              isplitr
              · iexists eds
                isplitr; iexact Henc
                rw [show _root_.PqChain.Wire.ChannelReestablishTlvs.records r =
                  (_root_.PqChain.Wire.ChannelReestablishTlvs.schema.toStream r).1 from rfl]
                iexact Herep
              iunfold ReestQ
              iexists _
              isplitr
              · iexact Hm
              iunfold ReestRep
              isplitr
              · ipureintro; first | rfl | exact Hv0 | simp [Hv0]
              isplitr
              · iunfold FnsRep; iexists g0; isplitr; iexact Hg0; ipureintro; exact Hfa0
              iunfold FnsRep; iexists g1; isplitr; iexact Hg1; ipureintro; exact Hfa1
            · have hnz : rd2.Value'.len ≠ W64 0 := by
                intro h; apply hq2; rw [h] at Hl2; have := Hl2.1; simp [ofU8] at this; exact List.eq_nil_of_length_eq_zero (by rw [this]; rfl)
              simp only [decide_eq_false hnz, Bool.not_false]
              try wp_auto
              wp_apply (wpBadLen Errorf) $$ [] as %eb %Heb
              · iexact Henv
              try wp_auto
              iapply HΦ
              have hn : _root_.PqChain.Wire.ChannelReestablishTlvs.schema.ofRecords rs = none := by
                simp only [_root_.PqChain.Wire.ChannelReestablishTlvs.schema]
                rw [hlk0, hlk1]
                simp [_root_.PqChain.Wire.Field.lookupOpt, hf2, _root_.PqChain.Wire.Field.ofRecord, hty2,
                  _root_.PqChain.Wire.WholeCodec.decode, hq2]
              simp only [ReadOut, hn]
              ipureintro; exact Heb

/-- The package variable `channelReestablishKnown` holds the schema's known types. -/
noncomputable def ReestKnownVar : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.channelReestablishKnown ↦□ ksl ∗
    ksl ↦*□ _root_.PqChain.Wire.ChannelReestablishTlvs.schema.known.map UInt64.toBitVec)

instance ReestKnownVar_persistent : Persistent (ReestKnownVar (GF := GF)) := by
  unfold ReestKnownVar; infer_instance

/-- `decodeChannelReestablishTlvs(b, lenient)` is `PqChain.Wire`'s strict or lenient decoder of the
set, as `lenient` says. -/
theorem wpReestDecodeBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ ReestKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeChannelReestablishTlvs [])) (Val #b)) (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeOut _root_.PqChain.Wire.ChannelReestablishTlvs.schema lenient (ReestQ mp) bs err }} := by
  wp_start as ⟨#Henv, Hknown, #Hb⟩
  iunfold ReestKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  wp_auto
  wp_apply (wpDecodeWith Errorf _root_.PqChain.Wire.ChannelReestablishTlvs.schema
    iprop(WireEnv ∗ ∃ v0 : pqwire.ChannelReestablishTlvs, «$r0_ptr» ↦ v0 ∗ ⌜v0.TurnUnfinished' = false⌝) (ReestQ «$r0_ptr»)
    b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      iapply (wpReestFromRecords Errorf Sprintf «$r0_ptr» rsl rds rs)
    isplitr; iexact Henv
    iexists _; isplitl; iexact «$r0»; ipureintro; rfl
  unfold DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy _root_.PqChain.Wire.ChannelReestablishTlvs.schema lenient (toU8 bs) with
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

/-- `DecodeChannelReestablishTlvs(b)` is `PqChain.Wire`'s strict decoder of the set: it returns the
nil error and a struct holding the decoded set when `ChannelReestablishTlvs.schema.decode`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeChannelReestablishTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ ReestKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeChannelReestablishTlvs [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (ReestQ mp) (_root_.PqChain.Wire.ChannelReestablishTlvs.schema.decode (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpReestDecodeBy Errorf Sprintf b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeChannelReestablishTlvsLenient(b)` is `PqChain.Wire`'s lenient decoder of the set: it returns the
nil error and a struct holding the decoded set when `ChannelReestablishTlvs.schema.decodeLenient`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeChannelReestablishTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ ReestKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeChannelReestablishTlvsLenient [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (ReestQ mp) (_root_.PqChain.Wire.ChannelReestablishTlvs.schema.decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpReestDecodeBy Errorf Sprintf b bs true) $$ [] as %mp %err Hout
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
