import PqGoose.Wire.Closing
/-!
  # The `closing_complete` TLV set

  `pqwire.ClosingCompleteTlvs` against `PqChain.Wire.ClosingCompleteTlvs`:
  its encoder returns the bytes of the Lean schema's encoding, and its strict
  and lenient decoders return what the Lean schema's decoders return. Every
  field is optional: three partial signatures with nonce and three hybrid
  closer sets.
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

/-- A Go `ClosingCompleteTlvs` holds a Lean one: each optional pointer is nil exactly when
the Lean field is absent, and otherwise points to a value holding it. -/
noncomputable def CcRep (v : pqwire.ClosingCompleteTlvs) (r : _root_.PqChain.Wire.ClosingCompleteTlvs) : IProp GF :=
  iprop(OptPswn v.CloserNoClosee' r.closerNoClosee ∗
    OptPswn v.NoCloserClosee' r.noCloserClosee ∗
    OptPswn v.CloserAndClosee' r.closerAndClosee ∗
    OptHc v.HybridCloserNoClosee' r.hybridCloserNoClosee ∗
    OptHc v.HybridNoCloserClosee' r.hybridNoCloserClosee ∗
    OptHc v.HybridCloserAndClosee' r.hybridCloserAndClosee)

instance CcRep_persistent (v : pqwire.ClosingCompleteTlvs) (r : _root_.PqChain.Wire.ClosingCompleteTlvs) : Persistent (CcRep (GF := GF) v r) := by
  unfold CcRep; infer_instance

/-- `(*ClosingCompleteTlvs).records` returns Go records holding the Lean schema's records
of the set the struct holds. -/
theorem wpCcRecords (m : Loc) (v : pqwire.ClosingCompleteTlvs) (r : _root_.PqChain.Wire.ClosingCompleteTlvs) :
    {{ (m ↦□ v ∗ CcRep v r : IProp GF) }}
      (App (Val #(methods pqwire.ClosingCompleteTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice), RET #rsl;
        ∃ rds, rsl ↦* rds ∗ RecsRep rds (_root_.PqChain.Wire.ClosingCompleteTlvs.schema.toStream r).1 }} := by
  wp_start as ⟨#Hm, #Hrep⟩
  iunfold CcRep at Hrep
  icases Hrep with ⟨#Ho0, #Ho1, #Ho2, #Ho3, #Ho4, #Ho5⟩
  icases (pqwire.ClosingCompleteTlvs.ClosingCompleteTlvs_access_load_CloserNoClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf0, -⟩
  icases (pqwire.ClosingCompleteTlvs.ClosingCompleteTlvs_access_load_NoCloserClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  icases (pqwire.ClosingCompleteTlvs.ClosingCompleteTlvs_access_load_CloserAndClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  icases (pqwire.ClosingCompleteTlvs.ClosingCompleteTlvs_access_load_HybridCloserNoClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf3, -⟩
  icases (pqwire.ClosingCompleteTlvs.ClosingCompleteTlvs_access_load_HybridNoCloserClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf4, -⟩
  icases (pqwire.ClosingCompleteTlvs.ClosingCompleteTlvs_access_load_HybridCloserAndClosee (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf5, -⟩
  ihave HA := accRep_nil (GF := GF)
  try wp_auto
  have ha0 := wpAppendPswn (GF := GF) slice.nil ([]) 5 v.CloserNoClosee' r.closerNoClosee
  rw [show UInt64.toBitVec 5 = W64 5 from rfl] at ha0
  rw [show (slice.nil : GoSlice) = zero_val GoSlice from rfl] at ha0
  wp_apply ha0 $$ [HA] as %sl0 HA
  · isplitl [HA]; iexact HA; iexact Ho0
  try wp_auto
  have ha1 := wpAppendPswn (GF := GF) sl0 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee) 6 v.NoCloserClosee' r.noCloserClosee
  rw [show UInt64.toBitVec 6 = W64 6 from rfl] at ha1
  wp_apply ha1 $$ [HA] as %sl1 HA
  · isplitl [HA]; iexact HA; iexact Ho1
  try wp_auto
  have ha2 := wpAppendPswn (GF := GF) sl1 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee) 7 v.CloserAndClosee' r.closerAndClosee
  rw [show UInt64.toBitVec 7 = W64 7 from rfl] at ha2
  wp_apply ha2 $$ [HA] as %sl2 HA
  · isplitl [HA]; iexact HA; iexact Ho2
  try wp_auto
  have ha3 := wpAppendHc (GF := GF) sl2 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee) 45 v.HybridCloserNoClosee' r.hybridCloserNoClosee
  rw [show UInt64.toBitVec 45 = W64 45 from rfl] at ha3
  wp_apply ha3 $$ [HA] as %sl3 HA
  · isplitl [HA]; iexact HA; iexact Ho3
  try wp_auto
  have ha4 := wpAppendHc (GF := GF) sl3 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserNoClosee) 46 v.HybridNoCloserClosee' r.hybridNoCloserClosee
  rw [show UInt64.toBitVec 46 = W64 46 from rfl] at ha4
  wp_apply ha4 $$ [HA] as %sl4 HA
  · isplitl [HA]; iexact HA; iexact Ho4
  try wp_auto
  have ha5 := wpAppendHc (GF := GF) sl4 ([] ++ _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridNoCloserClosee) 47 v.HybridCloserAndClosee' r.hybridCloserAndClosee
  rw [show UInt64.toBitVec 47 = W64 47 from rfl] at ha5
  wp_apply ha5 $$ [HA] as %sl5 HA
  · isplitl [HA]; iexact HA; iexact Ho5
  iunfold AccRep at HA
  icases HA with ⟨%rds, Hrs, -, #Hrecs⟩
  try wp_auto
  iapply HΦ
  iexists rds
  isplitl [Hrs]
  · iexact Hrs
  simp only [List.nil_append] at *
  rw [show (_root_.PqChain.Wire.ClosingCompleteTlvs.schema.toStream r).1 = _root_.PqChain.Wire.Field.recordOpt r.closerNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.noCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.closerAndClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserNoClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridNoCloserClosee ++ _root_.PqChain.Wire.Field.recordOpt r.hybridCloserAndClosee from rfl]
  iexact Hrecs

/-- `(*ClosingCompleteTlvs).Encode` returns the bytes of `PqChain.Wire`'s encoding of the
set the struct holds. -/
theorem wpCcEncode (m : Loc) (v : pqwire.ClosingCompleteTlvs) (r : _root_.PqChain.Wire.ClosingCompleteTlvs) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v ∗ CcRep v r : IProp GF) }}
      (App (Val (m @!! pqwire.ClosingCompleteTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.ClosingCompleteTlvs.schema.encode r) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm, #Hrep⟩
  wp_auto
  wp_apply (wpCcRecords m v r) $$ [] as %rsl ⟨%rds, Hrs, #Hre⟩
  · isplitr; iexact Hm; iexact Hrep
  imod ownSlice_persist $$ Hrs with #Hrs
  try wp_auto
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hre
  try wp_auto
  iapply HΦ
  iframe

/-- What a decoded `ClosingCompleteTlvs` gives back: read access to a struct that holds
the Lean set. -/
noncomputable def CcQ (m : Loc) (r : _root_.PqChain.Wire.ClosingCompleteTlvs) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ CcRep v r)

/-- `(*ClosingCompleteTlvs).fromRecords` reads the set as `PqChain.Wire`'s schema reads it
from the same records, and returns the records of what it read. -/
theorem wpCcFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (m : Loc) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ ∃ v0 : pqwire.ClosingCompleteTlvs, m ↦ v0) ∗ rsl ↦*□ rds ∗ RecsRep rds rs :
        IProp GF) }}
      (App (Val #(methods pqwire.ClosingCompleteTlvs.ty.PointerType go!"fromRecords" #m)) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut _root_.PqChain.Wire.ClosingCompleteTlvs.schema (CcQ m) rs enc err }} := by
  wp_start as ⟨⟨#Henv, %v0, Hm⟩, #Hrs, #Hrep⟩
  try wp_auto
  have hx0 := wpOptPswn Errorf rsl rds rs 5
  rw [show UInt64.toBitVec 5 = W64 5 from rfl] at hx0
  wp_apply hx0 $$ [] as %p0 %e0 Hx0
  · isplitr; iexact Henv
    isplitr; iexact Hrs; iexact Hrep
  imod Hx0 with Hx0
  cases hl0 : _root_.PqChain.Wire.Field.lookupOpt 5 _root_.PqChain.Wire.PartialSigWithNonce rs with
  | none =>
    simp only [OptPswnOut, hl0]
    icases Hx0 with %He0
    cases e0 with
    | nil => exact absurd rfl He0
    | ok ie => ?_
    try wp_auto
    iapply HΦ
    have hn : _root_.PqChain.Wire.ClosingCompleteTlvs.schema.ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.ClosingCompleteTlvs.schema, hl0]
      try rfl
    simp only [ReadOut, hn]
    ipureintro; exact He0
  | some o0 =>
    simp only [OptPswnOut, hl0]
    icases Hx0 with ⟨%He0, #Ho0⟩
    subst He0
    try wp_auto
    have hx1 := wpOptPswn Errorf rsl rds rs 6
    rw [show UInt64.toBitVec 6 = W64 6 from rfl] at hx1
    wp_apply hx1 $$ [] as %p1 %e1 Hx1
    · isplitr; iexact Henv
      isplitr; iexact Hrs; iexact Hrep
    imod Hx1 with Hx1
    cases hl1 : _root_.PqChain.Wire.Field.lookupOpt 6 _root_.PqChain.Wire.PartialSigWithNonce rs with
    | none =>
      simp only [OptPswnOut, hl1]
      icases Hx1 with %He1
      cases e1 with
      | nil => exact absurd rfl He1
      | ok ie => ?_
      try wp_auto
      iapply HΦ
      have hn : _root_.PqChain.Wire.ClosingCompleteTlvs.schema.ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.ClosingCompleteTlvs.schema, hl0, hl1]
        try rfl
      simp only [ReadOut, hn]
      ipureintro; exact He1
    | some o1 =>
      simp only [OptPswnOut, hl1]
      icases Hx1 with ⟨%He1, #Ho1⟩
      subst He1
      try wp_auto
      have hx2 := wpOptPswn Errorf rsl rds rs 7
      rw [show UInt64.toBitVec 7 = W64 7 from rfl] at hx2
      wp_apply hx2 $$ [] as %p2 %e2 Hx2
      · isplitr; iexact Henv
        isplitr; iexact Hrs; iexact Hrep
      imod Hx2 with Hx2
      cases hl2 : _root_.PqChain.Wire.Field.lookupOpt 7 _root_.PqChain.Wire.PartialSigWithNonce rs with
      | none =>
        simp only [OptPswnOut, hl2]
        icases Hx2 with %He2
        cases e2 with
        | nil => exact absurd rfl He2
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        have hn : _root_.PqChain.Wire.ClosingCompleteTlvs.schema.ofRecords rs = none := by
          simp only [_root_.PqChain.Wire.ClosingCompleteTlvs.schema, hl0, hl1, hl2]
          try rfl
        simp only [ReadOut, hn]
        ipureintro; exact He2
      | some o2 =>
        simp only [OptPswnOut, hl2]
        icases Hx2 with ⟨%He2, #Ho2⟩
        subst He2
        try wp_auto
        have hx3 := wpOptHc Errorf rsl rds rs 45
        rw [show UInt64.toBitVec 45 = W64 45 from rfl] at hx3
        wp_apply hx3 $$ [] as %p3 %e3 Hx3
        · isplitr; iexact Henv
          isplitr; iexact Hrs; iexact Hrep
        imod Hx3 with Hx3
        cases hl3 : _root_.PqChain.Wire.Field.lookupOpt 45 _root_.PqChain.Wire.HybridCloserSig rs with
        | none =>
          simp only [OptHcOut, hl3]
          icases Hx3 with %He3
          cases e3 with
          | nil => exact absurd rfl He3
          | ok ie => ?_
          try wp_auto
          iapply HΦ
          have hn : _root_.PqChain.Wire.ClosingCompleteTlvs.schema.ofRecords rs = none := by
            simp only [_root_.PqChain.Wire.ClosingCompleteTlvs.schema, hl0, hl1, hl2, hl3]
            try rfl
          simp only [ReadOut, hn]
          ipureintro; exact He3
        | some o3 =>
          simp only [OptHcOut, hl3]
          icases Hx3 with ⟨%He3, #Ho3⟩
          subst He3
          try wp_auto
          have hx4 := wpOptHc Errorf rsl rds rs 46
          rw [show UInt64.toBitVec 46 = W64 46 from rfl] at hx4
          wp_apply hx4 $$ [] as %p4 %e4 Hx4
          · isplitr; iexact Henv
            isplitr; iexact Hrs; iexact Hrep
          imod Hx4 with Hx4
          cases hl4 : _root_.PqChain.Wire.Field.lookupOpt 46 _root_.PqChain.Wire.HybridCloserSig rs with
          | none =>
            simp only [OptHcOut, hl4]
            icases Hx4 with %He4
            cases e4 with
            | nil => exact absurd rfl He4
            | ok ie => ?_
            try wp_auto
            iapply HΦ
            have hn : _root_.PqChain.Wire.ClosingCompleteTlvs.schema.ofRecords rs = none := by
              simp only [_root_.PqChain.Wire.ClosingCompleteTlvs.schema, hl0, hl1, hl2, hl3, hl4]
              try rfl
            simp only [ReadOut, hn]
            ipureintro; exact He4
          | some o4 =>
            simp only [OptHcOut, hl4]
            icases Hx4 with ⟨%He4, #Ho4⟩
            subst He4
            try wp_auto
            have hx5 := wpOptHc Errorf rsl rds rs 47
            rw [show UInt64.toBitVec 47 = W64 47 from rfl] at hx5
            wp_apply hx5 $$ [] as %p5 %e5 Hx5
            · isplitr; iexact Henv
              isplitr; iexact Hrs; iexact Hrep
            imod Hx5 with Hx5
            cases hl5 : _root_.PqChain.Wire.Field.lookupOpt 47 _root_.PqChain.Wire.HybridCloserSig rs with
            | none =>
              simp only [OptHcOut, hl5]
              icases Hx5 with %He5
              cases e5 with
              | nil => exact absurd rfl He5
              | ok ie => ?_
              try wp_auto
              iapply HΦ
              have hn : _root_.PqChain.Wire.ClosingCompleteTlvs.schema.ofRecords rs = none := by
                simp only [_root_.PqChain.Wire.ClosingCompleteTlvs.schema, hl0, hl1, hl2, hl3, hl4, hl5]
                try rfl
              simp only [ReadOut, hn]
              ipureintro; exact He5
            | some o5 =>
              simp only [OptHcOut, hl5]
              icases Hx5 with ⟨%He5, #Ho5⟩
              subst He5
              try wp_auto
              imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
              try wp_auto
              let r : _root_.PqChain.Wire.ClosingCompleteTlvs := ⟨o0, o1, o2, o3, o4, o5⟩
              have hs : _root_.PqChain.Wire.ClosingCompleteTlvs.schema.ofRecords rs = some r := by
                simp only [_root_.PqChain.Wire.ClosingCompleteTlvs.schema, hl0, hl1, hl2, hl3, hl4, hl5]
                rfl
              iapply wp_fupd
              wp_apply (wpCcRecords m _ r) $$ [] as %enc ⟨%eds, Henc, #Herep⟩
              · isplitr; iexact Hm
                iunfold CcRep
                isplitr; iexact Ho0
                isplitr; iexact Ho1
                isplitr; iexact Ho2
                isplitr; iexact Ho3
                isplitr; iexact Ho4
                iexact Ho5
              try wp_auto
              imod ownSlice_persist $$ Henc with #Henc
              imodintro
              iapply HΦ
              simp only [ReadOut, hs]
              isplitr
              · ipureintro; trivial
              isplitr
              · iexists eds
                isplitr; iexact Henc
                rw [show _root_.PqChain.Wire.ClosingCompleteTlvs.records r = (_root_.PqChain.Wire.ClosingCompleteTlvs.schema.toStream r).1 from rfl]
                iexact Herep
              iunfold CcQ
              iexists _
              isplitr
              · iexact Hm
              iunfold CcRep
              isplitr; iexact Ho0
              isplitr; iexact Ho1
              isplitr; iexact Ho2
              isplitr; iexact Ho3
              isplitr; iexact Ho4
              iexact Ho5

/-- The package variable `closingCompleteKnown` holds the schema's known types. -/
noncomputable def CcKnownVar : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.closingCompleteKnown ↦□ ksl ∗
    ksl ↦*□ _root_.PqChain.Wire.ClosingCompleteTlvs.schema.known.map UInt64.toBitVec)

instance CcKnownVar_persistent : Persistent (CcKnownVar (GF := GF)) := by
  unfold CcKnownVar; infer_instance

/-- `decodeClosingCompleteTlvs(b, lenient)` is `PqChain.Wire`'s strict or lenient decoder of the
set, as `lenient` says. -/
theorem wpCcDecodeBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ CcKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeClosingCompleteTlvs [])) (Val #b)) (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeOut _root_.PqChain.Wire.ClosingCompleteTlvs.schema lenient (CcQ mp) bs err }} := by
  wp_start as ⟨#Henv, Hknown, #Hb⟩
  iunfold CcKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  wp_auto
  wp_apply (wpDecodeWith Errorf _root_.PqChain.Wire.ClosingCompleteTlvs.schema
    iprop(WireEnv ∗ ∃ v0 : pqwire.ClosingCompleteTlvs, «$r0_ptr» ↦ v0) (CcQ «$r0_ptr»)
    b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      iapply (wpCcFromRecords Errorf Sprintf «$r0_ptr» rsl rds rs)
    isplitr; iexact Henv
    iexists _; iexact «$r0»
  unfold DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy _root_.PqChain.Wire.ClosingCompleteTlvs.schema lenient (toU8 bs) with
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

/-- `DecodeClosingCompleteTlvs(b)` is `PqChain.Wire`'s strict decoder of the set: it returns the
nil error and a struct holding the decoded set when `ClosingCompleteTlvs.schema.decode`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeClosingCompleteTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ CcKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeClosingCompleteTlvs [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (CcQ mp) (_root_.PqChain.Wire.ClosingCompleteTlvs.schema.decode (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpCcDecodeBy Errorf Sprintf b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeClosingCompleteTlvsLenient(b)` is `PqChain.Wire`'s lenient decoder of the set: it returns the
nil error and a struct holding the decoded set when `ClosingCompleteTlvs.schema.decodeLenient`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeClosingCompleteTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ CcKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeClosingCompleteTlvsLenient [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (CcQ mp) (_root_.PqChain.Wire.ClosingCompleteTlvs.schema.decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpCcDecodeBy Errorf Sprintf b bs true) $$ [] as %mp %err Hout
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
