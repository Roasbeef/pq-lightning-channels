import PqGoose.Wire.Lists
/-!
  # The `revoke_and_ack` TLV set

  `pqwire.RevokeAndAckTlvs` against `PqChain.Wire.RevokeAndAckTlvs`: its
  encoder returns the bytes of the Lean schema's encoding and the nil error,
  and its strict and lenient decoders return what the Lean schema's decoders
  return.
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

/-- A Go slice of funding nonces holds a Lean list: read access to entries
that hold the Lean entries. -/
noncomputable def FnsRep (sl : GoSlice) (l : List _root_.PqChain.Wire.FundingNonce) : IProp GF :=
  iprop(∃ gs, sl ↦*□ gs ∗ ⌜List.Forall₂ FnRep gs l⌝)

instance FnsRep_persistent (sl : GoSlice) (l : List _root_.PqChain.Wire.FundingNonce) :
    Persistent (FnsRep (GF := GF) sl l) := by
  unfold FnsRep; infer_instance

/-- A Go `RevokeAndAckTlvs` holds a Lean one: each array holds the bytes of
the Lean field, and each nonce slice holds the Lean list. -/
noncomputable def RevokeRep (v : pqwire.RevokeAndAckTlvs)
    (r : _root_.PqChain.Wire.RevokeAndAckTlvs) : IProp GF :=
  iprop(⌜v.PerCommitmentHash'.arr = ofU8 r.perCommitmentHash.val.1 ∧
      v.NextPqHtlcKey'.arr = ofU8 r.nextPqHtlcKey.val.1 ∧
      v.NextPerCommitmentPoint'.arr = ofU8 r.nextPerCommitmentPoint.val.1⌝ ∗
    FnsRep v.NextLocalNonces' r.nextLocalNonces.val.1 ∗
    FnsRep v.NextHybridNonces' r.nextHybridNonces.val.1)

instance RevokeRep_persistent (v : pqwire.RevokeAndAckTlvs)
    (r : _root_.PqChain.Wire.RevokeAndAckTlvs) : Persistent (RevokeRep (GF := GF) v r) := by
  unfold RevokeRep; infer_instance

/-- `(*RevokeAndAckTlvs).records` returns the nil error and Go records holding
the Lean schema's records of the set the struct holds. -/
theorem wpRevokeRecords (m : Loc) (v : pqwire.RevokeAndAckTlvs)
    (r : _root_.PqChain.Wire.RevokeAndAckTlvs) :
    {{ (m ↦□ v ∗ RevokeRep v r : IProp GF) }}
      (App (Val #(methods pqwire.RevokeAndAckTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice) (err : GoInterface), RET (PairV #rsl #err);
        ⌜err = interface.nil⌝ ∗
        ∃ rds, rsl ↦*□ rds ∗
          RecsRep rds (_root_.PqChain.Wire.RevokeAndAckTlvs.schema.toStream r).1 }} := by
  wp_start as ⟨#Hm, #Hrep⟩
  iunfold RevokeRep at Hrep
  icases Hrep with ⟨%h, #Hl, #Hh⟩
  iunfold FnsRep at Hl
  iunfold FnsRep at Hh
  icases Hl with ⟨%gl, #Hgl, %Hfl⟩
  icases Hh with ⟨%gh, #Hgh, %Hfh⟩
  obtain ⟨h1, h2, h3⟩ := h
  icases (pqwire.RevokeAndAckTlvs.RevokeAndAckTlvs_access_load_NextLocalNonces (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hfl, -⟩
  icases (pqwire.RevokeAndAckTlvs.RevokeAndAckTlvs_access_load_NextHybridNonces (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hfh, -⟩
  icases (pqwire.RevokeAndAckTlvs.RevokeAndAckTlvs_access_load_PerCommitmentHash (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  ihave #Hs1 := slice_array_dq (GF := GF) _ 32 v.PerCommitmentHash' DFrac.discard
    (by rw [h1]; simp [r.perCommitmentHash.val.2]) $$ Hf1
  icases (pqwire.RevokeAndAckTlvs.RevokeAndAckTlvs_access_load_NextPqHtlcKey (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  ihave #Hs2 := slice_array_dq (GF := GF) _ 48 v.NextPqHtlcKey' DFrac.discard
    (by rw [h2]; simp [r.nextPqHtlcKey.val.2]) $$ Hf2
  icases (pqwire.RevokeAndAckTlvs.RevokeAndAckTlvs_access_load_NextPerCommitmentPoint (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf3, -⟩
  ihave #Hs3 := slice_array_dq (GF := GF) _ 67 v.NextPerCommitmentPoint' DFrac.discard
    (by rw [h3]; simp [r.nextPerCommitmentPoint.val.2]) $$ Hf3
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
  rw [slice_arrayIndexRef_zeroW]
  wp_apply wpRec
  try wp_auto
  rw [slice_arrayIndexRef_zeroW]
  wp_apply wpRec
  try wp_auto
  rw [slice_arrayIndexRef_zeroW]
  wp_apply wpRec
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
  isplitr
  · ipureintro; trivial
  iexists _
  isplitr
  · iexact Hrsl
  rw [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
    show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl,
    show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl]
  simp only [List.set_cons_succ, List.set_cons_zero]
  simp only [RecsRep, _root_.PqChain.Wire.RevokeAndAckTlvs.schema,
    _root_.PqChain.Wire.RevokeAndAckTlvs.records, _root_.PqChain.Wire.Field.toRecord]
  isplitr
  · ipureintro; rfl
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iexact Hb1
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.perCommitmentHash.val) =
      v.PerCommitmentHash'.arr from by rw [h1]; rfl]
    iexact Hs1
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextPqHtlcKey.val) =
      v.NextPqHtlcKey'.arr from by rw [h2]; rfl]
    iexact Hs2
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextPerCommitmentPoint.val) =
      v.NextPerCommitmentPoint'.arr from by rw [h3]; rfl]
    iexact Hs3
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iexact Hb2
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- `(*RevokeAndAckTlvs).Encode` returns the bytes of `PqChain.Wire`'s
encoding of the set the struct holds, and the nil error. -/
theorem wpRevokeEncode (m : Loc) (v : pqwire.RevokeAndAckTlvs)
    (r : _root_.PqChain.Wire.RevokeAndAckTlvs) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v ∗ RevokeRep v r : IProp GF) }}
      (App (Val (m @!! pqwire.RevokeAndAckTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice) (err : GoInterface), RET (PairV #out #err);
        ⌜err = interface.nil⌝ ∗
        out ↦* ofU8 (_root_.PqChain.Wire.RevokeAndAckTlvs.schema.encode r) ∗
          ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm, #Hrep⟩
  wp_auto
  wp_apply (wpRevokeRecords m v r) $$ [] as %rsl %e ⟨%He, %rds, #Hrs, #Hrecs⟩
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

/-- What a decoded `RevokeAndAckTlvs` gives back: read access to a struct
that holds the Lean set. -/
noncomputable def RevokeQ (m : Loc) (r : _root_.PqChain.Wire.RevokeAndAckTlvs) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ RevokeRep v r)

/-- `(*RevokeAndAckTlvs).fromRecords` reads the set as `PqChain.Wire`'s schema reads it
from the same records, and returns the records of what it read. -/
theorem wpRevokeFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (m : Loc) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ ∃ v0 : pqwire.RevokeAndAckTlvs, m ↦ v0) ∗ rsl ↦*□ rds ∗ RecsRep rds rs :
        IProp GF) }}
      (App (Val #(methods pqwire.RevokeAndAckTlvs.ty.PointerType go!"fromRecords" #m)) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut _root_.PqChain.Wire.RevokeAndAckTlvs.schema (RevokeQ m) rs enc err }} := by
  wp_start as ⟨⟨#Henv, %v0, Hm⟩, #Hrs, #Hrep⟩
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
    have hn : _root_.PqChain.Wire.RevokeAndAckTlvs.schema.ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.RevokeAndAckTlvs.schema]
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
      have hn : _root_.PqChain.Wire.RevokeAndAckTlvs.schema.ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.RevokeAndAckTlvs.schema]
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
      have hrf1 := wpRequiredFixed Errorf Sprintf rsl rds rs 44 32 (by norm_num)
      rw [show UInt64.toBitVec 44 = W64 44 from rfl, show ((32 : Nat) : Int) = 32 from rfl] at hrf1
      wp_apply hrf1 $$ [] as %s1 %e1 Hfx1
      · isplitr; iexact Henv
        isplitr; iexact Hrs; iexact Hrep
      cases hl1 : _root_.PqGoose.Wire.fixedLookup rs 44 32 with
      | none =>
        simp only [FixedOut, hl1]
        icases Hfx1 with %He1
        cases e1 with
        | nil => exact absurd rfl He1
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        have hn : _root_.PqChain.Wire.RevokeAndAckTlvs.schema.ofRecords rs = none := by
          simp only [_root_.PqChain.Wire.RevokeAndAckTlvs.schema]
          rw [hlk0, _root_.PqGoose.Wire.lookup_fixed_none 44 32 _root_.PqGoose.Wire.enc32 rs hl1]
          rfl
        simp only [ReadOut, hn]
        ipureintro; exact He1
      | some b1 =>
        simp only [FixedOut, hl1]
        icases Hfx1 with ⟨%He1, #Hv1⟩
        subst He1
        obtain ⟨hb1, hlk1⟩ :=
          _root_.PqGoose.Wire.lookup_fixed_some 44 32 _root_.PqGoose.Wire.enc32 rs b1 hl1
        try wp_auto
        icases (pqwire.RevokeAndAckTlvs.RevokeAndAckTlvs_access_store_PerCommitmentHash (GF := GF) m _
          (array.mk 32 (ofU8 b1))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
        icases array_len _ _ 32 v0.PerCommitmentHash'.arr $$ Hfld with %Hal1
        rw [slice_arrayIndexRef_zeroW]
        ihave Hsl := slice_array (GF := GF) _ 32 v0.PerCommitmentHash' (by omega) $$ Hfld
        wp_apply (wp_slice_copy (V := w8) _ _ s1 (ofU8 b1) DFrac.discard) $$ [Hsl] as %k1 ⟨-, Hsl, -⟩
        · isplitl [Hsl]; iexact Hsl; iexact Hv1
        have ec1 : (ofU8 b1).take v0.PerCommitmentHash'.arr.length ++
            v0.PerCommitmentHash'.arr.drop (ofU8 b1).length = ofU8 b1 := by
          have : (ofU8 b1).length = 32 := by simp [hb1]
          rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
        rw [ec1]
        ihave Hfld := array_of_slice_n (GF := GF) _ 32 (by norm_num) (by norm_num) _ $$ Hsl
        ihave Hm := Hclose $$ [Hfld]
        · rw [show ((32 : Nat) : Int) = 32 from rfl]; iexact Hfld
        try wp_auto
        have hrf2 := wpRequiredFixed Errorf Sprintf rsl rds rs 46 48 (by norm_num)
        rw [show UInt64.toBitVec 46 = W64 46 from rfl, show ((48 : Nat) : Int) = 48 from rfl] at hrf2
        wp_apply hrf2 $$ [] as %s2 %e2 Hfx2
        · isplitr; iexact Henv
          isplitr; iexact Hrs; iexact Hrep
        cases hl2 : _root_.PqGoose.Wire.fixedLookup rs 46 48 with
        | none =>
          simp only [FixedOut, hl2]
          icases Hfx2 with %He2
          cases e2 with
          | nil => exact absurd rfl He2
          | ok ie => ?_
          try wp_auto
          iapply HΦ
          have hn : _root_.PqChain.Wire.RevokeAndAckTlvs.schema.ofRecords rs = none := by
            simp only [_root_.PqChain.Wire.RevokeAndAckTlvs.schema]
            rw [hlk0, hlk1, _root_.PqGoose.Wire.lookup_fixed_none 46 48 _root_.PqGoose.Wire.enc48 rs hl2]
            rfl
          simp only [ReadOut, hn]
          ipureintro; exact He2
        | some b2 =>
          simp only [FixedOut, hl2]
          icases Hfx2 with ⟨%He2, #Hv2⟩
          subst He2
          obtain ⟨hb2, hlk2⟩ :=
            _root_.PqGoose.Wire.lookup_fixed_some 46 48 _root_.PqGoose.Wire.enc48 rs b2 hl2
          try wp_auto
          icases (pqwire.RevokeAndAckTlvs.RevokeAndAckTlvs_access_store_NextPqHtlcKey (GF := GF) m _
            (array.mk 48 (ofU8 b2))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
          icases array_len _ _ 48 v0.NextPqHtlcKey'.arr $$ Hfld with %Hal2
          rw [slice_arrayIndexRef_zeroW]
          ihave Hsl := slice_array (GF := GF) _ 48 v0.NextPqHtlcKey' (by omega) $$ Hfld
          wp_apply (wp_slice_copy (V := w8) _ _ s2 (ofU8 b2) DFrac.discard) $$ [Hsl] as %k2 ⟨-, Hsl, -⟩
          · isplitl [Hsl]; iexact Hsl; iexact Hv2
          have ec2 : (ofU8 b2).take v0.NextPqHtlcKey'.arr.length ++
              v0.NextPqHtlcKey'.arr.drop (ofU8 b2).length = ofU8 b2 := by
            have : (ofU8 b2).length = 48 := by simp [hb2]
            rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
          rw [ec2]
          ihave Hfld := array_of_slice_n (GF := GF) _ 48 (by norm_num) (by norm_num) _ $$ Hsl
          ihave Hm := Hclose $$ [Hfld]
          · rw [show ((48 : Nat) : Int) = 48 from rfl]; iexact Hfld
          try wp_auto
          have hrf3 := wpRequiredFixed Errorf Sprintf rsl rds rs 48 67 (by norm_num)
          rw [show UInt64.toBitVec 48 = W64 48 from rfl, show ((67 : Nat) : Int) = 67 from rfl] at hrf3
          wp_apply hrf3 $$ [] as %s3 %e3 Hfx3
          · isplitr; iexact Henv
            isplitr; iexact Hrs; iexact Hrep
          cases hl3 : _root_.PqGoose.Wire.fixedLookup rs 48 67 with
          | none =>
            simp only [FixedOut, hl3]
            icases Hfx3 with %He3
            cases e3 with
            | nil => exact absurd rfl He3
            | ok ie => ?_
            try wp_auto
            iapply HΦ
            have hn : _root_.PqChain.Wire.RevokeAndAckTlvs.schema.ofRecords rs = none := by
              simp only [_root_.PqChain.Wire.RevokeAndAckTlvs.schema]
              rw [hlk0, hlk1, hlk2, _root_.PqGoose.Wire.lookup_fixed_none 48 67 _root_.PqGoose.Wire.enc67 rs hl3]
              rfl
            simp only [ReadOut, hn]
            ipureintro; exact He3
          | some b3 =>
            simp only [FixedOut, hl3]
            icases Hfx3 with ⟨%He3, #Hv3⟩
            subst He3
            obtain ⟨hb3, hlk3⟩ :=
              _root_.PqGoose.Wire.lookup_fixed_some 48 67 _root_.PqGoose.Wire.enc67 rs b3 hl3
            try wp_auto
            icases (pqwire.RevokeAndAckTlvs.RevokeAndAckTlvs_access_store_NextPerCommitmentPoint (GF := GF) m _
              (array.mk 67 (ofU8 b3))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
            icases array_len _ _ 67 v0.NextPerCommitmentPoint'.arr $$ Hfld with %Hal3
            rw [slice_arrayIndexRef_zeroW]
            ihave Hsl := slice_array (GF := GF) _ 67 v0.NextPerCommitmentPoint' (by omega) $$ Hfld
            wp_apply (wp_slice_copy (V := w8) _ _ s3 (ofU8 b3) DFrac.discard) $$ [Hsl] as %k3 ⟨-, Hsl, -⟩
            · isplitl [Hsl]; iexact Hsl; iexact Hv3
            have ec3 : (ofU8 b3).take v0.NextPerCommitmentPoint'.arr.length ++
                v0.NextPerCommitmentPoint'.arr.drop (ofU8 b3).length = ofU8 b3 := by
              have : (ofU8 b3).length = 67 := by simp [hb3]
              rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
            rw [ec3]
            ihave Hfld := array_of_slice_n (GF := GF) _ 67 (by norm_num) (by norm_num) _ $$ Hsl
            ihave Hm := Hclose $$ [Hfld]
            · rw [show ((67 : Nat) : Int) = 67 from rfl]; iexact Hfld
            try wp_auto
            have hr4 := wpRequired Errorf rsl rds rs 62
            rw [show UInt64.toBitVec 62 = W64 62 from rfl] at hr4
            wp_apply hr4 $$ [] as %s4 %e4 Hr4
            · isplitr; iexact Henv
              isplitr; iexact Hrs; iexact Hrep
            cases hf4 : rs.find? (fun r => r.type == 62) with
            | none =>
              simp only [RequiredOut, hf4]
              icases Hr4 with %He4
              cases e4 with
              | nil => exact absurd rfl He4
              | ok ie => ?_
              try wp_auto
              iapply HΦ
              have hn : _root_.PqChain.Wire.RevokeAndAckTlvs.schema.ofRecords rs = none := by
                simp only [_root_.PqChain.Wire.RevokeAndAckTlvs.schema]
                rw [hlk0, hlk1, hlk2, hlk3, _root_.PqGoose.Wire.lookup_eq 62 _ rs, hf4]
                rfl
              simp only [ReadOut, hn]
              ipureintro; exact He4
            | some q4 =>
              simp only [RequiredOut, hf4]
              icases Hr4 with ⟨%He4, #Hv4⟩
              subst He4
              try wp_auto
              wp_apply (wpDecodeFundingNoncesU8 Errorf s4 q4.value.1) $$ [] as %n4 %f4 Hn4
              · isplitr; iexact Henv; iexact Hv4
              cases hd4 : _root_.PqChain.Wire.WholeCodec.decode
                  (α := _root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) q4.value.1 with
              | none =>
                simp only [FnsOut, hd4]
                icases Hn4 with %Hf4
                cases f4 with
                | nil => exact absurd rfl Hf4
                | ok ie => ?_
                try wp_auto
                iapply HΦ
                have hn : _root_.PqChain.Wire.RevokeAndAckTlvs.schema.ofRecords rs = none := by
                  simp only [_root_.PqChain.Wire.RevokeAndAckTlvs.schema]
                  rw [hlk0, hlk1, hlk2, hlk3, _root_.PqGoose.Wire.lookup_eq 62 _ rs, hf4]
                  simp only [hd4, Option.map_none]
                  try rfl
                simp only [ReadOut, hn]
                ipureintro; exact Hf4
              | some l4 =>
                simp only [FnsOut, hd4]
                icases Hn4 with ⟨%Hf4, %g4, #Hg4, %Hfa4⟩
                subst Hf4
                have hlk4 : _root_.PqChain.Wire.Field.lookup 62
                    (_root_.PqChain.Wire.BList _root_.PqChain.Wire.FundingNonce) rs = some ⟨l4⟩ := by
                  rw [_root_.PqGoose.Wire.lookup_eq 62 _ rs, hf4]
                  simp only [hd4, Option.map_some]
                try wp_auto
                imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
                try wp_auto
                let r : _root_.PqChain.Wire.RevokeAndAckTlvs := ⟨⟨l0⟩, ⟨⟨b1, hb1⟩⟩, ⟨⟨b2, hb2⟩⟩, ⟨⟨b3, hb3⟩⟩, ⟨l4⟩⟩
                have hs : _root_.PqChain.Wire.RevokeAndAckTlvs.schema.ofRecords rs = some r := by
                  simp only [_root_.PqChain.Wire.RevokeAndAckTlvs.schema]
                  rw [hlk0, hlk1, hlk2, hlk3, hlk4]
                  rfl
                wp_apply (wpRevokeRecords m _ r) $$ [] as %enc %ee ⟨%Hee, %eds, #Henc, #Herep⟩
                · isplitr; iexact Hm
                  iunfold RevokeRep
                  isplitr
                  · ipureintro; exact ⟨rfl, rfl, rfl⟩
                  isplitr
                  · iunfold FnsRep; iexists g0; isplitr; iexact Hg0; ipureintro; exact Hfa0
                  iunfold FnsRep; iexists g4; isplitr; iexact Hg4; ipureintro; exact Hfa4
                subst Hee
                try wp_auto
                iapply HΦ
                simp only [ReadOut, hs]
                isplitr
                · ipureintro; trivial
                isplitr
                · iexists eds
                  isplitr; iexact Henc
                  rw [show _root_.PqChain.Wire.RevokeAndAckTlvs.records r =
                    (_root_.PqChain.Wire.RevokeAndAckTlvs.schema.toStream r).1 from rfl]
                  iexact Herep
                iunfold RevokeQ
                iexists _
                isplitr
                · iexact Hm
                iunfold RevokeRep
                isplitr
                · ipureintro; exact ⟨rfl, rfl, rfl⟩
                isplitr
                · iunfold FnsRep; iexists g0; isplitr; iexact Hg0; ipureintro; exact Hfa0
                iunfold FnsRep; iexists g4; isplitr; iexact Hg4; ipureintro; exact Hfa4

/-- The package variable `revokeAndAckKnown` holds the schema's known types. -/
noncomputable def RevokeKnownVar : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.revokeAndAckKnown ↦□ ksl ∗
    ksl ↦*□ _root_.PqChain.Wire.RevokeAndAckTlvs.schema.known.map UInt64.toBitVec)

instance RevokeKnownVar_persistent : Persistent (RevokeKnownVar (GF := GF)) := by
  unfold RevokeKnownVar; infer_instance

/-- `decodeRevokeAndAckTlvs(b, lenient)` is `PqChain.Wire`'s strict or lenient decoder of the
set, as `lenient` says. -/
theorem wpRevokeDecodeBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ RevokeKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeRevokeAndAckTlvs [])) (Val #b)) (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeOut _root_.PqChain.Wire.RevokeAndAckTlvs.schema lenient (RevokeQ mp) bs err }} := by
  wp_start as ⟨#Henv, Hknown, #Hb⟩
  iunfold RevokeKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  wp_auto
  wp_apply (wpDecodeWith Errorf _root_.PqChain.Wire.RevokeAndAckTlvs.schema
    iprop(WireEnv ∗ ∃ v0 : pqwire.RevokeAndAckTlvs, «$r0_ptr» ↦ v0) (RevokeQ «$r0_ptr»)
    b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      iapply (wpRevokeFromRecords Errorf Sprintf «$r0_ptr» rsl rds rs)
    isplitr; iexact Henv
    iexists _; iexact «$r0»
  unfold DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy _root_.PqChain.Wire.RevokeAndAckTlvs.schema lenient (toU8 bs) with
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

/-- `DecodeRevokeAndAckTlvs(b)` is `PqChain.Wire`'s strict decoder of the set: it returns the
nil error and a struct holding the decoded set when `RevokeAndAckTlvs.schema.decode`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeRevokeAndAckTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ RevokeKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeRevokeAndAckTlvs [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (RevokeQ mp) (_root_.PqChain.Wire.RevokeAndAckTlvs.schema.decode (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpRevokeDecodeBy Errorf Sprintf b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeRevokeAndAckTlvsLenient(b)` is `PqChain.Wire`'s lenient decoder of the set: it returns the
nil error and a struct holding the decoded set when `RevokeAndAckTlvs.schema.decodeLenient`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeRevokeAndAckTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ RevokeKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeRevokeAndAckTlvsLenient [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (RevokeQ mp) (_root_.PqChain.Wire.RevokeAndAckTlvs.schema.decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpRevokeDecodeBy Errorf Sprintf b bs true) $$ [] as %mp %err Hout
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
