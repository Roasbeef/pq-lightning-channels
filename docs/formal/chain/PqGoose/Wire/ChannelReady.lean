import PqGoose.Wire.Set
import PqChain.Wire.Messages
/-!
  # The `channel_ready` TLV set

  `pqwire.ChannelReadyTlvs` against `PqChain.Wire.ChannelReadyTlvs`: its
  encoder returns the bytes of the Lean schema's encoding, and its strict and
  lenient decoders return what the Lean schema's decoders return.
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

/-- A Go `ChannelReadyTlvs` holds a Lean one: each array holds the bytes of the Lean
field. -/
def ChannelReadyRep (v : pqwire.ChannelReadyTlvs) (r : _root_.PqChain.Wire.ChannelReadyTlvs) : Prop :=
  v.NextLocalNonce'.arr = ofU8 r.nextLocalNonce.val.1 ∧
    v.PerCommitmentHash'.arr = ofU8 r.perCommitmentHash.val.1 ∧
    v.NextPqHtlcKey'.arr = ofU8 r.nextPqHtlcKey.val.1 ∧
    v.NextPerCommitmentPoint'.arr = ofU8 r.nextPerCommitmentPoint.val.1 ∧
    v.NextHybridNonce'.arr = ofU8 r.nextHybridNonce.val.1

/-- `(*ChannelReadyTlvs).records` returns Go records holding the Lean schema's records
of the set the struct holds. -/
theorem wpChannelReadyRecords (m : Loc) (v : pqwire.ChannelReadyTlvs) (r : _root_.PqChain.Wire.ChannelReadyTlvs) (h : ChannelReadyRep v r) :
    {{ (m ↦□ v : IProp GF) }}
      (App (Val #(methods pqwire.ChannelReadyTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice), RET #rsl;
        ∃ rds, rsl ↦*□ rds ∗ RecsRep rds (_root_.PqChain.Wire.ChannelReadyTlvs.schema.toStream r).1 }} := by
  wp_start as #Hm
  try wp_auto
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_NextLocalNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf0, -⟩
  ihave #Hs0 := slice_array_dq (GF := GF) _ 134 v.NextLocalNonce' DFrac.discard
    (by rw [h0]; simp [r.nextLocalNonce.val.2]) $$ Hf0
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_PerCommitmentHash (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  ihave #Hs1 := slice_array_dq (GF := GF) _ 32 v.PerCommitmentHash' DFrac.discard
    (by rw [h1]; simp [r.perCommitmentHash.val.2]) $$ Hf1
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_NextPqHtlcKey (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  ihave #Hs2 := slice_array_dq (GF := GF) _ 48 v.NextPqHtlcKey' DFrac.discard
    (by rw [h2]; simp [r.nextPqHtlcKey.val.2]) $$ Hf2
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_NextPerCommitmentPoint (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf3, -⟩
  ihave #Hs3 := slice_array_dq (GF := GF) _ 67 v.NextPerCommitmentPoint' DFrac.discard
    (by rw [h3]; simp [r.nextPerCommitmentPoint.val.2]) $$ Hf3
  icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_load_NextHybridNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf4, -⟩
  ihave #Hs4 := slice_array_dq (GF := GF) _ 134 v.NextHybridNonce' DFrac.discard
    (by rw [h4]; simp [r.nextHybridNonce.val.2]) $$ Hf4
  rw [slice_arrayIndexRef_zeroW]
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
  rw [slice_arrayIndexRef_zeroW]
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
  rw [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl, show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl]
  simp only [List.set_cons_succ, List.set_cons_zero]
  simp only [RecsRep, _root_.PqChain.Wire.ChannelReadyTlvs.schema,
    _root_.PqChain.Wire.ChannelReadyTlvs.records, _root_.PqChain.Wire.Field.toRecord]
  isplitr
  · ipureintro; rfl
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextLocalNonce.val) = v.NextLocalNonce'.arr
      from by rw [h0]; rfl]
    iexact Hs0
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.perCommitmentHash.val) = v.PerCommitmentHash'.arr
      from by rw [h1]; rfl]
    iexact Hs1
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextPqHtlcKey.val) = v.NextPqHtlcKey'.arr
      from by rw [h2]; rfl]
    iexact Hs2
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextPerCommitmentPoint.val) = v.NextPerCommitmentPoint'.arr
      from by rw [h3]; rfl]
    iexact Hs3
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.nextHybridNonce.val) = v.NextHybridNonce'.arr
      from by rw [h4]; rfl]
    iexact Hs4
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- `(*ChannelReadyTlvs).Encode` returns the bytes of `PqChain.Wire`'s encoding of the
set the struct holds. -/
theorem wpChannelReadyEncode (m : Loc) (v : pqwire.ChannelReadyTlvs) (r : _root_.PqChain.Wire.ChannelReadyTlvs) (h : ChannelReadyRep v r) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v : IProp GF) }}
      (App (Val (m @!! pqwire.ChannelReadyTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.ChannelReadyTlvs.schema.encode r) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm⟩
  try wp_auto
  wp_apply (wpChannelReadyRecords m v r h) $$ Hm as %rsl ⟨%rds, #Hrs, #Hrep⟩
  try wp_auto
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hrep
  try wp_auto
  iapply HΦ
  iframe

/-- What a decoded `ChannelReadyTlvs` gives back: read access to a struct that holds
the Lean set. -/
noncomputable def ChannelReadyQ (m : Loc) (r : _root_.PqChain.Wire.ChannelReadyTlvs) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ ⌜ChannelReadyRep v r⌝)

/-- `(*ChannelReadyTlvs).fromRecords` reads the set as `PqChain.Wire`'s schema reads it
from the same records, and returns the records of what it read. -/
theorem wpChannelReadyFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (m : Loc) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ ∃ v0 : pqwire.ChannelReadyTlvs, m ↦ v0) ∗ rsl ↦*□ rds ∗ RecsRep rds rs :
        IProp GF) }}
      (App (Val #(methods pqwire.ChannelReadyTlvs.ty.PointerType go!"fromRecords" #m)) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut _root_.PqChain.Wire.ChannelReadyTlvs.schema (ChannelReadyQ m) rs enc err }} := by
  wp_start as ⟨⟨#Henv, %v0, Hm⟩, #Hrs, #Hrep⟩
  try wp_auto
  have hrf0 := wpRequiredFixed Errorf Sprintf rsl rds rs 4 134 (by norm_num)
  rw [show UInt64.toBitVec 4 = W64 4 from rfl, show ((134 : Nat) : Int) = 134 from rfl] at hrf0
  wp_apply hrf0 $$ [] as %s0 %e0 Hfx0
  · isplitr; iexact Henv
    isplitr; iexact Hrs; iexact Hrep
  cases hl0 : _root_.PqGoose.Wire.fixedLookup rs 4 134 with
  | none =>
    simp only [FixedOut, hl0]
    icases Hfx0 with %He0
    cases e0 with
    | nil => exact absurd rfl He0
    | ok ie => ?_
    try wp_auto
    iapply HΦ
    have hn : _root_.PqChain.Wire.ChannelReadyTlvs.schema.ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.ChannelReadyTlvs.schema]
      rw [_root_.PqGoose.Wire.lookup_fixed_none 4 134 _root_.PqGoose.Wire.enc134 rs hl0]
      rfl
    simp only [ReadOut, hn]
    ipureintro; exact He0
  | some b0 =>
    simp only [FixedOut, hl0]
    icases Hfx0 with ⟨%He0, #Hv0⟩
    subst He0
    obtain ⟨hb0, hlk0⟩ :=
      _root_.PqGoose.Wire.lookup_fixed_some 4 134 _root_.PqGoose.Wire.enc134 rs b0 hl0
    try wp_auto
    icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_store_NextLocalNonce (GF := GF) m _
      (array.mk 134 (ofU8 b0))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
    icases array_len _ _ 134 v0.NextLocalNonce'.arr $$ Hfld with %Hal0
    rw [slice_arrayIndexRef_zeroW]
    ihave Hsl := slice_array (GF := GF) _ 134 v0.NextLocalNonce' (by omega) $$ Hfld
    wp_apply (wp_slice_copy (V := w8) _ _ s0 (ofU8 b0) DFrac.discard) $$ [Hsl] as %k0 ⟨-, Hsl, -⟩
    · isplitl [Hsl]; iexact Hsl; iexact Hv0
    have ec0 : (ofU8 b0).take v0.NextLocalNonce'.arr.length ++
        v0.NextLocalNonce'.arr.drop (ofU8 b0).length = ofU8 b0 := by
      have : (ofU8 b0).length = 134 := by simp [hb0]
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
    rw [ec0]
    ihave Hfld := array_of_slice_n (GF := GF) _ 134 (by norm_num) (by norm_num) _ $$ Hsl
    ihave Hm := Hclose $$ [Hfld]
    · rw [show ((134 : Nat) : Int) = 134 from rfl]; iexact Hfld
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
      have hn : _root_.PqChain.Wire.ChannelReadyTlvs.schema.ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.ChannelReadyTlvs.schema]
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
      icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_store_PerCommitmentHash (GF := GF) m _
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
        have hn : _root_.PqChain.Wire.ChannelReadyTlvs.schema.ofRecords rs = none := by
          simp only [_root_.PqChain.Wire.ChannelReadyTlvs.schema]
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
        icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_store_NextPqHtlcKey (GF := GF) m _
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
          have hn : _root_.PqChain.Wire.ChannelReadyTlvs.schema.ofRecords rs = none := by
            simp only [_root_.PqChain.Wire.ChannelReadyTlvs.schema]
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
          icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_store_NextPerCommitmentPoint (GF := GF) m _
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
          have hrf4 := wpRequiredFixed Errorf Sprintf rsl rds rs 60 134 (by norm_num)
          rw [show UInt64.toBitVec 60 = W64 60 from rfl, show ((134 : Nat) : Int) = 134 from rfl] at hrf4
          wp_apply hrf4 $$ [] as %s4 %e4 Hfx4
          · isplitr; iexact Henv
            isplitr; iexact Hrs; iexact Hrep
          cases hl4 : _root_.PqGoose.Wire.fixedLookup rs 60 134 with
          | none =>
            simp only [FixedOut, hl4]
            icases Hfx4 with %He4
            cases e4 with
            | nil => exact absurd rfl He4
            | ok ie => ?_
            try wp_auto
            iapply HΦ
            have hn : _root_.PqChain.Wire.ChannelReadyTlvs.schema.ofRecords rs = none := by
              simp only [_root_.PqChain.Wire.ChannelReadyTlvs.schema]
              rw [hlk0, hlk1, hlk2, hlk3, _root_.PqGoose.Wire.lookup_fixed_none 60 134 _root_.PqGoose.Wire.enc134 rs hl4]
              rfl
            simp only [ReadOut, hn]
            ipureintro; exact He4
          | some b4 =>
            simp only [FixedOut, hl4]
            icases Hfx4 with ⟨%He4, #Hv4⟩
            subst He4
            obtain ⟨hb4, hlk4⟩ :=
              _root_.PqGoose.Wire.lookup_fixed_some 60 134 _root_.PqGoose.Wire.enc134 rs b4 hl4
            try wp_auto
            icases (pqwire.ChannelReadyTlvs.ChannelReadyTlvs_access_store_NextHybridNonce (GF := GF) m _
              (array.mk 134 (ofU8 b4))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
            icases array_len _ _ 134 v0.NextHybridNonce'.arr $$ Hfld with %Hal4
            rw [slice_arrayIndexRef_zeroW]
            ihave Hsl := slice_array (GF := GF) _ 134 v0.NextHybridNonce' (by omega) $$ Hfld
            wp_apply (wp_slice_copy (V := w8) _ _ s4 (ofU8 b4) DFrac.discard) $$ [Hsl] as %k4 ⟨-, Hsl, -⟩
            · isplitl [Hsl]; iexact Hsl; iexact Hv4
            have ec4 : (ofU8 b4).take v0.NextHybridNonce'.arr.length ++
                v0.NextHybridNonce'.arr.drop (ofU8 b4).length = ofU8 b4 := by
              have : (ofU8 b4).length = 134 := by simp [hb4]
              rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
            rw [ec4]
            ihave Hfld := array_of_slice_n (GF := GF) _ 134 (by norm_num) (by norm_num) _ $$ Hsl
            ihave Hm := Hclose $$ [Hfld]
            · rw [show ((134 : Nat) : Int) = 134 from rfl]; iexact Hfld
            try wp_auto
            imod (typedPointsto_dfractional m _).dfractional_persist (DFrac.own 1) $$ Hm with #Hm
            try wp_auto
            let r : _root_.PqChain.Wire.ChannelReadyTlvs := ⟨⟨⟨b0, hb0⟩⟩, ⟨⟨b1, hb1⟩⟩, ⟨⟨b2, hb2⟩⟩, ⟨⟨b3, hb3⟩⟩, ⟨⟨b4, hb4⟩⟩⟩
            wp_apply (wpChannelReadyRecords m _ r ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hm as %enc ⟨%eds, #Henc, #Herep⟩
            try wp_auto
            iapply HΦ
            have hs : _root_.PqChain.Wire.ChannelReadyTlvs.schema.ofRecords rs = some r := by
              simp only [_root_.PqChain.Wire.ChannelReadyTlvs.schema]
              rw [hlk0, hlk1, hlk2, hlk3, hlk4]
              rfl
            simp only [ReadOut, hs]
            isplitr
            · ipureintro; trivial
            isplitr
            · iexists eds
              isplitr; iexact Henc
              first
                | iexact Herep
                | (rw [show _root_.PqChain.Wire.ChannelReadyTlvs.records r =
                      (_root_.PqChain.Wire.ChannelReadyTlvs.schema.toStream r).1 from rfl]
                   iexact Herep)
            iunfold ChannelReadyQ
            iexists _
            isplitr
            · iexact Hm
            ipureintro
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The package variable `channelReadyKnown` holds the schema's known types. -/
noncomputable def ChannelReadyKnownVar : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.channelReadyKnown ↦□ ksl ∗
    ksl ↦*□ _root_.PqChain.Wire.ChannelReadyTlvs.schema.known.map UInt64.toBitVec)

instance ChannelReadyKnownVar_persistent : Persistent (ChannelReadyKnownVar (GF := GF)) := by
  unfold ChannelReadyKnownVar; infer_instance

/-- `decodeChannelReadyTlvs(b, lenient)` is `PqChain.Wire`'s strict or lenient decoder of the
set, as `lenient` says. -/
theorem wpChannelReadyDecodeBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ ChannelReadyKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeChannelReadyTlvs [])) (Val #b)) (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeOut _root_.PqChain.Wire.ChannelReadyTlvs.schema lenient (ChannelReadyQ mp) bs err }} := by
  wp_start as ⟨#Henv, Hknown, #Hb⟩
  iunfold ChannelReadyKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  try wp_auto
  wp_apply (wpDecodeWith Errorf _root_.PqChain.Wire.ChannelReadyTlvs.schema
    iprop(WireEnv ∗ ∃ v0 : pqwire.ChannelReadyTlvs, «$r0_ptr» ↦ v0) (ChannelReadyQ «$r0_ptr»)
    b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      iapply (wpChannelReadyFromRecords Errorf Sprintf «$r0_ptr» rsl rds rs)
    isplitr; iexact Henv
    iexists _; iexact «$r0»
  unfold DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy _root_.PqChain.Wire.ChannelReadyTlvs.schema lenient (toU8 bs) with
  | none =>
    simp only [hd]
    icases Hout with %He
    cases err with
    | nil => exact absurd rfl He
    | ok ie => ?_
    try wp_auto
    iapply HΦ
    ipureintro; exact He
  | some r =>
    simp only [hd]
    icases Hout with ⟨%He, HQ⟩
    subst He
    try wp_auto
    iapply HΦ
    isplitr
    · ipureintro; trivial
    iexact HQ

/-- `DecodeChannelReadyTlvs(b)` is `PqChain.Wire`'s strict decoder of the set: it returns the
nil error and a struct holding the decoded set when `ChannelReadyTlvs.schema.decode`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeChannelReadyTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ ChannelReadyKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeChannelReadyTlvs [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (ChannelReadyQ mp) (_root_.PqChain.Wire.ChannelReadyTlvs.schema.decode (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  try wp_auto
  wp_apply (wpChannelReadyDecodeBy Errorf Sprintf b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeChannelReadyTlvsLenient(b)` is `PqChain.Wire`'s lenient decoder of the set: it returns the
nil error and a struct holding the decoded set when `ChannelReadyTlvs.schema.decodeLenient`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeChannelReadyTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ ChannelReadyKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeChannelReadyTlvsLenient [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (ChannelReadyQ mp) (_root_.PqChain.Wire.ChannelReadyTlvs.schema.decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  try wp_auto
  wp_apply (wpChannelReadyDecodeBy Errorf Sprintf b bs true) $$ [] as %mp %err Hout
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
