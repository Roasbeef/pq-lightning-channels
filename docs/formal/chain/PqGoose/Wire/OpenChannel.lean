import PqGoose.Wire.Values
/-!
  # The `open_channel` TLV set

  `pqwire.OpenChannelTlvs` against `PqChain.Wire.OpenChannelTlvs`, the set
  of `open_channel` and `accept_channel`: its encoder returns the bytes of
  the Lean schema's encoding, and its strict and lenient decoders return
  what the Lean schema's decoders return.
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

/-- A Go `OpenChannelTlvs` holds a Lean one: each array holds the bytes of
the Lean field, and each key struct holds the Lean keys. -/
def OpenRep (v : pqwire.OpenChannelTlvs) (r : _root_.PqChain.Wire.OpenChannelTlvs) : Prop :=
  v.NextLocalNonce'.arr = ofU8 r.nextLocalNonce.val.1 ∧
    P521KeysRep v.P521ChannelKeys' r.p521ChannelKeys.val ∧
    PqKeysRep v.PqChannelKeys' r.pqChannelKeys.val ∧
    v.PerCommitmentHash'.arr = ofU8 r.perCommitmentHash.val.1 ∧
    v.NextHybridNonce'.arr = ofU8 r.nextHybridNonce.val.1

/-- `(*OpenChannelTlvs).records` returns Go records holding the Lean
schema's records of the set the struct holds. -/
theorem wpOpenRecords (m : Loc) (v : pqwire.OpenChannelTlvs)
    (r : _root_.PqChain.Wire.OpenChannelTlvs) (h : OpenRep v r) :
    {{ (m ↦□ v : IProp GF) }}
      (App (Val #(methods pqwire.OpenChannelTlvs.ty.PointerType go!"records" #m)) (Val #()))
    {{ (rsl : GoSlice), RET #rsl;
        ∃ rds, rsl ↦*□ rds ∗ RecsRep rds (_root_.PqChain.Wire.OpenChannelTlvs.schema.toStream r).1 }} := by
  wp_start as #Hm
  try wp_auto
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  icases (pqwire.OpenChannelTlvs.OpenChannelTlvs_access_load_NextLocalNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf0, -⟩
  ihave #Hs0 := slice_array_dq (GF := GF) _ 134 v.NextLocalNonce' DFrac.discard
    (by rw [h0]; simp [r.nextLocalNonce.val.2]) $$ Hf0
  icases (pqwire.OpenChannelTlvs.OpenChannelTlvs_access_load_P521ChannelKeys (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf1, -⟩
  icases (pqwire.OpenChannelTlvs.OpenChannelTlvs_access_load_PqChannelKeys (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf2, -⟩
  icases (pqwire.OpenChannelTlvs.OpenChannelTlvs_access_load_PerCommitmentHash (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf3, -⟩
  ihave #Hs3 := slice_array_dq (GF := GF) _ 32 v.PerCommitmentHash' DFrac.discard
    (by rw [h3]; simp [r.perCommitmentHash.val.2]) $$ Hf3
  icases (pqwire.OpenChannelTlvs.OpenChannelTlvs_access_load_NextHybridNonce (GF := GF) m v
    DFrac.discard).access_strict $$ Hm with ⟨#Hf4, -⟩
  ihave #Hs4 := slice_array_dq (GF := GF) _ 134 v.NextHybridNonce' DFrac.discard
    (by rw [h4]; simp [r.nextHybridNonce.val.2]) $$ Hf4
  try wp_auto
  rw [slice_arrayIndexRef_zeroW]
  wp_apply wpRec
  try wp_auto
  wp_apply (wpP521KeysEncodePtr _ v.P521ChannelKeys' r.p521ChannelKeys.val h1) $$ []
    as %o1 ⟨Ho1, -⟩
  · iexact Hf1
  imod ownSlice_persist $$ Ho1 with #Ho1
  try wp_auto
  wp_apply wpRec
  try wp_auto
  wp_apply (wpPqKeysEncodePtr _ v.PqChannelKeys' r.pqChannelKeys.val h2) $$ []
    as %o2 ⟨Ho2, -⟩
  · iexact Hf2
  imod ownSlice_persist $$ Ho2 with #Ho2
  try wp_auto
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
  rw [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
    show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl,
    show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl]
  simp only [List.set_cons_succ, List.set_cons_zero]
  simp only [RecsRep, _root_.PqChain.Wire.OpenChannelTlvs.schema,
    _root_.PqChain.Wire.OpenChannelTlvs.records, _root_.PqChain.Wire.Field.toRecord]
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
  · iexact Ho1
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · iexact Ho2
  iapply BigSepL.bigSepL_cons.2
  isplitr
  · simp only [_root_.PqChain.Wire.WholeCodec.encode]
    rw [show ofU8 (BtcLean.Serialize.Codec.encode r.perCommitmentHash.val) = v.PerCommitmentHash'.arr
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

/-- `(*OpenChannelTlvs).Encode` returns the bytes of `PqChain.Wire`'s
encoding of the set the struct holds. -/
theorem wpOpenEncode (m : Loc) (v : pqwire.OpenChannelTlvs)
    (r : _root_.PqChain.Wire.OpenChannelTlvs) (h : OpenRep v r) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ m ↦□ v : IProp GF) }}
      (App (Val (m @!! pqwire.OpenChannelTlvs.ty.PointerType @!! go!"Encode")) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (_root_.PqChain.Wire.OpenChannelTlvs.schema.encode r) ∗
          ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as H
  icases H with ⟨#Hm⟩
  wp_auto
  wp_apply (wpOpenRecords m v r h) $$ Hm as %rsl ⟨%rds, #Hrs, #Hrep⟩
  try wp_auto
  wp_apply (wpEncodeStream rsl DFrac.discard rds _) $$ [] as %out ⟨Hout, Hcap, -⟩
  · isplitr; iexact Hrs; iexact Hrep
  try wp_auto
  iapply HΦ
  iframe

/-- What a decoded `OpenChannelTlvs` gives back: read access to a struct
that holds the Lean set. -/
noncomputable def OpenQ (m : Loc) (r : _root_.PqChain.Wire.OpenChannelTlvs) : IProp GF :=
  iprop(∃ v, m ↦□ v ∗ ⌜OpenRep v r⌝)

/-- `(*OpenChannelTlvs).fromRecords` reads the set as `PqChain.Wire`'s schema reads it
from the same records, and returns the records of what it read. -/
theorem wpOpenFromRecords (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (m : Loc) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) :
    {{ ((WireEnv ∗ ∃ v0 : pqwire.OpenChannelTlvs, m ↦ v0) ∗ rsl ↦*□ rds ∗ RecsRep rds rs :
        IProp GF) }}
      (App (Val #(methods pqwire.OpenChannelTlvs.ty.PointerType go!"fromRecords" #m)) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err);
        ReadOut _root_.PqChain.Wire.OpenChannelTlvs.schema (OpenQ m) rs enc err }} := by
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
    have hn : _root_.PqChain.Wire.OpenChannelTlvs.schema.ofRecords rs = none := by
      simp only [_root_.PqChain.Wire.OpenChannelTlvs.schema]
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
    icases (pqwire.OpenChannelTlvs.OpenChannelTlvs_access_store_NextLocalNonce (GF := GF) m _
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
    have hr1 := wpRequired Errorf rsl rds rs 40
    rw [show UInt64.toBitVec 40 = W64 40 from rfl] at hr1
    wp_apply hr1 $$ [] as %s1 %e1 Hr1
    · isplitr; iexact Henv
      isplitr; iexact Hrs; iexact Hrep
    cases hf1 : rs.find? (fun r => r.type == 40) with
    | none =>
      simp only [RequiredOut, hf1]
      icases Hr1 with %He1
      cases e1 with
      | nil => exact absurd rfl He1
      | ok ie => ?_
      try wp_auto
      iapply HΦ
      have hn : _root_.PqChain.Wire.OpenChannelTlvs.schema.ofRecords rs = none := by
        simp only [_root_.PqChain.Wire.OpenChannelTlvs.schema]
        rw [hlk0, _root_.PqGoose.Wire.lookup_eq 40 _ rs, hf1]
        rfl
      simp only [ReadOut, hn]
      ipureintro; exact He1
    | some q1 =>
      simp only [RequiredOut, hf1]
      icases Hr1 with ⟨%He1, #Hv1⟩
      subst He1
      try wp_auto
      wp_apply (wpP521KeysDecodeU8 Errorf s1 q1.value.1) $$ [] as %x1 %f1 %Hx1
      · isplitr; iexact Henv; iexact Hv1
      cases hd1 : _root_.PqChain.Wire.WholeCodec.decode
          (α := _root_.PqChain.Wire.P521ChannelKeys) q1.value.1 with
      | none =>
        simp only [ValOut, hd1] at Hx1
        cases f1 with
        | nil => exact absurd rfl Hx1
        | ok ie => ?_
        try wp_auto
        iapply HΦ
        have hn : _root_.PqChain.Wire.OpenChannelTlvs.schema.ofRecords rs = none := by
          simp only [_root_.PqChain.Wire.OpenChannelTlvs.schema]
          rw [hlk0, _root_.PqGoose.Wire.lookup_eq 40 _ rs, hf1]
          simp only [hd1, Option.map_none]
          try rfl
        simp only [ReadOut, hn]
        ipureintro; exact Hx1
      | some a1 =>
        simp only [ValOut, hd1] at Hx1
        obtain ⟨Hf1, Hrep1⟩ := Hx1
        subst Hf1
        have hlk1 : _root_.PqChain.Wire.Field.lookup 40 (_root_.PqChain.Wire.P521ChannelKeys) rs = some ⟨a1⟩ := by
          rw [_root_.PqGoose.Wire.lookup_eq 40 _ rs, hf1]
          simp only [hd1, Option.map_some]
        try wp_auto
        have hr2 := wpRequired Errorf rsl rds rs 42
        rw [show UInt64.toBitVec 42 = W64 42 from rfl] at hr2
        wp_apply hr2 $$ [] as %s2 %e2 Hr2
        · isplitr; iexact Henv
          isplitr; iexact Hrs; iexact Hrep
        cases hf2 : rs.find? (fun r => r.type == 42) with
        | none =>
          simp only [RequiredOut, hf2]
          icases Hr2 with %He2
          cases e2 with
          | nil => exact absurd rfl He2
          | ok ie => ?_
          try wp_auto
          iapply HΦ
          have hn : _root_.PqChain.Wire.OpenChannelTlvs.schema.ofRecords rs = none := by
            simp only [_root_.PqChain.Wire.OpenChannelTlvs.schema]
            rw [hlk0, hlk1, _root_.PqGoose.Wire.lookup_eq 42 _ rs, hf2]
            rfl
          simp only [ReadOut, hn]
          ipureintro; exact He2
        | some q2 =>
          simp only [RequiredOut, hf2]
          icases Hr2 with ⟨%He2, #Hv2⟩
          subst He2
          try wp_auto
          wp_apply (wpPqKeysDecodeU8 Errorf s2 q2.value.1) $$ [] as %x2 %f2 %Hx2
          · isplitr; iexact Henv; iexact Hv2
          cases hd2 : _root_.PqChain.Wire.WholeCodec.decode
              (α := _root_.PqChain.Wire.PqChannelKeys) q2.value.1 with
          | none =>
            simp only [ValOut, hd2] at Hx2
            cases f2 with
            | nil => exact absurd rfl Hx2
            | ok ie => ?_
            try wp_auto
            iapply HΦ
            have hn : _root_.PqChain.Wire.OpenChannelTlvs.schema.ofRecords rs = none := by
              simp only [_root_.PqChain.Wire.OpenChannelTlvs.schema]
              rw [hlk0, hlk1, _root_.PqGoose.Wire.lookup_eq 42 _ rs, hf2]
              simp only [hd2, Option.map_none]
              try rfl
            simp only [ReadOut, hn]
            ipureintro; exact Hx2
          | some a2 =>
            simp only [ValOut, hd2] at Hx2
            obtain ⟨Hf2, Hrep2⟩ := Hx2
            subst Hf2
            have hlk2 : _root_.PqChain.Wire.Field.lookup 42 (_root_.PqChain.Wire.PqChannelKeys) rs = some ⟨a2⟩ := by
              rw [_root_.PqGoose.Wire.lookup_eq 42 _ rs, hf2]
              simp only [hd2, Option.map_some]
            try wp_auto
            have hrf3 := wpRequiredFixed Errorf Sprintf rsl rds rs 44 32 (by norm_num)
            rw [show UInt64.toBitVec 44 = W64 44 from rfl, show ((32 : Nat) : Int) = 32 from rfl] at hrf3
            wp_apply hrf3 $$ [] as %s3 %e3 Hfx3
            · isplitr; iexact Henv
              isplitr; iexact Hrs; iexact Hrep
            cases hl3 : _root_.PqGoose.Wire.fixedLookup rs 44 32 with
            | none =>
              simp only [FixedOut, hl3]
              icases Hfx3 with %He3
              cases e3 with
              | nil => exact absurd rfl He3
              | ok ie => ?_
              try wp_auto
              iapply HΦ
              have hn : _root_.PqChain.Wire.OpenChannelTlvs.schema.ofRecords rs = none := by
                simp only [_root_.PqChain.Wire.OpenChannelTlvs.schema]
                rw [hlk0, hlk1, hlk2, _root_.PqGoose.Wire.lookup_fixed_none 44 32 _root_.PqGoose.Wire.enc32 rs hl3]
                rfl
              simp only [ReadOut, hn]
              ipureintro; exact He3
            | some b3 =>
              simp only [FixedOut, hl3]
              icases Hfx3 with ⟨%He3, #Hv3⟩
              subst He3
              obtain ⟨hb3, hlk3⟩ :=
                _root_.PqGoose.Wire.lookup_fixed_some 44 32 _root_.PqGoose.Wire.enc32 rs b3 hl3
              try wp_auto
              icases (pqwire.OpenChannelTlvs.OpenChannelTlvs_access_store_PerCommitmentHash (GF := GF) m _
                (array.mk 32 (ofU8 b3))).access_strict $$ Hm with ⟨Hfld, Hclose⟩
              icases array_len _ _ 32 v0.PerCommitmentHash'.arr $$ Hfld with %Hal3
              rw [slice_arrayIndexRef_zeroW]
              ihave Hsl := slice_array (GF := GF) _ 32 v0.PerCommitmentHash' (by omega) $$ Hfld
              wp_apply (wp_slice_copy (V := w8) _ _ s3 (ofU8 b3) DFrac.discard) $$ [Hsl] as %k3 ⟨-, Hsl, -⟩
              · isplitl [Hsl]; iexact Hsl; iexact Hv3
              have ec3 : (ofU8 b3).take v0.PerCommitmentHash'.arr.length ++
                  v0.PerCommitmentHash'.arr.drop (ofU8 b3).length = ofU8 b3 := by
                have : (ofU8 b3).length = 32 := by simp [hb3]
                rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
              rw [ec3]
              ihave Hfld := array_of_slice_n (GF := GF) _ 32 (by norm_num) (by norm_num) _ $$ Hsl
              ihave Hm := Hclose $$ [Hfld]
              · rw [show ((32 : Nat) : Int) = 32 from rfl]; iexact Hfld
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
                have hn : _root_.PqChain.Wire.OpenChannelTlvs.schema.ofRecords rs = none := by
                  simp only [_root_.PqChain.Wire.OpenChannelTlvs.schema]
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
                icases (pqwire.OpenChannelTlvs.OpenChannelTlvs_access_store_NextHybridNonce (GF := GF) m _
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
                let r : _root_.PqChain.Wire.OpenChannelTlvs := ⟨⟨⟨b0, hb0⟩⟩, ⟨a1⟩, ⟨a2⟩, ⟨⟨b3, hb3⟩⟩, ⟨⟨b4, hb4⟩⟩⟩
                have hs : _root_.PqChain.Wire.OpenChannelTlvs.schema.ofRecords rs = some r := by
                  simp only [_root_.PqChain.Wire.OpenChannelTlvs.schema]
                  rw [hlk0, hlk1, hlk2, hlk3, hlk4]
                  rfl
                wp_apply (wpOpenRecords m _ r ⟨rfl, Hrep1, Hrep2, rfl, rfl⟩) $$ Hm as %enc ⟨%eds, #Henc, #Herep⟩
                try wp_auto
                iapply HΦ
                simp only [ReadOut, hs]
                isplitr
                · ipureintro; trivial
                isplitr
                · iexists eds
                  isplitr; iexact Henc
                  rw [show _root_.PqChain.Wire.OpenChannelTlvs.records r =
                    (_root_.PqChain.Wire.OpenChannelTlvs.schema.toStream r).1 from rfl]
                  iexact Herep
                iunfold OpenQ
                iexists _
                isplitr
                · iexact Hm
                ipureintro; exact ⟨rfl, Hrep1, Hrep2, rfl, rfl⟩

/-- The package variable `openChannelKnown` holds the schema's known types. -/
noncomputable def OpenKnownVar : IProp GF :=
  iprop(∃ ksl, globalAddr pqwire.openChannelKnown ↦□ ksl ∗
    ksl ↦*□ _root_.PqChain.Wire.OpenChannelTlvs.schema.known.map UInt64.toBitVec)

instance OpenKnownVar_persistent : Persistent (OpenKnownVar (GF := GF)) := by
  unfold OpenKnownVar; infer_instance

/-- `decodeOpenChannelTlvs(b, lenient)` is `PqChain.Wire`'s strict or lenient decoder of the
set, as `lenient` says. -/
theorem wpOpenDecodeBy [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) (lenient : Bool) :
    {{ (WireEnv ∗ OpenKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (App (Val #(functions pqwire.decodeOpenChannelTlvs [])) (Val #b)) (Val #lenient))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeOut _root_.PqChain.Wire.OpenChannelTlvs.schema lenient (OpenQ mp) bs err }} := by
  wp_start as ⟨#Henv, Hknown, #Hb⟩
  iunfold OpenKnownVar at Hknown
  icases Hknown with ⟨%ksl, #Hkv, #Hks⟩
  wp_auto
  wp_apply (wpDecodeWith Errorf _root_.PqChain.Wire.OpenChannelTlvs.schema
    iprop(WireEnv ∗ ∃ v0 : pqwire.OpenChannelTlvs, «$r0_ptr» ↦ v0) (OpenQ «$r0_ptr»)
    b bs ksl lenient _) $$ [«$r0»] as %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb
    isplitr; iexact Hks
    isplitr
    · iunfold ReadSpec
      iintro %rsl %rds %rs
      iapply (wpOpenFromRecords Errorf Sprintf «$r0_ptr» rsl rds rs)
    isplitr; iexact Henv
    iexists _; iexact «$r0»
  unfold DecodeOut
  cases hd : _root_.PqGoose.Wire.decodeBy _root_.PqChain.Wire.OpenChannelTlvs.schema lenient (toU8 bs) with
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

/-- `DecodeOpenChannelTlvs(b)` is `PqChain.Wire`'s strict decoder of the set: it returns the
nil error and a struct holding the decoded set when `OpenChannelTlvs.schema.decode`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeOpenChannelTlvs [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ OpenKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeOpenChannelTlvs [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (OpenQ mp) (_root_.PqChain.Wire.OpenChannelTlvs.schema.decode (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpOpenDecodeBy Errorf Sprintf b bs false) $$ [] as %mp %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hknown; iexact Hb
  try wp_auto
  iapply HΦ
  simp only [DecodeOut, _root_.PqGoose.Wire.decodeBy, Bool.false_eq_true,
    ↓reduceIte] at *
  unfold DecodeResult
  iexact Hout

/-- `DecodeOpenChannelTlvsLenient(b)` is `PqChain.Wire`'s lenient decoder of the set: it returns the
nil error and a struct holding the decoded set when `OpenChannelTlvs.schema.decodeLenient`
returns it, and a non-nil error when that returns `none`. -/
theorem wpDecodeOpenChannelTlvsLenient [bytes.Assumptions] (Errorf : ErrorfContract GF)
    (Sprintf : SprintfContract (GF := GF)) (b : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ OpenKnownVar ∗ b ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.DecodeOpenChannelTlvsLenient [])) (Val #b))
    {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err);
        DecodeResult (OpenQ mp) (_root_.PqChain.Wire.OpenChannelTlvs.schema.decodeLenient (toU8 bs)) err }} := by
  wp_start as ⟨#Henv, #Hknown, #Hb⟩
  wp_auto
  wp_apply (wpOpenDecodeBy Errorf Sprintf b bs true) $$ [] as %mp %err Hout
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
