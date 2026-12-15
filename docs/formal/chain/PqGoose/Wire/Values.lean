import PqGoose.Wire.Set
import PqChain.Wire.Messages
/-!
  # The pqwire field codecs

  The value codecs of `pqwire/values.go` against `PqChain.Wire.Fields`: each
  encoder returns the bytes of the Lean codec's encoding, and each decoder
  returns what the Lean whole-value decoder returns.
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

/-- A Go `PartialSigWithNonce` holds a Lean one: each array holds the bytes of
the Lean part. -/
def PswnRep (v : pqwire.PartialSigWithNonce)
    (p : _root_.PqChain.Wire.PartialSigWithNonce) : Prop :=
  v.Sig'.arr = ofU8 p.sig.1 ∧ v.Nonce'.arr = ofU8 p.nonce.1

/-- `PartialSigWithNonce.encode` returns the 200 bytes of the Lean codec. -/
theorem wpPswnEncode (v : pqwire.PartialSigWithNonce)
    (p : _root_.PqChain.Wire.PartialSigWithNonce) (h : PswnRep v p) :
    {{ (True : IProp GF) }}
      (App (Val #(methods pqwire.PartialSigWithNonce.ty go!"encode" #v)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Serialize.Codec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start
  wp_auto
  obtain ⟨h1, h2⟩ := h
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 200) (by decide)) as %sl ⟨Hsl, Hcap, -⟩
  try wp_auto
  imod (typedPointsto_dfractional p_ptr _).dfractional_persist (DFrac.own 1) $$ p with #Hp
  icases (pqwire.PartialSigWithNonce.PartialSigWithNonce_access_load_Sig (GF := GF) p_ptr v
    DFrac.discard).access_strict $$ Hp with ⟨#Hf1, -⟩
  ihave #Hs1 := slice_array_dq (GF := GF) _ 66 v.Sig' DFrac.discard
    (by rw [h1]; simp [p.sig.2]) $$ Hf1
  rw [slice_arrayIndexRef_zeroW]
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl _ _ _ DFrac.discard)
    $$ [Hsl Hcap] as %sl1 ⟨Hsl1, Hcap1, -⟩
  · iframe; iexact Hs1
  try wp_auto
  icases (pqwire.PartialSigWithNonce.PartialSigWithNonce_access_load_Nonce (GF := GF) p_ptr v
    DFrac.discard).access_strict $$ Hp with ⟨#Hf2, -⟩
  ihave #Hs2 := slice_array_dq (GF := GF) _ 134 v.Nonce' DFrac.discard
    (by rw [h2]; simp [p.nonce.2]) $$ Hf2
  rw [slice_arrayIndexRef_zeroW]
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl1 _ _ _ DFrac.discard)
    $$ [Hsl1 Hcap1] as %sl2 ⟨Hsl2, Hcap2, -⟩
  · iframe; iexact Hs2
  try wp_auto
  iapply HΦ
  rw [h1, h2]
  simp only [sint.nat, List.replicate_zero, List.nil_append]
  rw [show BtcLean.Serialize.Codec.encode p = p.sig.1 ++ p.nonce.1 from rfl, ofU8_append]
  iframe

/-- Copying `n` bytes into a whole `n`-byte array, as the translation writes
`copy(a[:], src)`, leaves the array holding the bytes. -/
theorem wpCopyArray (l : Loc) (n : Int) (hn : 0 < n ∧ n < 2 ^ 63) (a : GoArray w8 n)
    (src : GoSlice) (xs : List w8) (hx : (xs.length : Int) = n) :
    {{ (typedPointsto l a (DFrac.own 1) ∗ src ↦*□ xs : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 n - W64 0) (W64 n - W64 0))))
        (Val #src))
    {{ (k : w64), RET #k; typedPointsto l (array.mk n xs : GoArray w8 n) (DFrac.own 1) }} := by
  iintro %Φ ⟨Ha, #Hsrc⟩ HΦ
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hn.1)
  icases array_len _ _ m a.arr $$ Ha with %Hal
  ihave Hsl := slice_array_dq (GF := GF) _ m a (DFrac.own 1) (by omega) $$ Ha
  rw [slice_arrayIndexRef_zeroW]
  wp_apply (wp_slice_copy (V := w8) _ _ src xs DFrac.discard) $$ [Hsl] as %k ⟨-, Hsl, -⟩
  · isplitl [Hsl]; iexact Hsl; iexact Hsrc
  have hx' : xs.length = m := by omega
  have e : xs.take a.arr.length ++ a.arr.drop xs.length = xs := by
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
  rw [e]
  ihave Hfld := array_of_slice_n (GF := GF) _ m (by omega) (by omega) _ $$ Hsl
  iapply HΦ
  iexact Hfld

omit [pqwire.Assumptions] in
/-- Read access to a slice gives read access to the window `[lo, hi)` of it,
with the bounds as natural numbers. -/
theorem window_nat (s : GoSlice) (bs : List w8) (lo hi : Nat) (hlo : lo ≤ hi)
    (hhi : hi < 2 ^ 63) (hlen : hi ≤ bs.length) :
    (s ↦*□ bs : IProp GF) ⊢ slice.slice s w8 (W64 lo) (W64 hi) ↦*□ subslice lo hi bs := by
  iintro #H
  ihave %Hl := ownSlice_len $$ H
  have e1 : sint.Z (W64 (lo : Int)) = lo := by word
  have e2 : sint.Z (W64 (hi : Int)) = hi := by word
  ihave H2 := ownSlice_window GF s bs (W64 lo) (W64 hi) ⟨by omega, by omega, by
    have : (bs.length : Int) = sint.Z s.len := by rw [Hl.1]; word
    omega⟩ $$ H
  have n1 : sint.nat (W64 (lo : Int)) = lo := by
    rw [show sint.nat (W64 (lo : Int)) = (sint.Z (W64 (lo : Int))).toNat from rfl, e1]; simp
  have n2 : sint.nat (W64 (hi : Int)) = hi := by
    rw [show sint.nat (W64 (hi : Int)) = (sint.Z (W64 (hi : Int))).toNat from rfl, e2]; simp
  rw [n1, n2]
  iexact H2

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- Two adjacent windows of a list are one window. -/
theorem subslice_append {α : Type} (l : List α) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ l.length) : subslice a b l ++ subslice b c l = subslice a c l := by
  have h1 : l.take c = l.take b ++ (l.take c).drop b := by
    conv_lhs => rw [← List.take_append_drop b (l.take c)]
    rw [List.take_take, Nat.min_eq_left hbc]
  simp only [subslice]
  conv_rhs => rw [h1]
  rw [List.drop_append_of_le_length (by simp; omega)]

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- The window over a whole list is the list. -/
theorem subslice_all {α : Type} (l : List α) (n : Nat) (h : l.length = n) :
    subslice 0 n l = l := by
  simp [subslice, ← h]

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- A window commutes with the conversion between byte types. -/
theorem ofU8_subslice (a b : Nat) (bs : List w8) :
    ofU8 (subslice a b (toU8 bs)) = subslice a b bs := by
  simp [subslice, ofU8_drop, ofU8_take]

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- A whole codec whose encodings all have length `n` rejects every input of
another length. -/
theorem whole_decode_none_of_length {α : Type} [_root_.PqChain.Wire.WholeCodec α] (n : Nat)
    (hlen : ∀ a : α, (_root_.PqChain.Wire.WholeCodec.encode a).length = n) (bs : List UInt8)
    (h : bs.length ≠ n) : _root_.PqChain.Wire.WholeCodec.decode (α := α) bs = none :=
  _root_.PqGoose.Wire.whole_decode_eq_none bs fun a ha => h (ha ▸ hlen a)

/-- What a value decoder returns against the Lean whole-value decoder: on
success the nil error and a Go value holding the decoded Lean value, and
otherwise a non-nil error. -/
def ValOut {G α : Type} [_root_.PqChain.Wire.WholeCodec α] (Rep : G → α → Prop)
    (bs : List UInt8) (gv : G) (err : GoInterface) : Prop :=
  match _root_.PqChain.Wire.WholeCodec.decode (α := α) bs with
  | some a => err = interface.nil ∧ Rep gv a
  | none => err ≠ interface.nil

/-- `decodePartialSigWithNonce` returns what the Lean decoder returns. -/
theorem wpPswnDecode (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ s ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.decodePartialSigWithNonce [])) (Val #s))
    {{ (pv : pqwire.PartialSigWithNonce) (err : GoInterface), RET (PairV #pv #err);
        ⌜ValOut PswnRep (toU8 bs) pv err⌝ }} := by
  wp_start as ⟨#Henv, #Hs⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  ihave %Hwf := ownSlice_wf $$ Hs
  have Hlen : bs.length = 200 ∨ bs.length ≠ 200 := by omega
  wp_if_destruct
  · have H200 : bs.length = 200 := by rw [Hl.1, Hif]; rfl
    have Hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ sint.Z s.cap := by
      refine ⟨by decide, by decide, ?_⟩
      have : sint.Z s.len = 200 := by rw [Hif]; rfl
      rw [show sint.Z (W64 66) = 66 from rfl]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true Hb1)]
    ihave #Hw1 := window_nat s bs 0 66 (by norm_num) (by norm_num) (by omega) $$ Hs
    icases (pqwire.PartialSigWithNonce.PartialSigWithNonce_access_store_Sig (GF := GF) p_ptr _
      (array.mk 66 (subslice 0 66 bs))).access_strict $$ p
      with ⟨Hfld, Hclose⟩
    wp_apply (wpCopyArray (GF := GF) _ 66 (by norm_num) _ _
      (subslice 0 66 bs) (by simp [subslice, H200]))
      $$ [Hfld] as %k1 Hfld
    · iframe; iexact Hw1
    ihave p := Hclose $$ Hfld
    try wp_auto
    have hcap : 200 ≤ sint.Z s.cap := by
      have : sint.Z s.len = 200 := by rw [Hif]; rfl
      omega
    rw [Hif, ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
      rw [show sint.Z (W64 200) = 200 from rfl]; omega⟩)]
    ihave #Hw2 := window_nat s bs 66 200 (by norm_num) (by norm_num) (by omega) $$ Hs
    icases (pqwire.PartialSigWithNonce.PartialSigWithNonce_access_store_Nonce (GF := GF) p_ptr _
      (array.mk 134 (subslice 66 200 bs))).access_strict $$ p
      with ⟨Hfld, Hclose⟩
    wp_apply (wpCopyArray (GF := GF) _ 134 (by norm_num) _ _
      (subslice 66 200 bs) (by simp [subslice, H200]))
      $$ [Hfld] as %k2 Hfld
    · iframe; iexact Hw2
    ihave p := Hclose $$ Hfld
    try wp_auto
    iapply HΦ
    ipureintro
    have hl : (toU8 bs).length = 200 := by simp [toU8, H200]
    let pl : _root_.PqChain.Wire.PartialSigWithNonce :=
      ⟨⟨(toU8 bs).take 66, by simp [hl]⟩, ⟨(toU8 bs).drop 66, by simp [hl]⟩⟩
    have hd : _root_.PqChain.Wire.WholeCodec.decode (toU8 bs) = some pl := by
      rw [_root_.PqGoose.Wire.whole_decode_eq_some]
      show _ = (toU8 bs).take 66 ++ (toU8 bs).drop 66
      simp
    simp only [ValOut, hd]
    refine ⟨by trivial, ?_, ?_⟩
    · show subslice 0 66 bs = ofU8 ((toU8 bs).take 66)
      simp [subslice, ← toU8_take]
    · show subslice 66 200 bs = ofU8 ((toU8 bs).drop 66)
      simp [subslice, ← toU8_drop, ← H200]
  · wp_apply (wpBadLen Errorf) $$ [] as %e %He
    · iexact Henv
    try wp_auto
    iapply HΦ
    ipureintro
    have hne : bs.length ≠ 200 := by
      intro h; apply Hif
      have h1 := Hl.1
      rw [h, show sint.nat s.len = (sint.Z s.len).toNat from rfl] at h1
      have h2 := Hl.2
      word
    simp only [ValOut, whole_decode_none_of_length 200 _root_.PqChain.Wire.PartialSigWithNonce.encode_length (toU8 bs) (by simpa [toU8] using hne)]
    exact He

/-- Appending a whole byte array, as the translation writes
`append(b, a[:]...)`, appends the array's bytes. -/
theorem wpAppendArray (sl : GoSlice) (vs : List w8) (l : Loc) (n : Int) (a : GoArray w8 n)
    (hlen : a.arr.length < 2 ^ 63) :
    {{ (sl ↦* vs ∗ ownSliceCap w8 sl (DFrac.own 1) ∗ typedPointsto l a DFrac.discard : IProp GF) }}
      (App (App (Val #(functions go.append [go.byte.SliceType])) (Val #sl))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 n - W64 0) (W64 n - W64 0))))
    {{ (s' : GoSlice), RET #s'; s' ↦* (vs ++ a.arr) ∗ ownSliceCap w8 s' (DFrac.own 1) }} := by
  iintro %Φ ⟨Hsl, Hcap, #Ha⟩ HΦ
  ihave #Hsa := slice_array_dq (GF := GF) _ n a DFrac.discard hlen $$ Ha
  rw [slice_arrayIndexRef_zeroW]
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl _ _ _ DFrac.discard)
    $$ [Hsl Hcap] as %s' ⟨Hs', Hc', -⟩
  · iframe; iexact Hsa
  iapply HΦ
  iframe

set_option hygiene false in
/-- Copy the window `[lo, hi)` of the input `s` into the `n`-byte array field
that `acc` opens on the value at `p_ptr`. `HL` gives the input's length and
`hcap` bounds its capacity. -/
macro "copy_field" ptr:term:max acc:term:max lo:term:max hi:term:max n:term:max : tactic => `(tactic| (
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
    rw [show sint.Z (W64 $hi) = $hi from rfl]; omega⟩)]
  icases ($acc (GF := GF) $ptr _ (array.mk $n (subslice $lo $hi bs))).access_strict $$ p
    with ⟨Hfld, Hclose⟩
  wp_apply (wpCopyArray (GF := GF) _ $n (by norm_num) _ _ (subslice $lo $hi bs)
    (by simp [subslice, HL])) $$ [Hfld] as %_ Hfld
  · iframe
    iapply (window_nat s bs $lo $hi (by norm_num) (by norm_num) (by omega))
    iexact Hs
  ihave p := Hclose $$ Hfld
  try wp_auto))

/-- A Go `P521ChannelKeys` holds a Lean one: each array holds the bytes of the
Lean point. -/
def P521KeysRep (v : pqwire.P521ChannelKeys) (k : _root_.PqChain.Wire.P521ChannelKeys) : Prop :=
  v.FundingPubkey'.arr = ofU8 k.fundingPubkey.1 ∧
    v.RevocationBasepoint'.arr = ofU8 k.revocationBasepoint.1 ∧
    v.PaymentBasepoint'.arr = ofU8 k.paymentBasepoint.1 ∧
    v.DelayedPaymentBasepoint'.arr = ofU8 k.delayedPaymentBasepoint.1 ∧
    v.HtlcBasepoint'.arr = ofU8 k.htlcBasepoint.1 ∧
    v.FirstPerCommitmentPoint'.arr = ofU8 k.firstPerCommitmentPoint.1

/-- `P521ChannelKeys.encode` returns the 402 bytes of the Lean codec. -/
theorem wpP521KeysEncode (v : pqwire.P521ChannelKeys)
    (k : _root_.PqChain.Wire.P521ChannelKeys) (h : P521KeysRep v k) :
    {{ (True : IProp GF) }}
      (App (Val #(methods pqwire.P521ChannelKeys.ty go!"encode" #v)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Serialize.Codec.encode k) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start
  wp_auto
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 402) (by decide)) as %sl0 ⟨Hsl, Hcap, -⟩
  try wp_auto
  imod (typedPointsto_dfractional k_ptr _).dfractional_persist (DFrac.own 1) $$ k with #Hp
  icases (pqwire.P521ChannelKeys.P521ChannelKeys_access_load_FundingPubkey (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf0, -⟩
  wp_apply (wpAppendArray (GF := GF) sl0 _ _ 67 _ (by rw [h1]; simp [k.fundingPubkey.2]))
    $$ [Hsl Hcap] as %sl1 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf0
  try wp_auto
  icases (pqwire.P521ChannelKeys.P521ChannelKeys_access_load_RevocationBasepoint (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf1, -⟩
  wp_apply (wpAppendArray (GF := GF) sl1 _ _ 67 _ (by rw [h2]; simp [k.revocationBasepoint.2]))
    $$ [Hsl Hcap] as %sl2 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf1
  try wp_auto
  icases (pqwire.P521ChannelKeys.P521ChannelKeys_access_load_PaymentBasepoint (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf2, -⟩
  wp_apply (wpAppendArray (GF := GF) sl2 _ _ 67 _ (by rw [h3]; simp [k.paymentBasepoint.2]))
    $$ [Hsl Hcap] as %sl3 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf2
  try wp_auto
  icases (pqwire.P521ChannelKeys.P521ChannelKeys_access_load_DelayedPaymentBasepoint (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf3, -⟩
  wp_apply (wpAppendArray (GF := GF) sl3 _ _ 67 _ (by rw [h4]; simp [k.delayedPaymentBasepoint.2]))
    $$ [Hsl Hcap] as %sl4 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf3
  try wp_auto
  icases (pqwire.P521ChannelKeys.P521ChannelKeys_access_load_HtlcBasepoint (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf4, -⟩
  wp_apply (wpAppendArray (GF := GF) sl4 _ _ 67 _ (by rw [h5]; simp [k.htlcBasepoint.2]))
    $$ [Hsl Hcap] as %sl5 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf4
  try wp_auto
  icases (pqwire.P521ChannelKeys.P521ChannelKeys_access_load_FirstPerCommitmentPoint (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf5, -⟩
  wp_apply (wpAppendArray (GF := GF) sl5 _ _ 67 _ (by rw [h6]; simp [k.firstPerCommitmentPoint.2]))
    $$ [Hsl Hcap] as %sl6 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf5
  try wp_auto
  iapply HΦ
  rw [h1, h2, h3, h4, h5, h6]
  simp only [sint.nat, List.replicate_zero, List.nil_append, List.append_assoc]
  rw [show BtcLean.Serialize.Codec.encode k = k.fundingPubkey.1 ++ (k.revocationBasepoint.1 ++
    (k.paymentBasepoint.1 ++ (k.delayedPaymentBasepoint.1 ++ (k.htlcBasepoint.1 ++
    k.firstPerCommitmentPoint.1)))) from rfl]
  simp only [ofU8_append]
  iframe

/-- `decodeP521ChannelKeys` returns what the Lean decoder returns. -/
theorem wpP521KeysDecode (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ s ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.decodeP521ChannelKeys [])) (Val #s))
    {{ (kv : pqwire.P521ChannelKeys) (err : GoInterface), RET (PairV #kv #err);
        ⌜ValOut P521KeysRep (toU8 bs) kv err⌝ }} := by
  wp_start as ⟨#Henv, #Hs⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  ihave %Hwf := ownSlice_wf $$ Hs
  wp_if_destruct
  · have HL : bs.length = 402 := by rw [Hl.1, Hif]; rfl
    have hcap : 402 ≤ sint.Z s.cap := by
      have : sint.Z s.len = 402 := by rw [Hif]; rfl
      omega
    ihave p := k
    copy_field k_ptr pqwire.P521ChannelKeys.P521ChannelKeys_access_store_FundingPubkey 0 67 67
    copy_field k_ptr pqwire.P521ChannelKeys.P521ChannelKeys_access_store_RevocationBasepoint 67 134 67
    copy_field k_ptr pqwire.P521ChannelKeys.P521ChannelKeys_access_store_PaymentBasepoint 134 201 67
    copy_field k_ptr pqwire.P521ChannelKeys.P521ChannelKeys_access_store_DelayedPaymentBasepoint 201 268 67
    copy_field k_ptr pqwire.P521ChannelKeys.P521ChannelKeys_access_store_HtlcBasepoint 268 335 67
    copy_field k_ptr pqwire.P521ChannelKeys.P521ChannelKeys_access_store_FirstPerCommitmentPoint 335 402 67
    iapply HΦ
    ipureintro
    have hl : (toU8 bs).length = 402 := by simp [toU8, HL]
    let t := toU8 bs
    let kl : _root_.PqChain.Wire.P521ChannelKeys :=
      ⟨⟨subslice 0 67 t, by simp [subslice, t, hl]⟩, ⟨subslice 67 134 t, by simp [subslice, t, hl]⟩,
        ⟨subslice 134 201 t, by simp [subslice, t, hl]⟩, ⟨subslice 201 268 t, by simp [subslice, t, hl]⟩,
        ⟨subslice 268 335 t, by simp [subslice, t, hl]⟩, ⟨subslice 335 402 t, by simp [subslice, t, hl]⟩⟩
    have hd : _root_.PqChain.Wire.WholeCodec.decode (toU8 bs) = some kl := by
      rw [_root_.PqGoose.Wire.whole_decode_eq_some]
      show t = subslice 0 67 t ++ (subslice 67 134 t ++ (subslice 134 201 t ++
        (subslice 201 268 t ++ (subslice 268 335 t ++ subslice 335 402 t))))
      rw [subslice_append t 268 335 402 (by omega) (by omega) hl.ge,
        subslice_append t 201 268 402 (by omega) (by omega) hl.ge,
        subslice_append t 134 201 402 (by omega) (by omega) hl.ge,
        subslice_append t 67 134 402 (by omega) (by omega) hl.ge,
        subslice_append t 0 67 402 (by omega) (by omega) hl.ge, subslice_all t 402 hl]
    simp only [ValOut, hd, P521KeysRep]
    refine ⟨by trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [kl, t, ofU8_subslice]
  · wp_apply (wpBadLen Errorf) $$ [] as %e %He
    · iexact Henv
    try wp_auto
    iapply HΦ
    ipureintro
    have hne : bs.length ≠ 402 := by
      intro h; apply Hif
      have h1 := Hl.1
      rw [h, show sint.nat s.len = (sint.Z s.len).toNat from rfl] at h1
      have h2 := Hl.2
      word
    simp only [ValOut, whole_decode_none_of_length 402
      _root_.PqChain.Wire.P521ChannelKeys.encode_length (toU8 bs) (by simpa [toU8] using hne)]
    exact He

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- A byte is encoded as itself. -/
theorem encode_u8 (x : UInt8) : BtcLean.Serialize.Codec.encode x = [x] := by
  show [UInt8.ofBitVec (x.toBitVec.setWidth 8)] = [x]
  simp

/-- A Go `PqChannelKeys` holds a Lean one: each array holds the bytes of the
Lean key, and the depth is the Lean depth. -/
def PqKeysRep (v : pqwire.PqChannelKeys) (k : _root_.PqChain.Wire.PqChannelKeys) : Prop :=
  v.PqFundingKey'.arr = ofU8 k.pqFundingKey.1 ∧
    v.PqRevocationKey'.arr = ofU8 k.pqRevocationKey.1 ∧
    v.PqDelayedKey'.arr = ofU8 k.pqDelayedKey.1 ∧
    v.PqPaymentKey'.arr = ofU8 k.pqPaymentKey.1 ∧
    v.PqFundingDepth' = k.pqFundingDepth.toBitVec

/-- `PqChannelKeys.encode` returns the 193 bytes of the Lean codec. -/
theorem wpPqKeysEncode (v : pqwire.PqChannelKeys)
    (k : _root_.PqChain.Wire.PqChannelKeys) (h : PqKeysRep v k) :
    {{ (True : IProp GF) }}
      (App (Val #(methods pqwire.PqChannelKeys.ty go!"encode" #v)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Serialize.Codec.encode k) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start
  wp_auto
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 193) (by decide)) as %sl0 ⟨Hsl, Hcap, -⟩
  try wp_auto
  imod (typedPointsto_dfractional k_ptr _).dfractional_persist (DFrac.own 1) $$ k with #Hp
  icases (pqwire.PqChannelKeys.PqChannelKeys_access_load_PqFundingKey (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf0, -⟩
  wp_apply (wpAppendArray (GF := GF) sl0 _ _ 48 _ (by rw [h1]; simp [k.pqFundingKey.2]))
    $$ [Hsl Hcap] as %sl1 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf0
  try wp_auto
  icases (pqwire.PqChannelKeys.PqChannelKeys_access_load_PqRevocationKey (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf1, -⟩
  wp_apply (wpAppendArray (GF := GF) sl1 _ _ 48 _ (by rw [h2]; simp [k.pqRevocationKey.2]))
    $$ [Hsl Hcap] as %sl2 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf1
  try wp_auto
  icases (pqwire.PqChannelKeys.PqChannelKeys_access_load_PqDelayedKey (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf2, -⟩
  wp_apply (wpAppendArray (GF := GF) sl2 _ _ 48 _ (by rw [h3]; simp [k.pqDelayedKey.2]))
    $$ [Hsl Hcap] as %sl3 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf2
  try wp_auto
  icases (pqwire.PqChannelKeys.PqChannelKeys_access_load_PqPaymentKey (GF := GF) k_ptr v DFrac.discard).access_strict $$ Hp with ⟨#Hf3, -⟩
  wp_apply (wpAppendArray (GF := GF) sl3 _ _ 48 _ (by rw [h4]; simp [k.pqPaymentKey.2]))
    $$ [Hsl Hcap] as %sl4 ⟨Hsl, Hcap⟩
  · iframe; iexact Hf3
  try wp_auto
  icases (pqwire.PqChannelKeys.PqChannelKeys_access_load_PqFundingDepth (GF := GF) k_ptr v DFrac.discard).access_strict
    $$ Hp with ⟨#Hf4, -⟩
  try wp_auto
  wp_apply wp_slice_literal (V := w8)
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  try wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl4 _ _ _ (DFrac.own 1))
    $$ [Hsl Hcap Hlit] as %sl5 ⟨Hsl, Hcap, -⟩
  · iframe
  try wp_auto
  iapply HΦ
  rw [h1, h2, h3, h4, h5]
  simp only [sint.nat, List.replicate_zero, List.nil_append, List.append_assoc, List.set_cons_zero]
  rw [show BtcLean.Serialize.Codec.encode k = k.pqFundingKey.1 ++ (k.pqRevocationKey.1 ++
    (k.pqDelayedKey.1 ++ (k.pqPaymentKey.1 ++ BtcLean.Serialize.Codec.encode k.pqFundingDepth))) from rfl,
    encode_u8]
  simp only [ofU8_append]
  rw [show ofU8 [k.pqFundingDepth] = [k.pqFundingDepth.toBitVec] from rfl]
  iframe

/-- `decodePqChannelKeys` returns what the Lean decoder returns. -/
theorem wpPqKeysDecode (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List w8) :
    {{ (WireEnv ∗ s ↦*□ bs : IProp GF) }}
      (App (Val #(functions pqwire.decodePqChannelKeys [])) (Val #s))
    {{ (kv : pqwire.PqChannelKeys) (err : GoInterface), RET (PairV #kv #err);
        ⌜ValOut PqKeysRep (toU8 bs) kv err⌝ }} := by
  wp_start as ⟨#Henv, #Hs⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  ihave %Hwf := ownSlice_wf $$ Hs
  wp_if_destruct
  · have HL : bs.length = 193 := by rw [Hl.1, Hif]; rfl
    have hcap : 193 ≤ sint.Z s.cap := by
      have : sint.Z s.len = 193 := by rw [Hif]; rfl
      omega
    ihave p := k
    copy_field k_ptr pqwire.PqChannelKeys.PqChannelKeys_access_store_PqFundingKey 0 48 48
    copy_field k_ptr pqwire.PqChannelKeys.PqChannelKeys_access_store_PqRevocationKey 48 96 48
    copy_field k_ptr pqwire.PqChannelKeys.PqChannelKeys_access_store_PqDelayedKey 96 144 48
    copy_field k_ptr pqwire.PqChannelKeys.PqChannelKeys_access_store_PqPaymentKey 144 192 48
    obtain ⟨b192, Hb⟩ : ∃ y, bs[192]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbd : 0 ≤ sint.Z (W64 192) ∧ sint.Z (W64 192) < sint.Z s.len :=
      ⟨by decide, by rw [Hif]; decide⟩
    simp only [Hbd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index s (sint.Z (W64 192)) bs DFrac.discard b192 (by decide) $$ [] as -
    · isplitr
      · iexact Hs
      · ipureintro; exact Hb
    try wp_auto
    iapply HΦ
    ipureintro
    have hl : (toU8 bs).length = 193 := by simp [toU8, HL]
    let t := toU8 bs
    have ht : t[192]? = some (UInt8.ofBitVec b192) := by simp [t, toU8, Hb]
    let kl : _root_.PqChain.Wire.PqChannelKeys :=
      ⟨⟨subslice 0 48 t, by simp [subslice, t, hl]⟩, ⟨subslice 48 96 t, by simp [subslice, t, hl]⟩,
        ⟨subslice 96 144 t, by simp [subslice, t, hl]⟩, ⟨subslice 144 192 t, by simp [subslice, t, hl]⟩,
        UInt8.ofBitVec b192⟩
    have hd : _root_.PqChain.Wire.WholeCodec.decode (toU8 bs) = some kl := by
      rw [_root_.PqGoose.Wire.whole_decode_eq_some]
      show t = subslice 0 48 t ++ (subslice 48 96 t ++ (subslice 96 144 t ++
        (subslice 144 192 t ++ BtcLean.Serialize.Codec.encode (UInt8.ofBitVec b192))))
      have h1 : subslice 192 193 t = [UInt8.ofBitVec b192] := by
        simp only [subslice, List.drop_take]
        have h192 : 192 < t.length := by simp only [t]; omega
        rw [List.take_one_drop_eq_of_lt_length h192]
        simp only [List.getElem?_eq_getElem h192] at ht
        exact congrArg (· :: []) (Option.some.inj ht)
      rw [encode_u8, ← h1,
        subslice_append t 144 192 193 (by omega) (by omega) hl.ge,
        subslice_append t 96 144 193 (by omega) (by omega) hl.ge,
        subslice_append t 48 96 193 (by omega) (by omega) hl.ge,
        subslice_append t 0 48 193 (by omega) (by omega) hl.ge, subslice_all t 193 hl]
    simp only [ValOut, hd, PqKeysRep]
    refine ⟨by trivial, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [kl, t, ofU8_subslice]
  · wp_apply (wpBadLen Errorf) $$ [] as %e %He
    · iexact Henv
    try wp_auto
    iapply HΦ
    ipureintro
    have hne : bs.length ≠ 193 := by
      intro h; apply Hif
      have h1 := Hl.1
      rw [h, show sint.nat s.len = (sint.Z s.len).toNat from rfl] at h1
      have h2 := Hl.2
      word
    simp only [ValOut, whole_decode_none_of_length 193
      _root_.PqChain.Wire.PqChannelKeys.encode_length (toU8 bs) (by simpa [toU8] using hne)]
    exact He

/-- `encode` through a pointer, as the message encoders call it, returns the
bytes of the Lean codec. -/
theorem wpPswnEncodePtr (m : Loc) (v : pqwire.PartialSigWithNonce)
    (p : _root_.PqChain.Wire.PartialSigWithNonce) (h : PswnRep v p) :
    {{ (m ↦□ v : IProp GF) }}
      (App (Val #(methods pqwire.PartialSigWithNonce.ty.PointerType go!"encode" #m)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Serialize.Codec.encode p) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as #Hm
  wp_auto
  wp_apply (wpPswnEncode v p h) as %out ⟨Hout, Hcap⟩
  iapply HΦ
  iframe

/-- `encode` through a pointer, as the message encoders call it, returns the
bytes of the Lean codec. -/
theorem wpP521KeysEncodePtr (m : Loc) (v : pqwire.P521ChannelKeys)
    (k : _root_.PqChain.Wire.P521ChannelKeys) (h : P521KeysRep v k) :
    {{ (m ↦□ v : IProp GF) }}
      (App (Val #(methods pqwire.P521ChannelKeys.ty.PointerType go!"encode" #m)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Serialize.Codec.encode k) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as #Hm
  wp_auto
  wp_apply (wpP521KeysEncode v k h) as %out ⟨Hout, Hcap⟩
  iapply HΦ
  iframe

/-- `encode` through a pointer, as the message encoders call it, returns the
bytes of the Lean codec. -/
theorem wpPqKeysEncodePtr (m : Loc) (v : pqwire.PqChannelKeys)
    (k : _root_.PqChain.Wire.PqChannelKeys) (h : PqKeysRep v k) :
    {{ (m ↦□ v : IProp GF) }}
      (App (Val #(methods pqwire.PqChannelKeys.ty.PointerType go!"encode" #m)) (Val #()))
    {{ (out : GoSlice), RET #out;
        out ↦* ofU8 (BtcLean.Serialize.Codec.encode k) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as #Hm
  wp_auto
  wp_apply (wpPqKeysEncode v k h) as %out ⟨Hout, Hcap⟩
  iapply HΦ
  iframe

/-- `decodePartialSigWithNonce` on the bytes of a Lean value, as the set decoders call it on a
record's value. -/
theorem wpPswnDecodeU8 (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodePartialSigWithNonce [])) (Val #s))
    {{ (gv : pqwire.PartialSigWithNonce) (err : GoInterface), RET (PairV #gv #err);
        ⌜ValOut PswnRep bs gv err⌝ }} := by
  have h := wpPswnDecode Errorf s (ofU8 bs)
  rwa [toU8_ofU8] at h

/-- `decodeP521ChannelKeys` on the bytes of a Lean value, as the set decoders call it on a
record's value. -/
theorem wpP521KeysDecodeU8 (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodeP521ChannelKeys [])) (Val #s))
    {{ (gv : pqwire.P521ChannelKeys) (err : GoInterface), RET (PairV #gv #err);
        ⌜ValOut P521KeysRep bs gv err⌝ }} := by
  have h := wpP521KeysDecode Errorf s (ofU8 bs)
  rwa [toU8_ofU8] at h

/-- `decodePqChannelKeys` on the bytes of a Lean value, as the set decoders call it on a
record's value. -/
theorem wpPqKeysDecodeU8 (Errorf : ErrorfContract GF) (s : GoSlice) (bs : List UInt8) :
    {{ (WireEnv ∗ s ↦*□ ofU8 bs : IProp GF) }}
      (App (Val #(functions pqwire.decodePqChannelKeys [])) (Val #s))
    {{ (gv : pqwire.PqChannelKeys) (err : GoInterface), RET (PairV #gv #err);
        ⌜ValOut PqKeysRep bs gv err⌝ }} := by
  have h := wpPqKeysDecode Errorf s (ofU8 bs)
  rwa [toU8_ofU8] at h

end

end PqGoose
end Perennial
