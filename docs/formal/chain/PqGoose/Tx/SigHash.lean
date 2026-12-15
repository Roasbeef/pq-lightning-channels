import PqGoose.Tx.Serialize
import PqGoose.Tx.SigHashPure
/-!
  # pqtx's `SigHash` against btclean's BIP 341 signature message

  `SigHash` computes the BIP 341 signature hash for a script-path spend
  with no annex: it writes the signature message field by field and
  returns its `TapSighash` tagged hash. The spec here says it returns what
  btclean's `preimage` defines, with the BIP 342 extension of the given
  leaf hash, key version 0 and no executed `OP_CODESEPARATOR`.

  How the Go inputs hold btclean values: the transaction as in
  `Tx/Serialize.lean` (`TxBodyRep`), and the spent outputs as `SpentRep`, a
  read-only slice whose entries hold the outputs by `TxOutRep`.

  Checked claims:

  * `wpTxTaggedHash`: pqtx's `taggedHash` returns btclean's `taggedHash`,
    under the `Sum256` contract.
  * `wpValidHashType`: `validHashType` is btclean's `isValidHashType`.
  * `wpSigHash`: `SigHash` returns the value held in `ErrSigHash` exactly
    when btclean's `preimage` is `none` (or the index is negative), and
    otherwise the nil error and the `TapSighash` hash of the preimage's
    bytes. It does not assume that value is non-nil; `errors.New` makes it
    so, by the package initialisation these proofs do not cover. It assumes the
    `Sum256` contract, and that every spent output's script is shorter
    than 2^62 bytes, so the message fits the length `taggedHash` asks for.

  Not covered: the signature over the hash, and that the hash commits to
  what BIP 341 intends; the spec only says Go and btclean compute the same
  bytes.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqtx.Assumptions]

omit [encoding.binary.Assumptions] in
/-- `taggedHash(tag, msg)` returns btclean's tagged hash of the tag and the
message. -/
theorem wpTxTaggedHash (Sum : Sum256Contract GF) (tag : String) (smsg : GoSlice) (msg : List w8)
    (dq : DFrac) (small : msg.length + 64 < 2 ^ 63) :
    {{ (smsg ↦*{dq} msg : IProp GF) }}
      (App (App (Val #(functions pqtx.taggedHash [])) (Val #(ofU8 tag.toUTF8.toList)))
        (Val #smsg))
    {{ RET #(array.mk 32 (ofU8 (BtcLean.Secp256k1.taggedHash tag (toU8 msg))) : GoArray w8 32);
        smsg ↦*{dq} msg }} := by
  wp_start as Hm
  ihave %Hlm := ownSlice_len $$ Hm
  try wp_auto
  wp_apply (wp_string_to_bytes (ofU8 tag.toUTF8.toList)) as %stag ⟨Htag, -⟩
  wp_apply (Sum stag _ (DFrac.own 1)) $$ [Htag] as Htag
  · iexact Htag
  try wp_auto
  have hcap : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 64 + smsg.len) := by
    have : (msg.length : Int) = sint.Z smsg.len := by rw [Hlm.1]; word
    constructor
    · decide
    · rw [show sint.Z (W64 0) = 0 from rfl]; word
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 64 + smsg.len) hcap) as %sl ⟨Hsl, Hcap, -⟩
  rw [toU8_ofU8]
  generalize hth : ofU8 (BtcLean.Sha256.sha256 tag.toUTF8.toList) = th
  have hthl : th.length = 32 := by rw [← hth, length_ofU8, BtcLean.Sha256.sha256_length]
  ihave Ht := slice_array (GF := GF) t_ptr 32 (array.mk 32 th) (by simp [hthl]) $$ t
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) t_ptr) (W64 32 - W64 0)
      (W64 32 - W64 0) = slice.mk t_ptr (W64 32) (W64 32) by
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl _ (slice.mk t_ptr (W64 32) (W64 32)) th
    (DFrac.own 1)) $$ [Hsl Hcap Ht] as %sl1 ⟨Hsl1, Hcap1, Ht⟩
  · iframe
  try wp_auto
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) t_ptr) (W64 32 - W64 0)
      (W64 32 - W64 0) = slice.mk t_ptr (W64 32) (W64 32) by
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl]
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl1 _ (slice.mk t_ptr (W64 32) (W64 32)) th
    (DFrac.own 1)) $$ [Hsl1 Hcap1 Ht] as %sl2 ⟨Hsl2, Hcap2, Ht⟩
  · iframe
  try wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) sl2 _ smsg msg dq)
    $$ [Hsl2 Hcap2 Hm] as %sl3 ⟨Hsl3, Hcap3, Hm⟩
  · iframe
  try wp_auto
  wp_apply (Sum sl3 _ (DFrac.own 1)) $$ [Hsl3] as Hsl3
  · iexact Hsl3
  try wp_auto
  have hout : ofU8 (BtcLean.Sha256.sha256 (toU8 (List.replicate 0 (zero_val w8) ++ th ++ th ++ msg))) =
      ofU8 (BtcLean.Secp256k1.taggedHash tag (toU8 msg)) := by
    rw [← hth]
    simp only [List.replicate_zero, List.nil_append, toU8_append, toU8_ofU8,
      BtcLean.Secp256k1.taggedHash]
  rw [hout]
  iapply HΦ
  iexact Hm

omit [encoding.binary.Assumptions] in
/-- `validHashType` accepts exactly the hash types btclean's
`isValidHashType` accepts. -/
theorem wpValidHashType (ht : w8) :
    {{ (True : IProp GF) }}
      (App (Val #(functions pqtx.validHashType [])) (Val #ht))
    {{ RET #(BtcLean.Script.Sighash.Taproot.isValidHashType (UInt8.ofBitVec ht)); True }} := by
  wp_start as -
  wp_auto
  have e := isValidHashType_ofBitVec ht
  rw [show UInt8.ofBitVec ht = { toBitVec := ht } from rfl] at e
  have hlt := ht.isLt
  wp_if_destruct
  · rw [show BtcLean.Script.Sighash.Taproot.isValidHashType { toBitVec := ht } = true by
      rw [e]; simp [uint.Z] at *; omega]
    iapply HΦ; ipureintro; trivial
  · wp_if_destruct
    · wp_if_destruct
      · rw [show BtcLean.Script.Sighash.Taproot.isValidHashType { toBitVec := ht } = true by
          rw [e]; simp [uint.Z] at *; omega]
        iapply HΦ; ipureintro; trivial
      · rw [show BtcLean.Script.Sighash.Taproot.isValidHashType { toBitVec := ht } = false by
          rw [e]; simp [uint.Z] at *; omega]
        iapply HΦ; ipureintro; trivial
    · rw [show BtcLean.Script.Sighash.Taproot.isValidHashType { toBitVec := ht } = false by
        rw [e]; simp [uint.Z] at *; omega]
      iapply HΦ; ipureintro; trivial

omit [pqtx.Assumptions] in
/-- `binary.LittleEndian.AppendUint32` appends btclean's encoding of the
value. -/
theorem wpAppendU32 (s : GoSlice) (bs : List w8) (v : w32) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val ((globalAddr encoding.binary.LittleEndian) @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"AppendUint32")) (Val #s))
        (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (BtcLean.Serialize.Codec.encode (UInt32.ofBitVec v))) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  iintro %Φ ⟨#Hp, Hs, Hc⟩ HΦ
  wp_apply (wpLittleEndianAppendUint32 s bs v) $$ [Hs Hc] as %s' ⟨Hs', Hc'⟩
  · iframe
  iapply HΦ
  rw [_root_.Perennial.PqGoose.encode_u32]
  iframe

omit [pqtx.Assumptions] in
/-- `binary.LittleEndian.AppendUint64` appends btclean's encoding of the
value. -/
theorem wpAppendU64 (s : GoSlice) (bs : List w8) (v : w64) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val ((globalAddr encoding.binary.LittleEndian) @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"AppendUint64")) (Val #s))
        (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ ofU8 (BtcLean.Serialize.Codec.encode (UInt64.ofBitVec v))) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  iintro %Φ ⟨#Hp, Hs, Hc⟩ HΦ
  wp_apply (wpLittleEndianAppendUint64 s bs v) $$ [Hs Hc] as %s' ⟨Hs', Hc'⟩
  · iframe
  iapply HΦ
  rw [_root_.Perennial.PqGoose.encode_u64]
  iframe

/-- The Go slice `spent` holds the btclean outputs `outs`, entry by entry,
read-only. -/
noncomputable def SpentRep (spent : GoSlice) (outs : List BtcLean.TxOut) : IProp GF :=
  iprop(∃ gs : List pqtx.TxOut, spent ↦*□ gs ∗ ⌜gs.length = outs.length⌝ ∗
    [∗list] p ∈ gs.zip outs, TxOutRep p.1 p.2)

instance SpentRep_persistent (spent : GoSlice) (outs : List BtcLean.TxOut) :
    Persistent (SpentRep (GF := GF) spent outs) := by
  unfold SpentRep; infer_instance

/-- What `SigHash` returns against btclean's preimage: on `none` the error
`eSig`, on `some bytes` the nil error and the `TapSighash` hash of the
bytes. -/
def SigHashOut (pre : Option (List UInt8)) (eSig : GoInterface) (h : GoArray w8 32)
    (err : GoInterface) : Prop :=
  match pre with
  | none => err = eSig
  | some bytes => err = interface.nil ∧
      h = array.mk 32 (ofU8 (BtcLean.Secp256k1.taggedHash "TapSighash" bytes))

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- The tag `SigHash` passes, as Goose writes the string's bytes. -/
theorem tapSighashTag :
    ofU8 "TapSighash".toUTF8.toList =
      [84#8, 97#8, 112#8, 83#8, 105#8, 103#8, 104#8, 97#8, 115#8, 104#8] := by
  decide +kernel

-- The proof runs one script over the cases with and without
-- `SIGHASH_SINGLE`, and the linters flag steps that only one case uses.
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- `SigHash(tx, spent, index, hashType, leafHash)` agrees with btclean's
BIP 341 signature message for a script-path spend of the leaf, with no
annex: it returns the value held in `ErrSigHash` when `sigHashPreimage`
is `none`, and
otherwise the nil error and the `TapSighash` hash of its bytes. -/
theorem wpSigHash (Sum : Sum256Contract GF) (tp : Loc) (tv : pqtx.Tx) (tx : BtcLean.Tx)
    (spent : GoSlice) (outs : List BtcLean.TxOut) (index : w64) (hashType : w8)
    (leaf : BtcLean.Hash256) (eSig : GoInterface)
    (hsmall : ∀ o ∈ outs, o.scriptPubKey.code.1.length < 2 ^ 62) :
    {{ (globalAddr pqtx.ErrSigHash ↦□ eSig ∗ □ typedPointsto tp tv DFrac.discard ∗
        □ TxBodyRep tv tx.body ∗ □ SpentRep spent outs ∗
        isPkgInit pkg_id.encoding.binary : IProp GF) }}
      (App (App (App (App (App (Val #(functions pqtx.SigHash [])) (Val #tp)) (Val #spent))
        (Val #index)) (Val #hashType)) (Val #(array.mk 32 (ofU8 leaf.1) : GoArray w8 32)))
    {{ (h : GoArray w8 32) (err : GoInterface), RET (PairV #h #err);
        ⌜SigHashOut (sigHashPreimage tx outs (sint.Z index) (UInt8.ofBitVec hashType) leaf)
          eSig h err⌝ }} := by
  wp_start as ⟨#HeS, #Htp, #Hrep, #Hsp, #Hpkg⟩
  ihave #Hrep' := Hrep
  iunfold TxBodyRep at Hrep'
  icases Hrep' with ⟨%hvl, ⟨%gins, #Hgins, %hgl, #Hgis⟩, ⟨%gouts, #Hgouts, %hol, #Hgos⟩⟩
  ihave #Hsp' := Hsp
  iunfold SpentRep at Hsp'
  icases Hsp' with ⟨%gsp, #Hgsp, %hsl, #Hgss⟩
  ihave %Hil := ownSlice_len $$ Hgins
  ihave %Hol := ownSlice_len $$ Hgouts
  ihave %Hsl := ownSlice_len $$ Hgsp
  icases (pqtx.Tx.Tx_access_load_Inputs (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hin, -⟩
  icases (pqtx.Tx.Tx_access_load_Outputs (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hout, -⟩
  icases (pqtx.Tx.Tx_access_load_Version (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hver, -⟩
  icases (pqtx.Tx.Tx_access_load_LockTime (GF := GF) tp tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hlt, -⟩
  wp_auto
  wp_apply (wpValidHashType hashType)
  wp_if_destruct
  · iapply HΦ
    ipureintro
    have hv : BtcLean.Script.Sighash.Taproot.isValidHashType (UInt8.ofBitVec hashType) = false := by
      revert Hif; cases BtcLean.Script.Sighash.Taproot.isValidHashType _ <;> simp
    simp only [SigHashOut, sigHashPreimage_invalid leaf hv]
  have hv : BtcLean.Script.Sighash.Taproot.isValidHashType (UInt8.ofBitVec hashType) = true := by
    revert Hif; cases BtcLean.Script.Sighash.Taproot.isValidHashType _ <;> simp
  clear Hif
  wp_if_destruct
  · iapply HΦ
    ipureintro
    have hne : outs.length ≠ tx.body.inputs.val.length := by
      intro h
      have e1 : sint.nat spent.len = sint.nat tv.Inputs'.len := by
        rw [← Hsl.1, ← Hil.1, hsl, hgl, h]
      have e2 : spent.len = tv.Inputs'.len := by
        have : sint.Z spent.len = sint.Z tv.Inputs'.len := by
          rw [show sint.nat spent.len = (sint.Z spent.len).toNat from rfl,
            show sint.nat tv.Inputs'.len = (sint.Z tv.Inputs'.len).toNat from rfl] at e1
          omega
        word
      simp [e2] at Hif
    simp only [SigHashOut, sigHashPreimage_length leaf hne]
  have hlen : outs.length = tx.body.inputs.val.length := by
    have e2 : spent.len = tv.Inputs'.len := by simpa using Hif
    rw [← hsl, ← hgl, Hsl.1, Hil.1, e2]
  clear Hif
  have hinl : (tx.body.inputs.val.length : Int) = sint.Z tv.Inputs'.len := by
    rw [← hgl, Hil.1, show sint.nat tv.Inputs'.len = (sint.Z tv.Inputs'.len).toNat from rfl]
    omega
  have houtl : (tx.body.outputs.val.length : Int) = sint.Z tv.Outputs'.len := by
    rw [← hol, Hol.1, show sint.nat tv.Outputs'.len = (sint.Z tv.Outputs'.len).toNat from rfl]
    omega
  wp_if_destruct
  · iapply HΦ
    ipureintro
    simp only [SigHashOut, sigHashPreimage_index leaf (Or.inl (by simpa using Hif))]
  have hpos : 0 ≤ sint.Z index := by simpa using Hif
  clear Hif
  wp_if_destruct
  · iapply HΦ
    ipureintro
    have hn : sigHashPreimage tx outs (sint.Z index) (UInt8.ofBitVec hashType) leaf = none :=
      sigHashPreimage_index leaf (Or.inr (by simp at Hif; omega))
    simp only [SigHashOut, hn]
  have hidx : sint.Z index < sint.Z tv.Inputs'.len := by simp at Hif; omega
  clear Hif
  have hsingle := isSingle_ofBitVec hashType
  have hnone := isNone_ofBitVec hashType
  have hacp := anyoneCanPay_ofBitVec hashType
  set n := (sint.Z index).toNat with hn
  have hni : (n : Int) = sint.Z index := by omega
  have hnin : n < tx.body.inputs.val.length := by omega
  wp_if_destruct
  on_goal 1 =>
    have hs : BtcLean.Script.Sighash.Taproot.isSingle (UInt8.ofBitVec hashType) = true := by
      rw [hsingle]; simpa using Hif
    have hsv := Hif
    clear Hif
    wp_if_destruct
    · iapply HΦ
      ipureintro
      have hn : sigHashPreimage tx outs (sint.Z index) (UInt8.ofBitVec hashType) leaf = none :=
        sigHashPreimage_single leaf hs (by simp at Hif; omega)
      simp only [SigHashOut, hn]
    have hso : BtcLean.Script.Sighash.Taproot.isSingle (UInt8.ofBitVec hashType) = true →
        n < tx.body.outputs.val.length := fun _ => by simp at Hif; omega
    ihave single : iprop(single_ptr ↦ decide (hashType &&& W8 3 = W8 3)) $$ [single]
    · simp only [hsv, decide_true]; iexact single
    clear Hif hs
  on_goal 2 =>
    have hso : BtcLean.Script.Sighash.Taproot.isSingle (UInt8.ofBitVec hashType) = true →
        n < tx.body.outputs.val.length := fun h => by
      rw [hsingle] at h; simp at h; exact absurd h Hif
    ihave single : iprop(single_ptr ↦ decide (hashType &&& W8 3 = W8 3)) $$ [single]
    · first | iexact single | (rw [decide_eq_false Hif]; iexact single)
    clear Hif
  all_goals
    wp_apply wp_slice_literal (V := w8) [_, _]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, Hlc⟩
    wp_auto
    have h0 : [W8 0, hashType] = ofU8 [0x00, UInt8.ofBitVec hashType] := rfl
    rw [h0]
    wp_apply (wpAppendU32 _ _ _) $$ [Hlit Hlc] as %m1 ⟨Hm1, Hmc1⟩
    · iframe
    try wp_auto
    wp_apply (wpAppendU32 _ _ _) $$ [Hm1 Hmc1] as %m2 ⟨Hm2, Hmc2⟩
    · iframe
    try wp_auto
    rw [hvl.1, hvl.2]
    simp only [← ofU8_append, UInt32.ofBitVec_toBitVec]
    set ht := UInt8.ofBitVec hashType with hht
    set base : List UInt8 := [0, ht] ++ BtcLean.Serialize.Codec.encode tx.body.version ++
      BtcLean.Serialize.Codec.encode tx.body.lockTime with hbase
    wp_join iprop(∃ (M : GoSlice), msg_ptr ↦ M ∗
        M ↦* ofU8 (base ++ acpFields tx.body outs ht) ∗ ownSliceCap w8 M (DFrac.own 1) ∗
        tx_ptr ↦ tp ∗ spent_ptr ↦ spent)
      with [msg Hm2 Hmc2 tx spent] as ⟨%M1, msg, HM, HMc, tx, spent⟩
    · try wp_auto
      revert i_ptr
      rename' i_ptr => ui
      intro i_ptr
      irename: (ui ↦ (zero_val w64 : w64)) => Hui
      set ins := tx.body.inputs.val with hins
      ihave Hnil1 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
      ihave Hnc1 := ownSliceCap_nil (V := w8) (GF := GF)
      ihave Hnil2 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
      ihave Hnc2 := ownSliceCap_nil (V := w8) (GF := GF)
      ihave Hnil3 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
      ihave Hnc3 := ownSliceCap_nil (V := w8) (GF := GF)
      ihave Hnil4 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
      ihave Hnc4 := ownSliceCap_nil (V := w8) (GF := GF)
      ihave IH : iprop(∃ (iv : w64) (pv av sv qv : GoSlice) (inv : pqtx.TxIn) (uiv : w64),
          "Hiv" ∷ i_ptr ↦ iv ∗ "Hinv" ∷ in_ptr ↦ inv ∗ "Hui" ∷ ui ↦ uiv ∗
          "Hpv" ∷ prevouts_ptr ↦ pv ∗ "Hav" ∷ amounts_ptr ↦ av ∗
          "Hsv" ∷ scripts_ptr ↦ sv ∗ "Hqv" ∷ sequences_ptr ↦ qv ∗
          "Hp" ∷ pv ↦* ofU8 ((ins.take (sint.Z iv).toNat).flatMap
            (fun x => BtcLean.Serialize.Codec.encode x.prevout)) ∗
          "Hpc" ∷ ownSliceCap w8 pv (DFrac.own 1) ∗
          "Ha" ∷ av ↦* ofU8 ((outs.take (sint.Z iv).toNat).flatMap
            (fun o => BtcLean.Serialize.Codec.encode o.value)) ∗
          "Hac" ∷ ownSliceCap w8 av (DFrac.own 1) ∗
          "Hs" ∷ sv ↦* ofU8 ((outs.take (sint.Z iv).toNat).flatMap
            (fun o => BtcLean.Serialize.Codec.encode o.scriptPubKey)) ∗
          "Hsc" ∷ ownSliceCap w8 sv (DFrac.own 1) ∗
          "Hq" ∷ qv ↦* ofU8 ((ins.take (sint.Z iv).toNat).flatMap
            (fun x => BtcLean.Serialize.Codec.encode x.sequence)) ∗
          "Hqc" ∷ ownSliceCap w8 qv (DFrac.own 1) ∗
          "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z tv.Inputs'.len⌝)
          $$ [i «in» Hui prevouts amounts scripts sequences Hnil1 Hnc1 Hnil2 Hnc2 Hnil3 Hnc3
            Hnil4 Hnc4]
      · iexists _, _, _, _, _, _, _
        iframe
        rw [show sint.Z (W64 0) = 0 from rfl, show (zero_val GoSlice) = slice.nil from rfl]
        simp only [Int.toNat_zero, List.take_zero, List.flatMap_nil, ofU8, List.map_nil]
        isplitr; · iexact Hnil1
        isplitr; · iexact Hnc1
        isplitr; · iexact Hnil1
        isplitr; · iexact Hnc1
        isplitr; · iexact Hnil1
        isplitr; · iexact Hnc1
        isplitr; · iexact Hnil1
        isplitr; · iexact Hnc1
        ipureintro
        exact ⟨le_refl 0, Hil.2⟩
      wp_for IH
      by_cases live : sint.Z iv < sint.Z tv.Inputs'.len
      · simp only [decide_eq_true live, _root_.decide_true, ↓reduceIte]
        wp_auto
        have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
        have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z tv.Inputs'.len :=
          ⟨by word, by word⟩
        rw [ite_eq_left ⟨Hi.1, live⟩]
        set k := (sint.Z iv).toNat with hk
        have hj : k < gins.length := by rw [Hil.1]; word
        have hj' : k < ins.length := by rw [← hgl]; exact hj
        have hjo : k < outs.length := by rw [hlen]; exact hj'
        have hjs : k < gsp.length := by rw [hsl]; exact hjo
        have lives : sint.Z iv < sint.Z spent.len := by
          have : (gsp.length : Int) = sint.Z spent.len := by
            rw [Hsl.1, show sint.nat spent.len = (sint.Z spent.len).toNat from rfl]; omega
          omega
        wp_apply wp_load_slice_index tv.Inputs' (sint.Z iv) gins DFrac.discard gins[k]
          Hi.1 $$ [] as -
        · isplitr
          · iexact Hgins
          ipureintro; exact List.getElem?_eq_getElem hj
        try wp_auto
        have hz : (gins.zip ins)[k]? = some (gins[k], ins[k]) := by
          rw [List.getElem?_zip_eq_some]
          exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
        ihave %hr := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(⌜TxInRep p.1 p.2⌝)) hz $$ Hgis
        obtain ⟨hop, hss, hseq⟩ := hr
        wp_apply (wpAppendOutPoint pv _ _ _ hop) $$ [Hp Hpc] as %p1 ⟨Hp1, Hpc1⟩
        · iframe
        try wp_auto
        have hzs : (gsp.zip outs)[k]? = some (gsp[k], outs[k]) := by
          rw [List.getElem?_zip_eq_some]
          exact ⟨List.getElem?_eq_getElem hjs, List.getElem?_eq_getElem hjo⟩
        ihave #Hor := BigSepL.bigSepL_lookup (Φ := fun _ p => TxOutRep (GF := GF) p.1 p.2) hzs $$ Hgss
        iunfold TxOutRep at Hor
        icases Hor with ⟨%hval, #Hscr⟩
        icases ownSlice_elem_acc (sint.Z iv) gsp[k] spent DFrac.discard gsp Hi.1
          (List.getElem?_eq_getElem hjs) $$ Hgsp with ⟨#Hel, -⟩
        icases (pqtx.TxOut.TxOut_access_load_Value (GF := GF) _ gsp[k]
          DFrac.discard).access_strict $$ Hel with ⟨#Hval, -⟩
        icases (pqtx.TxOut.TxOut_access_load_Script (GF := GF) _ gsp[k]
          DFrac.discard).access_strict $$ Hel with ⟨#Hscp, -⟩
        rw [ite_eq_left ⟨Hi.1, lives⟩]
        wp_auto
        wp_apply (wpAppendU64 av _ _) $$ [Ha Hac] as %a1 ⟨Ha1, Hac1⟩
        · iframe
        try wp_auto
        rw [ite_eq_left ⟨Hi.1, lives⟩]
        wp_auto
        wp_apply (wpAppendVarBytes sv _ gsp[k].Script' _ DFrac.discard) $$ [Hs Hsc]
          as %s1 ⟨Hs1, Hsc1, -⟩
        · iframe; iexact Hscr
        try wp_auto
        wp_apply (wpAppendU32 qv _ _) $$ [Hq Hqc] as %q1 ⟨Hq1, Hqc1⟩
        · iframe
        try wp_auto
        wp_for_post
        simp only at hval hseq
        rw [hval, hseq]
        simp only [UInt64.ofBitVec_toBitVec, UInt32.ofBitVec_toBitVec, length_ofU8, toU8_ofU8]
        iframe
        iexists (iv + W64 1), p1, a1, s1, q1, _, _
        iframe
        rw [hnext, List.take_succ_eq_append_getElem hj', List.take_succ_eq_append_getElem hjo]
        simp only [List.flatMap_append, List.flatMap_singleton, ofU8_append,
          _root_.Perennial.PqGoose.encode_script]
        iframe
        ipureintro
        exact hbnd
      · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
        have hend : (sint.Z iv).toNat = ins.length := by rw [← hgl, Hil.1]; word
        rw [hend, List.take_length, ← hlen, List.take_length]
        try simp only [if_decide_false_eq_true]
        try simp only [_root_.decide_true, ↓reduceIte]
        imod ownSlice_persist $$ Hp with #Hp
        imod ownSlice_persist $$ Ha with #Ha
        imod ownSlice_persist $$ Hs with #Hs
        imod ownSlice_persist $$ Hq with #Hq
        wp_auto
        wp_apply wp_slice_literal (V := GoSlice) [pv, av, sv, qv]
        isplitr
        · ipureintro; rfl
        iintro %lit2 ⟨Hlit2, -⟩
        imod ownSlice_persist $$ Hlit2 with #Hlit2
        wp_auto
        generalize hsl2 : (slice.mk lit2 _ _ : GoSlice) = sl2 at *
        ihave %Hl2 := ownSlice_len $$ Hlit2
        set pairs : List (GoSlice × List UInt8) :=
          [(pv, (ins.flatMap fun x => BtcLean.Serialize.Codec.encode x.prevout)),
            (av, (outs.flatMap fun o => BtcLean.Serialize.Codec.encode o.value)),
            (sv, (outs.flatMap fun o => BtcLean.Serialize.Codec.encode o.scriptPubKey)),
            (qv, (ins.flatMap fun x => BtcLean.Serialize.Codec.encode x.sequence))] with hpairs
        have hfst : [pv, av, sv, qv] = pairs.map Prod.fst := rfl
        rw [hfst] at Hl2
        rw [hfst]
        ihave #HB : iprop([∗list] p ∈ pairs, p.1 ↦*□ ofU8 p.2) $$ []
        · simp only [hpairs, BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
          isplitr; · iexact Hp
          isplitr; · iexact Ha
          isplitr; · iexact Hs
          isplitr; · iexact Hq
          iapply (BigSepL.bigSepL_nil_intro (P := iprop(True)))
          ipureintro; trivial
        set hs : List (List UInt8) := pairs.map fun p => BtcLean.Sha256.sha256 p.2 with hhs
        ihave IH : iprop(∃ (jv : w64) (partv mv : GoSlice),
            "Hjv" ∷ i_ptr ↦ jv ∗ "Hpart" ∷ part_ptr ↦ partv ∗ "msg" ∷ msg_ptr ↦ mv ∗
            "Hm" ∷ mv ↦* ofU8 (base ++ (hs.take (sint.Z jv).toNat).flatten) ∗
            "Hmc" ∷ ownSliceCap w8 mv (DFrac.own 1) ∗
            "%Hj" ∷ ⌜0 ≤ sint.Z jv ∧ sint.Z jv ≤ sint.Z sl2.len⌝) $$ [i part msg Hm2 Hmc2]
        · iexists _, _, _
          iframe
          rw [show sint.Z (W64 0) = 0 from rfl]
          simp only [Int.toNat_zero, List.take_zero, List.flatten_nil, List.append_nil]
          iframe
          ipureintro
          exact ⟨le_refl 0, Hl2.2⟩
        wp_for IH
        have hpl : pairs.length = 4 := rfl
        have hsl2 : sint.Z sl2.len = 4 := by
          have := Hl2.1; simp only [List.length_map, hpl] at this
          rw [show sint.nat sl2.len = (sint.Z sl2.len).toNat from rfl] at this; omega
        by_cases live2 : sint.Z jv < sint.Z sl2.len
        · try simp only [decide_eq_true live2, ↓reduceIte]
          try simp only [_root_.decide_true, if_decide_false_eq_true, ↓reduceIte]
          wp_auto
          have hnext : (sint.Z (jv + W64 1)).toNat = (sint.Z jv).toNat + 1 := by word
          have hbnd : 0 ≤ sint.Z (jv + W64 1) ∧ sint.Z (jv + W64 1) ≤ sint.Z sl2.len :=
            ⟨by word, by word⟩
          rw [ite_eq_left ⟨Hj.1, live2⟩]
          set k := (sint.Z jv).toNat with hk
          have hk4 : k < pairs.length := by rw [hpl]; omega
          have hk4' : k < hs.length := by rw [hhs, List.length_map]; exact hk4
          wp_apply wp_load_slice_index sl2 (sint.Z jv) (pairs.map Prod.fst) DFrac.discard
            pairs[k].1 Hj.1 $$ [] as -
          · isplitr
            · iexact Hlit2
            ipureintro; rw [List.getElem?_map, List.getElem?_eq_getElem hk4]; rfl
          try wp_auto
          ihave #Hk := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(p.1 ↦*□ ofU8 p.2))
            (List.getElem?_eq_getElem hk4) $$ HB
          wp_apply (Sum pairs[k].1 (ofU8 pairs[k].2) DFrac.discard) $$ [] as -
          · iexact Hk
          try wp_auto
          rw [slice_arrayIndexRef_zero32, toU8_ofU8]
          ihave Hsf := slice_array (GF := GF) _ 32
            (array.mk 32 (ofU8 (BtcLean.Sha256.sha256 pairs[k].2)))
            (by simp [BtcLean.Sha256.sha256_length]) $$ h
          wp_apply (wp_slice_append (V := w8) (t := go.byte) mv _ _ _ (DFrac.own 1))
            $$ [Hm Hmc Hsf] as %m3 ⟨Hm3, Hmc3, -⟩
          · iframe
          try wp_auto
          wp_for_post
          iframe
          iexists (jv + W64 1), _, m3
          iframe
          rw [hnext, List.take_succ_eq_append_getElem hk4']
          simp only [List.flatten_append, List.flatten_singleton, ofU8_append, List.append_assoc,
            hhs, List.getElem_map]
          iframe
          ipureintro
          exact hbnd
        · try simp only [decide_eq_false live2, Bool.false_eq_true, ↓reduceIte]
          try simp only [_root_.decide_true, if_decide_false_eq_true, ↓reduceIte]
          have hend2 : (sint.Z jv).toNat = hs.length := by
            rw [hhs, List.length_map, hpl]; omega
          rw [hend2, List.take_length]
          wp_join_done
          iexists mv
          have hA1 : hs.flatten = acpFields tx.body outs ht := by
            have ha : BtcLean.Script.Sighash.Taproot.anyoneCanPay ht = false := by
              rw [hht, hacp, decide_eq_true Hif]; rfl
            rw [acpFields, ha, ← inputHashes]
            simp [hhs, hpairs, hins]
          rw [hA1]
          iframe
    · iexists m2
      have ha : BtcLean.Script.Sighash.Taproot.anyoneCanPay ht = true := by
        rw [hht, hacp, decide_eq_false Hif]; rfl
      rw [acpFields, ha]
      simp only [↓reduceIte, List.append_nil]
      iframe
    wp_join iprop(∃ (M : GoSlice), msg_ptr ↦ M ∗
        M ↦* ofU8 (base ++ acpFields tx.body outs ht ++ outFields tx.body ht) ∗
        ownSliceCap w8 M (DFrac.own 1) ∗ tx_ptr ↦ tp ∗
        single_ptr ↦ decide (hashType &&& W8 3 = W8 3))
      with [msg HM HMc tx single] as ⟨%M2, msg, HM, HMc, tx, single⟩
    · iexists M1
      have ho : outFields tx.body ht = [] := by
        rw [outFields, hnone, decide_eq_true Hif]; rfl
      rw [ho, List.append_nil]
      iframe
    · rename' Hif => Hnn
      wp_if_destruct
      · wp_join_done
        iexists M1
        have ho : outFields tx.body ht = [] := by
          rw [outFields, hsingle, decide_eq_true Hif, Bool.or_true]; rfl
        rw [ho, List.append_nil]
        iframe
      · by_cases hss : hashType &&& W8 3 = W8 3
        · exact absurd hss Hif
        ihave Hnil5 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
        ihave Hnc5 := ownSliceCap_nil (V := w8) (GF := GF)
        set os := tx.body.outputs.val with hos
        ihave IH : iprop(∃ (iv : w64) (ov : GoSlice) (ow : pqtx.TxOut),
            "Hiv" ∷ i_ptr ↦ iv ∗ "Ho" ∷ o_ptr ↦ ow ∗ "Hov" ∷ outs_ptr ↦ ov ∗
            "Hos" ∷ ov ↦* ofU8 ((os.take (sint.Z iv).toNat).flatMap
              BtcLean.Serialize.Codec.encode) ∗
            "Hoc" ∷ ownSliceCap w8 ov (DFrac.own 1) ∗
            "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z tv.Outputs'.len⌝)
            $$ [i o outs Hnil5 Hnc5]
        · iexists _, _, _
          iframe
          rw [show sint.Z (W64 0) = 0 from rfl, show (zero_val GoSlice) = slice.nil from rfl]
          simp only [Int.toNat_zero, List.take_zero, List.flatMap_nil, ofU8, List.map_nil]
          isplitr; · iexact Hnil5
          isplitr; · iexact Hnc5
          ipureintro
          exact ⟨le_refl 0, Hol.2⟩
        wp_for IH
        by_cases live3 : sint.Z iv < sint.Z tv.Outputs'.len
        · try simp only [decide_eq_true live3, ↓reduceIte]
          try simp only [_root_.decide_true, if_decide_false_eq_true, ↓reduceIte]
          wp_auto
          have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
          have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z tv.Outputs'.len :=
            ⟨by word, by word⟩
          rw [ite_eq_left ⟨Hi.1, live3⟩]
          set k := (sint.Z iv).toNat with hk
          have hj : k < gouts.length := by rw [Hol.1]; word
          have hj' : k < os.length := by rw [← hol]; exact hj
          wp_apply wp_load_slice_index tv.Outputs' (sint.Z iv) gouts DFrac.discard gouts[k]
            Hi.1 $$ [] as -
          · isplitr
            · iexact Hgouts
            ipureintro; exact List.getElem?_eq_getElem hj
          try wp_auto
          have hz : (gouts.zip os)[k]? = some (gouts[k], os[k]) := by
            rw [List.getElem?_zip_eq_some]
            exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
          ihave #Hor := BigSepL.bigSepL_lookup (Φ := fun _ p => TxOutRep (GF := GF) p.1 p.2) hz
            $$ Hgos
          wp_apply (wpAppendTxOut ov _ gouts[k] os[k]) $$ [Hos Hoc] as %o1 ⟨Hos1, Hoc1⟩
          · iframe; iexact Hor
          try wp_auto
          wp_for_post
          iframe
          iexists (iv + W64 1), o1, _
          iframe
          rw [hnext, List.take_succ_eq_append_getElem hj']
          simp only [List.flatMap_append, List.flatMap_singleton, ofU8_append]
          iframe
          ipureintro
          exact hbnd
        · try simp only [decide_eq_false live3, Bool.false_eq_true, ↓reduceIte]
          try simp only [_root_.decide_true, if_decide_false_eq_true, ↓reduceIte]
          have hend : (sint.Z iv).toNat = os.length := by rw [← hol, Hol.1]; word
          rw [hend, List.take_length]
          wp_auto
          wp_apply (Sum ov _ (DFrac.own 1)) $$ [Hos] as -
          · iexact Hos
          try wp_auto
          rw [slice_arrayIndexRef_zero32, toU8_ofU8]
          ihave Hsf := slice_array (GF := GF) _ 32
            (array.mk 32 (ofU8 (BtcLean.Sha256.sha256 (os.flatMap BtcLean.Serialize.Codec.encode))))
            (by simp [BtcLean.Sha256.sha256_length]) $$ h
          wp_apply (wp_slice_append (V := w8) (t := go.byte) M1 _ _ _ (DFrac.own 1))
            $$ [HM HMc Hsf] as %m3 ⟨Hm3, Hmc3, -⟩
          · iframe
          try wp_auto
          wp_join_done
          iexists m3
          have ho : outFields tx.body ht = BtcLean.Sha256.sha256
              (os.flatMap BtcLean.Serialize.Codec.encode) := by
            have h1 : BtcLean.Script.Sighash.Taproot.isNone ht = false := by
              rw [hnone, decide_eq_false Hnn]
            have h2 : BtcLean.Script.Sighash.Taproot.isSingle ht = false := by
              rw [hsingle, decide_eq_false Hif]
            rw [outFields, h1, h2, BtcLean.Script.Sighash.Taproot.shaOutputs, encodeElems_eq]; rfl
          rw [ho, ← ofU8_append]
          iframe
    wp_apply wp_slice_literal (V := w8) [_]
    isplitr
    · ipureintro; rfl
    iintro %lit3 ⟨Hlit3, -⟩
    wp_auto
    have h2 : [W8 2] = ofU8 [0x02] := rfl
    rw [h2]
    wp_apply (wp_slice_append (V := w8) (t := go.byte) M2 _ _ _ (DFrac.own 1))
      $$ [HM HMc Hlit3] as %M3 ⟨HM, HMc, -⟩
    · iframe
    try wp_auto
    rw [← ofU8_append]
    have hnin' : n < outs.length := by rw [hlen]; exact hnin
    have hnsp : n < gsp.length := by rw [hsl]; exact hnin'
    have hng : n < gins.length := by rw [hgl]; exact hnin
    have hidx' : sint.Z index = (n : Int) := hni.symm
    wp_join iprop(∃ (M : GoSlice), msg_ptr ↦ M ∗
        M ↦* ofU8 (base ++ acpFields tx.body outs ht ++ outFields tx.body ht ++ [0x02] ++
          inFields n (tx.body.inputs.val[n].prevout, tx.body.inputs.val[n].sequence)
            (outs[n]'hnin') ht) ∗
        ownSliceCap w8 M (DFrac.own 1) ∗ tx_ptr ↦ tp ∗ index_ptr ↦ index)
      with [msg HM HMc tx index spent] as ⟨%M4, msg, HM, HMc, tx, index⟩
    · wp_apply (wpAppendU32 M3 _ _) $$ [HM HMc] as %M5 ⟨HM5, HMc5⟩
      · iframe
      try wp_auto
      wp_join_done
      iexists M5
      have hu : UInt32.ofBitVec (W32 (sint.Z index)) = UInt32.ofNat n := by
        rw [hidx']; apply UInt32.toBitVec_inj.mp; simp [W32]; rfl
      have hi : inFields n (tx.body.inputs.val[n].prevout, tx.body.inputs.val[n].sequence)
          (outs[n]'hnin') ht = BtcLean.Serialize.Codec.encode (UInt32.ofNat n) := by
        rw [inFields, hacp, decide_eq_true Hif]; rfl
      rw [hu, hi, ← ofU8_append]
      iframe
    · rw [ite_eq_left ⟨hpos, hidx⟩]
      wp_apply wp_load_slice_index tv.Inputs' (sint.Z index) gins DFrac.discard gins[n]
        hpos $$ [] as -
      · isplitr
        · iexact Hgins
        ipureintro; rw [hidx']; exact List.getElem?_eq_getElem hng
      try wp_auto
      have hz : (gins.zip tx.body.inputs.val)[n]? = some (gins[n], tx.body.inputs.val[n]) := by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hng, List.getElem?_eq_getElem hnin⟩
      ihave %hr := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(⌜TxInRep p.1 p.2⌝)) hz $$ Hgis
      obtain ⟨hop, hss, hseq⟩ := hr
      wp_apply (wpAppendOutPoint M3 _ _ _ hop) $$ [HM HMc] as %M5 ⟨HM5, HMc5⟩
      · iframe
      try wp_auto
      have hidxs : sint.Z index < sint.Z spent.len := by
        have : (gsp.length : Int) = sint.Z spent.len := by
          rw [Hsl.1, show sint.nat spent.len = (sint.Z spent.len).toNat from rfl]; omega
        omega
      rw [ite_eq_left ⟨hpos, hidxs⟩]
      wp_apply wp_load_slice_index spent (sint.Z index) gsp DFrac.discard gsp[n]
        hpos $$ [] as -
      · isplitr
        · iexact Hgsp
        ipureintro; rw [hidx']; exact List.getElem?_eq_getElem hnsp
      try wp_auto
      have hzs : (gsp.zip outs)[n]? = some (gsp[n], outs[n]) := by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hnsp, List.getElem?_eq_getElem hnin'⟩
      ihave #Hor := BigSepL.bigSepL_lookup (Φ := fun _ p => TxOutRep (GF := GF) p.1 p.2) hzs
        $$ Hgss
      wp_apply (wpAppendTxOut M5 _ gsp[n] outs[n]) $$ [HM5 HMc5] as %M6 ⟨HM6, HMc6⟩
      · iframe; iexact Hor
      try wp_auto
      wp_apply (wpAppendU32 M6 _ _) $$ [HM6 HMc6] as %M7 ⟨HM7, HMc7⟩
      · iframe
      try wp_auto
      wp_join_done
      iexists M7
      simp only at hseq
      rw [hseq, UInt32.ofBitVec_toBitVec]
      have hi : inFields n (tx.body.inputs.val[n].prevout, tx.body.inputs.val[n].sequence)
          (outs[n]'hnin') ht = BtcLean.Serialize.Codec.encode tx.body.inputs.val[n].prevout ++
            BtcLean.Serialize.Codec.encode outs[n] ++
            BtcLean.Serialize.Codec.encode tx.body.inputs.val[n].sequence := by
        rw [inFields, hacp, decide_eq_false Hif, encode_txOut]
        simp [List.append_assoc]
      rw [hi]
      simp only [← ofU8_append, List.append_assoc]
      iframe
    set pre := base ++ acpFields tx.body outs ht ++ outFields tx.body ht ++ [2] ++
        inFields n (tx.body.inputs.val[n].prevout, tx.body.inputs.val[n].sequence)
          (outs[n]'hnin') ht with hpre
    wp_join iprop(∃ (M : GoSlice), msg_ptr ↦ M ∗
        M ↦* ofU8 (pre ++ singleFields tx.body n ht) ∗ ownSliceCap w8 M (DFrac.own 1))
      with [msg HM HMc tx index] as ⟨%M8, msg, HM, HMc⟩
    · have hso' : n < tx.body.outputs.val.length := hso (by rw [hsingle, decide_eq_true Hif])
      have hno : n < gouts.length := by rw [hol]; exact hso'
      have hidxo : sint.Z index < sint.Z tv.Outputs'.len := by rw [← houtl]; omega
      rw [ite_eq_left ⟨hpos, hidxo⟩]
      wp_apply wp_load_slice_index tv.Outputs' (sint.Z index) gouts DFrac.discard gouts[n]
        hpos $$ [] as -
      · isplitr
        · iexact Hgouts
        ipureintro; rw [hidx']; exact List.getElem?_eq_getElem hno
      try wp_auto
      have hzo : (gouts.zip tx.body.outputs.val)[n]? =
          some (gouts[n], tx.body.outputs.val[n]) := by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hno, List.getElem?_eq_getElem hso'⟩
      ihave #Hor := BigSepL.bigSepL_lookup (Φ := fun _ p => TxOutRep (GF := GF) p.1 p.2) hzo
        $$ Hgos
      ihave Hnil6 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
      ihave Hnc6 := ownSliceCap_nil (V := w8) (GF := GF)
      wp_apply (wpAppendTxOut slice.nil [] gouts[n] tx.body.outputs.val[n]) $$ [Hnil6 Hnc6]
        as %o6 ⟨Ho6, -⟩
      · iframe
        isplitr; · iexact Hnil6
        isplitr; · iexact Hnc6
        iexact Hor
      try wp_auto
      wp_apply (Sum o6 _ (DFrac.own 1)) $$ [Ho6] as -
      · iexact Ho6
      try wp_auto
      rw [slice_arrayIndexRef_zero32, List.nil_append, toU8_ofU8]
      ihave Hsf := slice_array (GF := GF) _ 32
        (array.mk 32 (ofU8 (BtcLean.Sha256.sha256
          (BtcLean.Serialize.Codec.encode tx.body.outputs.val[n]))))
        (by simp [BtcLean.Sha256.sha256_length]) $$ h
      wp_apply (wp_slice_append (V := w8) (t := go.byte) M4 _ _ _ (DFrac.own 1))
        $$ [HM HMc Hsf] as %m9 ⟨Hm9, Hmc9, -⟩
      · iframe
      try wp_auto
      wp_join_done
      iexists m9
      have hsf : singleFields tx.body n ht =
          BtcLean.Sha256.sha256 (BtcLean.Serialize.Codec.encode tx.body.outputs.val[n]) := by
        rw [singleFields, hsingle, decide_eq_true Hif]
        simp [BtcLean.Script.Sighash.Taproot.shaSingleOutput, List.getElem?_eq_getElem hso']
      rw [hsf, ← ofU8_append]
      iframe
    · iexists M4
      have hsf : singleFields tx.body n ht = [] := by
        rw [singleFields, hsingle, decide_eq_false Hif]; rfl
      rw [hsf, List.append_nil]
      iframe
    rw [slice_arrayIndexRef_zero32]
    ihave Hlf := slice_array (GF := GF) _ 32 (array.mk 32 (ofU8 leaf.1))
      (by simp [leaf.2]) $$ leafHash
    wp_apply (wp_slice_append (V := w8) (t := go.byte) M8 _ _ _ (DFrac.own 1))
      $$ [HM HMc Hlf] as %m10 ⟨Hm10, Hmc10, -⟩
    · iframe
    try wp_auto
    wp_apply wp_slice_literal (V := w8) [_]
    isplitr
    · ipureintro; rfl
    iintro %lit4 ⟨Hlit4, -⟩
    wp_auto
    rw [show [W8 0] = ofU8 [0x00] from rfl]
    wp_apply (wp_slice_append (V := w8) (t := go.byte) m10 _ _ _ (DFrac.own 1))
      $$ [Hm10 Hmc10 Hlit4] as %m11 ⟨Hm11, Hmc11, -⟩
    · iframe
    try wp_auto
    wp_apply (wpAppendU32 m11 _ _) $$ [Hm11 Hmc11] as %m12 ⟨Hm12, Hmc12⟩
    · iframe
    try wp_auto
    set full : List UInt8 := [0x00, ht] ++ BtcLean.Serialize.Codec.encode tx.body.version ++
        BtcLean.Serialize.Codec.encode tx.body.lockTime ++ acpFields tx.body outs ht ++
        outFields tx.body ht ++ [0x02] ++
        inFields n (tx.body.inputs.val[n].prevout, tx.body.inputs.val[n].sequence)
          (outs[n]'hnin') ht ++ singleFields tx.body n ht ++ leaf.1 ++ [0x00] ++
        BtcLean.Serialize.Codec.encode (0xffffffff : UInt32) with hfull
    have hm : ofU8 (pre ++ singleFields tx.body n ht) ++
        (array.mk 32 (ofU8 leaf.1) : GoArray w8 32).arr ++ ofU8 [0] ++
        ofU8 (BtcLean.Serialize.Codec.encode (UInt32.ofBitVec (W32 4294967295))) =
        ofU8 full := by
      simp only [hfull, hpre, hbase, ofU8_append]; rfl
    rw [hm]
    have hfl : (ofU8 full).length + 64 < 2 ^ 63 := by
      have h1 := layout_length tx.body outs n
        (tx.body.inputs.val[n].prevout, tx.body.inputs.val[n].sequence) (outs[n]'hnin') ht leaf
      have h2 := hsmall _ (List.getElem_mem hnin')
      rw [length_ofU8, hfull]; omega
    have hT := wpTxTaggedHash Sum "TapSighash" m12 (ofU8 full) (DFrac.own 1) hfl
    rw [tapSighashTag] at hT
    wp_apply hT $$ [Hm12] as -
    · iexact Hm12
    try wp_auto
    iapply HΦ
    ipureintro
    rw [hidx', sigHashPreimage_some leaf hv hlen hnin hso, preimage_layout]
    simp only [SigHashOut, toU8_ofU8]
    exact ⟨trivial, rfl⟩
