import PqGoose.Base
import BtcLean.Crypto.Secp256k1.TaggedHash
/-!
  # `pqscript.taggedHash` is BIP 340's tagged hash

  Checked claims:

  * `wpTaggedHash`: given read access to a slice holding `msg`, the
    translated `taggedHash` returns btclean's `taggedHash` of the tag and
    the message.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqscript.Assumptions]

theorem wpTaggedHash (Sum : Sum256Contract GF) (tag : String) (smsg : GoSlice) (msg : List w8)
    (dq : DFrac) (small : msg.length + 64 < 2 ^ 63) :
    {{ (smsg ↦*{dq} msg : IProp GF) }}
      (App (App (Val #(functions pqscript.taggedHash [])) (Val #(ofU8 tag.toUTF8.toList)))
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

end

end PqGoose
end Perennial
