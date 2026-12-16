import PqGoose.Tx.Join
import Perennial.Proof.bytes.Link
import PqGoose.Tx.SigHash
import PqGoose.Script.Proof
import PqGoose.Tx.WitnessPure
/-!
  # pqtx's `LeafWitness` against PqChain's `leafWitness`
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

/-- btclean's `checkLockTime` for an input index in range, as Go computes
it: the same kind of lock, not past the transaction's, and a non-final
input. -/
theorem checkLockTime_go (ctx : BtcLean.Script.SpendContext)
    (hidx : ctx.index < ctx.tx.body.inputs.1.length) (n : Nat) :
    ctx.checkLockTime (n : Int) =
      (decide (decide (ctx.tx.body.lockTime.toNat < 500000000) = decide (n < 500000000)) &&
        decide (n ≤ ctx.tx.body.lockTime.toNat) &&
        !decide (ctx.tx.body.inputs.1[ctx.index].sequence = 0xffffffff)) := by
  simp only [BtcLean.Script.SpendContext.checkLockTime, BtcLean.Script.SpendContext.input,
    List.getElem?_eq_getElem hidx, BtcLean.Script.SpendContext.lockTimeThreshold]
  by_cases h1 : ctx.tx.body.lockTime.toNat < 500000000 <;>
    by_cases h2 : n < 500000000 <;>
    simp [h1, h2, bne, Bool.beq_eq_decide_eq]
  simp [Nat.le_of_not_lt h1, Nat.le_of_not_lt h2]

/-- btclean's `checkSequence` for an input index in range, as Go computes
it on the masked values. -/
theorem checkSequence_go (ctx : BtcLean.Script.SpendContext)
    (hidx : ctx.index < ctx.tx.body.inputs.1.length) (m : Nat) :
    ctx.checkSequence (m : Int) =
      (decide (2 ≤ ctx.tx.body.version.toNat) &&
        decide (ctx.tx.body.inputs.1[ctx.index].sequence.toNat &&& 2 ^ 31 = 0) &&
        decide (decide (ctx.tx.body.inputs.1[ctx.index].sequence.toNat &&& 0x40ffff < 0x400000) =
          decide (m &&& 0x40ffff < 0x400000)) &&
        decide (m &&& 0x40ffff ≤ ctx.tx.body.inputs.1[ctx.index].sequence.toNat &&& 0x40ffff)) := by
  unfold BtcLean.Script.SpendContext.checkSequence
  rw [BtcLean.Script.SpendContext.input, List.getElem?_eq_getElem hidx]
  dsimp only
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  simp only [BtcLean.Script.SpendContext.sequenceLockTimeMask,
    BtcLean.Script.SpendContext.sequenceLockTimeTypeFlag, Int.toNat_natCast, Nat.and_two_pow,
    UInt32.le_iff_toNat_le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_decide]
  generalize ctx.tx.body.inputs.1[ctx.index].sequence.toNat = s
  generalize s &&& 4259839 = a
  generalize m &&& 4259839 = b
  generalize ctx.tx.body.version.toNat = v
  cases s.testBit 31 <;>
    by_cases ha : a < 4194304 <;> by_cases hb : b < 4194304 <;> by_cases hv : 2 ≤ v <;>
    simp [ha, hb, hv] <;> omega

/-- A masked 32-bit word, as an integer. -/
theorem witUZ_and (x : w32) (c : Nat) (hc : c < 2 ^ 32) :
    uint.Z (x &&& W32 (c : Int)) = ((x.toNat &&& c : Nat) : Int) := by
  show ((x &&& W32 (c : Int)).toNat : Int) = _
  rw [BitVec.toNat_and]
  congr 2
  show (BitVec.ofInt 32 (c : Int)).toNat = c
  rw [BitVec.toNat_ofInt]
  omega

/-- A secret that fails the test extends a prefix with no match. -/
theorem witFind_take_succ {p : List UInt8 → Bool} {l : List (List UInt8)} {k : Nat}
    (hk : k < l.length) (h : (l.take k).find? p = none) (hp : p l[k] = false) :
    (l.take (k + 1)).find? p = none := by
  rw [List.take_succ_eq_append_getElem hk, List.find?_append, h]
  simp [hp]

/-- The first secret that passes is what `find?` returns. -/
theorem witFind_hit {p : List UInt8 → Bool} {l : List (List UInt8)} {k : Nat}
    (hk : k < l.length) (h : (l.take k).find? p = none) (hp : p l[k] = true) :
    l.find? p = some l[k] := by
  conv => lhs; rw [← List.take_append_drop k l]
  rw [List.find?_append, h, Option.none_or, List.drop_eq_getElem_cons hk, List.find?_cons, hp]

/-- Two byte arrays built from Lean bytes are equal when the bytes are. -/
theorem witArr_eq_iff (a b : List UInt8) :
    (array.mk 32 (ofU8 a) : GoArray w8 32) = array.mk 32 (ofU8 b) ↔ a = b := by
  constructor
  · intro h
    have h' : ofU8 a = ofU8 b := congrArg (fun x : GoArray w8 32 => x.arr) h
    rw [← toU8_ofU8 a, ← toU8_ofU8 b, h']
  · rintro rfl; rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions] [encoding.binary.Assumptions] [pqscript.Assumptions]
variable [bytes.Assumptions]

/-- `checkLockTime(ctx, n)` is btclean's `checkLockTime` of the spend, for
an input index in range. -/
theorem wpCheckLockTime (cv : pqtx.SpendContext) (ctx : BtcLean.Script.SpendContext)
    (hidx : ctx.index < ctx.tx.body.inputs.1.length) (n : w32) :
    {{ (SpendCtxRep cv ctx : IProp GF) }}
      (App (App (Val #(functions pqtx.checkLockTime [])) (Val #cv)) (Val #n))
    {{ RET #(ctx.checkLockTime (n.toNat : Int)); True }} := by
  wp_start as #Hc
  iunfold SpendCtxRep at Hc
  icases Hc with ⟨-, %hix, %tv, #Htp, #Hbody⟩
  iunfold TxBodyRep at Hbody
  icases Hbody with ⟨%hvl, ⟨%gins, #Hgins, %hgl, #Hgis⟩, -⟩
  ihave %Hil := ownSlice_len $$ Hgins
  icases (pqtx.Tx.Tx_access_load_Inputs (GF := GF) cv.Tx' tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hin, -⟩
  icases (pqtx.Tx.Tx_access_load_LockTime (GF := GF) cv.Tx' tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hlt, -⟩
  wp_auto
  have hk : ctx.index < gins.length := by omega
  have hz : (gins.zip ctx.tx.body.inputs.1)[ctx.index]? =
      some (gins[ctx.index], ctx.tx.body.inputs.1[ctx.index]) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hidx⟩
  ihave %hr := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(⌜TxInRep p.1 p.2⌝)) hz $$ Hgis
  obtain ⟨-, -, hseq⟩ := hr
  have hix' : 0 ≤ sint.Z cv.Index' := by omega
  have hlen : (gins.length : Int) = sint.Z tv.Inputs'.len := by
    rw [Hil.1]; exact Int.toNat_of_nonneg Hil.2
  have hlook : gins[(sint.Z cv.Index').toNat]? = some gins[ctx.index] := by
    rw [hix]; exact List.getElem?_eq_getElem hk
  have hlt : uint.Z tv.LockTime' = ctx.tx.body.lockTime.toNat := by
    rw [hvl.2]; rfl
  have hc := checkLockTime_go ctx hidx n.toNat
  have hnz : uint.Z n = n.toNat := rfl
  have h5 : uint.Z (W32 500000000) = 500000000 := rfl
  have e1 : decide (uint.Z tv.LockTime' < uint.Z (W32 500000000)) =
      decide (ctx.tx.body.lockTime.toNat < 500000000) := by
    rw [hlt, h5]; exact decide_eq_decide.mpr (by omega)
  have e2 : decide (uint.Z n < uint.Z (W32 500000000)) = decide (n.toNat < 500000000) := by
    rw [hnz, h5]; exact decide_eq_decide.mpr (by omega)
  have e3 : (uint.Z n ≤ uint.Z tv.LockTime') ↔ n.toNat ≤ ctx.tx.body.lockTime.toNat := by
    rw [hlt, hnz]; omega
  wp_if_destruct
  · rw [e1, e2] at Hif
    have hk1 := Hif
    wp_if_destruct
    · rw [ite_eq_left ⟨hix', by omega⟩]
      icases ownSlice_elem_acc (sint.Z cv.Index') gins[ctx.index] tv.Inputs' DFrac.discard gins
        hix' hlook $$ Hgins with ⟨#Hel, -⟩
      icases (pqtx.TxIn.TxIn_access_load_Sequence (GF := GF) _ gins[ctx.index]
        DFrac.discard).access_strict $$ Hel with ⟨#Hsq, -⟩
      wp_auto
      have hs : decide (gins[ctx.index].Sequence' = W32 4294967295) =
          decide (ctx.tx.body.inputs.1[ctx.index].sequence = 0xffffffff) := by
        rw [hseq]
        by_cases h : ctx.tx.body.inputs.1[ctx.index].sequence = 0xffffffff
        · simp only [h]; rfl
        · have h' : ¬ ctx.tx.body.inputs.1[ctx.index].sequence.toBitVec = 4294967295#32 :=
            fun e => h (UInt32.toBitVec_inj.mp e)
          simp only [h, decide_false]
          exact decide_eq_false h'
      rw [e3] at Hif
      rw [hs, ← show ctx.checkLockTime (n.toNat : Int) = !decide
          (ctx.tx.body.inputs.1[ctx.index].sequence = 0xffffffff) by
        rw [hc, hk1]; simp [Hif]]
      iapply HΦ; itrivial
    · rw [e3] at Hif
      rw [show (false : Bool) = ctx.checkLockTime (n.toNat : Int) by
        rw [hc]; simp [Hif]]
      iapply HΦ; itrivial
  · rw [e1, e2] at Hif
    rw [show (false : Bool) = ctx.checkLockTime (n.toNat : Int) by
      rw [hc]; simp only [Hif, decide_false, Bool.false_and]]
    iapply HΦ; itrivial

/-- `checkSequence(ctx, n)` is btclean's `checkSequence` of the spend, for
an input index in range. -/
theorem wpCheckSequence (cv : pqtx.SpendContext) (ctx : BtcLean.Script.SpendContext)
    (hidx : ctx.index < ctx.tx.body.inputs.1.length) (n : w32) :
    {{ (SpendCtxRep cv ctx : IProp GF) }}
      (App (App (Val #(functions pqtx.checkSequence [])) (Val #cv)) (Val #n))
    {{ RET #(ctx.checkSequence (n.toNat : Int)); True }} := by
  wp_start as #Hc
  iunfold SpendCtxRep at Hc
  icases Hc with ⟨-, %hix, %tv, #Htp, #Hbody⟩
  iunfold TxBodyRep at Hbody
  icases Hbody with ⟨%hvl, ⟨%gins, #Hgins, %hgl, #Hgis⟩, -⟩
  ihave %Hil := ownSlice_len $$ Hgins
  icases (pqtx.Tx.Tx_access_load_Inputs (GF := GF) cv.Tx' tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hin, -⟩
  icases (pqtx.Tx.Tx_access_load_Version (GF := GF) cv.Tx' tv DFrac.discard).access_strict
    $$ Htp with ⟨#Hver, -⟩
  have hk : ctx.index < gins.length := by omega
  have hz : (gins.zip ctx.tx.body.inputs.1)[ctx.index]? =
      some (gins[ctx.index], ctx.tx.body.inputs.1[ctx.index]) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hidx⟩
  ihave %hr := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(⌜TxInRep p.1 p.2⌝)) hz $$ Hgis
  obtain ⟨-, -, hseq⟩ := hr
  have hix' : 0 ≤ sint.Z cv.Index' := by omega
  have hlen : (gins.length : Int) = sint.Z tv.Inputs'.len := by
    rw [Hil.1]; exact Int.toNat_of_nonneg Hil.2
  have hlook : gins[(sint.Z cv.Index').toNat]? = some gins[ctx.index] := by
    rw [hix]; exact List.getElem?_eq_getElem hk
  icases ownSlice_elem_acc (sint.Z cv.Index') gins[ctx.index] tv.Inputs' DFrac.discard gins
    hix' hlook $$ Hgins with ⟨#Hel, -⟩
  icases (pqtx.TxIn.TxIn_access_load_Sequence (GF := GF) _ gins[ctx.index]
    DFrac.discard).access_strict $$ Hel with ⟨#Hsq, -⟩
  wp_auto
  rw [ite_eq_left ⟨hix', by omega⟩]
  wp_auto
  simp only [pqtx.sequenceDisable, pqtx.sequenceTypeFlag]
  have hc := checkSequence_go ctx hidx n.toNat
  have hs : gins[ctx.index].Sequence'.toNat = ctx.tx.body.inputs.1[ctx.index].sequence.toNat := by
    rw [hseq]; rfl
  have hver : uint.Z tv.Version' = ctx.tx.body.version.toNat := by rw [hvl.1]; rfl
  have a1 : uint.Z (gins[ctx.index].Sequence' &&& W32 4259839) =
      ((gins[ctx.index].Sequence'.toNat &&& 4259839 : Nat) : Int) :=
    witUZ_and gins[ctx.index].Sequence' 4259839 (by norm_num)
  have a2 : uint.Z (n &&& W32 4259839) = ((n.toNat &&& 4259839 : Nat) : Int) :=
    witUZ_and n 4259839 (by norm_num)
  have a3 : (gins[ctx.index].Sequence' &&& W32 2147483648 = W32 0) ↔
      ctx.tx.body.inputs.1[ctx.index].sequence.toNat &&& 2 ^ 31 = 0 := by
    rw [← hs, ← BitVec.toNat_inj, BitVec.toNat_and]; rfl
  have a4 : uint.Z (W32 4194304) = 4194304 := rfl
  have a5 : uint.Z (W32 2) = 2 := rfl
  wp_if_destruct
  · rw [a5, hver] at Hif
    have h1 : 2 ≤ ctx.tx.body.version.toNat := by omega
    wp_if_destruct
    · have h2 := a3.mp Hif
      wp_if_destruct
      · rw [a1, a2, a4, hs] at Hif
        have h3 := decide_eq_decide.mp Hif
        rw [a1, a2, hs, show decide (((n.toNat &&& 4259839 : Nat) : Int) ≤
            ((ctx.tx.body.inputs.1[ctx.index].sequence.toNat &&& 4259839 : Nat) : Int)) =
            ctx.checkSequence (n.toNat : Int) by
          rw [hc, Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, decide_eq_decide]
          omega]
        iapply HΦ; itrivial
      · rw [a1, a2, a4, hs] at Hif
        have h3 : ¬ (((ctx.tx.body.inputs.1[ctx.index].sequence.toNat &&& 4259839 : Nat) : Int) <
            4194304 ↔ ((n.toNat &&& 4259839 : Nat) : Int) < 4194304) :=
          fun h => Hif (decide_eq_decide.mpr h)
        rw [show (false : Bool) = ctx.checkSequence (n.toNat : Int) by
          rw [hc, Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, decide_eq_decide, Bool.false_eq_true,
            false_iff]
          omega]
        iapply HΦ; itrivial
    · have h2 : ¬ ctx.tx.body.inputs.1[ctx.index].sequence.toNat &&& 2 ^ 31 = 0 :=
        fun h => Hif (a3.mpr h)
      rw [show (false : Bool) = ctx.checkSequence (n.toNat : Int) by
        rw [hc, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_iff]
        exact fun h => h2 h.1.1.2]
      iapply HΦ; itrivial
  · rw [a5, hver] at Hif
    have h1 : ¬ 2 ≤ ctx.tx.body.version.toNat := by omega
    rw [show (false : Bool) = ctx.checkSequence (n.toNat : Int) by
      rw [hc, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_iff]
      exact fun h => h1 h.1.1.1]
    iapply HΦ; itrivial

/-- Go's `==` on two `[32]byte` values is their equality. Perennial's Go
semantics gives no rule for comparing arrays (`equals_array` only says
that an array of a comparable type is comparable), so this is stated as a
contract, in the form Perennial uses for the types it does cover. -/
abbrev ArrayEq32Contract : Prop :=
  go.IsStrictlyComparable (go.ArrayType 32 go.byte) (GoArray w8 32)

/-- A Go slice of secrets holds a Lean list of preimages, read-only. -/
noncomputable def PreRep (sv : GoSlice) (pre : List (List UInt8)) : IProp GF :=
  iprop(∃ gs : List GoSlice, sv ↦*□ gs ∗ ⌜gs.length = pre.length⌝ ∗
    [∗list] p ∈ gs.zip pre, p.1 ↦*□ ofU8 p.2)

instance PreRep_persistent (sv : GoSlice) (pre : List (List UInt8)) :
    Persistent (PreRep (GF := GF) sv pre) := by
  unfold PreRep; infer_instance

/-- The test `findPreimage` applies to a secret. -/
def witPreTest (d : List UInt8) (sized : Bool) (x : List UInt8) : Bool :=
  (if sized then x.length == 32 else true) && BtcLean.Sha256.sha256 x == d

/-- What `findPreimage` returns against the first secret that passes. -/
noncomputable def PreOut (pre : List (List UInt8)) (d : List UInt8) (sized : Bool)
    (s : GoSlice) (ok : Bool) : IProp GF :=
  match pre.find? (witPreTest d sized) with
  | some x => iprop(⌜ok = true⌝ ∗ s ↦*□ ofU8 x)
  | none => iprop(⌜ok = false⌝)

/-- `findPreimage(m, digest, sized)` returns the first secret whose SHA-256
is the digest, of 32 bytes when `sized` is set. -/
theorem wpFindPreimage (Sum : Sum256Contract (GF := GF)) (hEq : ArrayEq32Contract (GF := GF)) (mv : pqtx.Material)
    (pre : List (List UInt8)) (d : List UInt8) (hd : d.length = 32) (sized : Bool) :
    {{ (PreRep mv.Preimages' pre : IProp GF) }}
      (App (App (App (Val #(functions pqtx.findPreimage [])) (Val #mv))
        (Val #(array.mk 32 (ofU8 d) : GoArray w8 32))) (Val #sized))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok); PreOut pre d sized s ok }} := by
  haveI : go.IsStrictlyComparable (go.ArrayType 32 go.byte) (GoArray w8 32) := hEq
  wp_start as #Hp
  iunfold PreRep at Hp
  icases Hp with ⟨%gs, #Hgs, %hgl, #Hgis⟩
  ihave %Hil := ownSlice_len $$ Hgs
  wp_auto
  ihave IH : iprop(∃ (iv : w64) (xv : GoSlice),
      "i" ∷ i_ptr ↦ iv ∗ "x" ∷ x_ptr ↦ xv ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z mv.Preimages'.len⌝ ∗
      "%Hn" ∷ ⌜(pre.take (sint.Z iv).toNat).find? (witPreTest d sized) = none⌝) $$ [i x]
  · iexists _, _
    iframe
    ipureintro
    exact ⟨⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩, by simp⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z mv.Preimages'.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < gs.length := by rw [Hil.1]; word
    have hj' : (sint.Z iv).toNat < pre.length := by rw [← hgl]; exact hj
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index mv.Preimages' (sint.Z iv) gs DFrac.discard gs[(sint.Z iv).toNat]
      Hi.1 $$ [] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact List.getElem?_eq_getElem hj
    set k := (sint.Z iv).toNat with hk
    have hz : (gs.zip pre)[k]? = some (gs[k], pre[k]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
    ihave #Hx := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(p.1 ↦*□ ofU8 p.2)) hz $$ Hgis
    ihave %Hxl := ownSlice_len $$ Hx
    have hnext : (sint.Z (iv + W64 1)).toNat = k + 1 := by word
    have htake : pre.take (k + 1) = pre.take k ++ [pre[k]] := List.take_succ_eq_append_getElem hj'
    wp_if_destruct
    · wp_apply (Sum gs[k] (ofU8 pre[k]) DFrac.discard) $$ [] as -
      · iexact Hx
      wp_if_destruct
      · have hp : witPreTest d false pre[k] = true := by
          rw [witArr_eq_iff, toU8_ofU8] at Hif
          simp [witPreTest, Hif]
        wp_for_post
        iapply HΦ
        unfold PreOut
        rw [witFind_hit hj' Hn hp]
        iframe
        isplitr
        · ipureintro; rfl
        iexact Hx
      · have hp : witPreTest d false pre[k] = false := by
          rw [witArr_eq_iff, toU8_ofU8] at Hif
          simp [witPreTest, Hif]
        wp_for_post
        iframe
        iexists (iv + W64 1), _
        iframe
        ipureintro
        refine ⟨⟨by word, by word⟩, ?_⟩
        rw [hnext]
        exact witFind_take_succ hj' Hn hp
    · have hlen : gs[k].len = W64 32 ↔ pre[k].length = 32 := by
        simp only [length_ofU8] at Hxl
        constructor
        · intro h; rw [Hxl.1, h]; rfl
        · intro h; rw [h] at Hxl; word
      wp_if_destruct
      · have hl32 : pre[k].length = 32 := hlen.mp Hif
        wp_apply (Sum gs[k] (ofU8 pre[k]) DFrac.discard) $$ [] as -
        · iexact Hx
        wp_if_destruct
        · have hp : witPreTest d true pre[k] = true := by
            rw [witArr_eq_iff, toU8_ofU8] at Hif
            simp [witPreTest, Hif, hl32]
          wp_for_post
          iapply HΦ
          unfold PreOut
          rw [witFind_hit hj' Hn hp]
          iframe
          isplitr
          · ipureintro; rfl
          iexact Hx
        · have hp : witPreTest d true pre[k] = false := by
            rw [witArr_eq_iff, toU8_ofU8] at Hif
            simp [witPreTest, Hif]
          wp_for_post
          iframe
          iexists (iv + W64 1), _
          iframe
          ipureintro
          refine ⟨⟨by word, by word⟩, ?_⟩
          rw [hnext]
          exact witFind_take_succ hj' Hn hp
      · have hp : witPreTest d true pre[k] = false := by
          have : ¬ pre[k].length = 32 := fun h => Hif (hlen.mpr h)
          simp [witPreTest, this]
        wp_for_post
        iframe
        iexists (iv + W64 1), _
        iframe
        ipureintro
        refine ⟨⟨by word, by word⟩, ?_⟩
        rw [hnext]
        exact witFind_take_succ hj' Hn hp
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    have hend : (sint.Z iv).toNat = pre.length := by rw [← hgl, Hil.1]; word
    rw [hend, List.take_length] at Hn
    wp_auto
    iapply HΦ
    unfold PreOut
    rw [Hn]
    ipureintro; rfl

/-- What a signing oracle returns against the Lean oracle's answer. -/
noncomputable def SignOut (o : Option (List UInt8)) (s : GoSlice) (ok : Bool) : IProp GF :=
  match o with
  | some sig => iprop(⌜ok = true⌝ ∗ s ↦*□ ofU8 sig)
  | none => iprop(⌜ok = false⌝)

variable (GF) in
/-- A Go `Signer` holds a Lean keyring, given the persistent resource `Rs`:
it is a non-nil interface value whose `HashType` returns the keyring's hash
type for a key and whose `SignP521` and `SignShrincs` return what the
keyring's oracles return on the key and the signature hash. This is a
hypothesis about the signer the caller supplies. -/
def SignerSpec (Rs : IProp GF) (sv : GoInterface) (ring : _root_.PqChain.Tx.Keyring) : Prop :=
  ∃ ii : GoInterfaceOk, sv = interface.ok ii ∧
    (∀ (ks : GoSlice) (kbs : List UInt8),
      {{ (□ Rs ∗ ks ↦*□ ofU8 kbs : IProp GF) }}
        (App (Val #(methods ii.ty go!"HashType" ii.v)) (Val #ks))
      {{ RET #((ring.hashType kbs).toBitVec); True }}) ∧
    (∀ (ks : GoSlice) (kbs h : List UInt8),
      {{ (□ Rs ∗ ks ↦*□ ofU8 kbs : IProp GF) }}
        (App (App (Val #(methods ii.ty go!"SignP521" ii.v)) (Val #ks))
          (Val #(array.mk 32 (ofU8 h) : GoArray w8 32)))
      {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok); SignOut (ring.signers.p521 kbs h) s ok }}) ∧
    (∀ (ks : GoSlice) (kbs h : List UInt8),
      {{ (□ Rs ∗ ks ↦*□ ofU8 kbs : IProp GF) }}
        (App (App (Val #(methods ii.ty go!"SignShrincs" ii.v)) (Val #ks))
          (Val #(array.mk 32 (ofU8 h) : GoArray w8 32)))
      {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok);
          SignOut (ring.signers.shrincs kbs h) s ok }})

/-- What `sigItem` returns against `Keyring.item`: the item, or an error
when there is none or it is empty. -/
noncomputable def SigOut (o : Option (List UInt8)) (s : GoSlice) (err : GoInterface) :
    IProp GF :=
  match o with
  | some sig => if sig = [] then iprop(⌜err ≠ interface.nil⌝)
    else iprop(⌜err = interface.nil⌝ ∗ s ↦*□ ofU8 sig)
  | none => iprop(⌜err ≠ interface.nil⌝)

set_option hygiene false in
/-- The error return of `sigItem`: the arguments of `fmt.Errorf`, its
call, and the postcondition left to prove of the error it returns. -/
macro "wit_sig_err" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := GoInterface) [_, _]
  isplitr
  · ipureintro; rfl
  iintro %args ⟨Hargs, -⟩
  try wp_auto
  wp_apply (Errorf _ _ _ _) $$ [Hargs] as %e %He0
  · iexact Hargs
  try wp_auto
  iapply HΦ))

/-- `sigItem(r, ctx, leaf, key, m)` returns `Keyring.item` of the leaf and
key, or an error when the keyring gives no item or an empty one, for a
signer that holds the keyring and a spend whose spent scripts are under
2^62 bytes. -/
theorem wpSigItem (Sum : Sum256Contract GF) (Errorf : ErrorfContract GF)
    (rv : pqscript.Rule) (rule : BtcLean.Script.Pq.Rule) (hr : RuleRep rv rule)
    (cv : pqtx.SpendContext) (ctx : BtcLean.Script.SpendContext)
    (hsmall : ∀ o ∈ ctx.spentOutputs, o.scriptPubKey.code.1.length < 2 ^ 62)
    (lv : pqscript.Leaf) (l : LeanScript.Pq.Leaf) (gs : List pqscript.Req)
    (rs : List _root_.PqGoose.Script.Req) (hk : lv.Kind' = kindByte l.kind)
    (hs : _root_.PqGoose.Script.leafScript rs = l.script) (hsl : l.script.length < 2 ^ 62)
    (ks : GoSlice) (kbs : List UInt8) (mv : pqtx.Material) (Rs : IProp GF)
    (ring : _root_.PqChain.Tx.Keyring) (hsig : SignerSpec GF Rs mv.Signer' ring)
    (eSig eU : GoInterface) (heSig : eSig ≠ interface.nil) :
    {{ (□ Rs ∗ SpendCtxRep cv ctx ∗ lv.Reqs' ↦*□ gs ∗ ReqsRep gs rs ∗ ks ↦*□ ofU8 kbs ∗
        globalAddr pqtx.ErrSigHash ↦□ eSig ∗ globalAddr pqtx.ErrUnsatisfied ↦□ eU ∗
        isPkgInit pkg_id.fmt ∗ isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary :
        IProp GF) }}
      (App (App (App (App (App (Val #(functions pqtx.sigItem [])) (Val #rv)) (Val #cv))
        (Val #lv)) (Val #ks)) (Val #mv))
    {{ (s : GoSlice) (err : GoInterface), RET (PairV #s #err);
        SigOut (ring.item rule ctx l kbs) s err }} := by
  obtain ⟨ii, hii, hHT, hP, hS⟩ := hsig
  wp_start as ⟨#HR, #Hc, #Hgs, #Hrs, #Hks, #HeS, #HeU, #Hfmt, #Hbytes, #Hbin⟩
  wp_auto
  rw [hii]
  wp_auto
  wp_apply (hHT ks kbs)
  · isplitr
    · iexact HR
    iexact Hks
  try wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpLeafVersion rv _)
  try wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpLeafScript lv DFrac.discard gs rs) as %out ⟨Hout, -, -⟩
  · isplitr
    · iexact Hgs
    iexact Hrs
  try wp_auto
  wp_apply (wpTapLeafHash Sum out (ofU8 (_root_.PqGoose.Script.leafScript rs))
    (DFrac.own 1) _ (by rw [hs]; simpa using hsl)) $$ [Hout] as Hout
  · iexact Hout
  try wp_auto
  iunfold SpendCtxRep at Hc
  icases Hc with ⟨#Hsp, %hix, %tv, #Htp, #Hbody⟩
  rw [show BtcLean.Script.Taproot.tapLeafHash (UInt8.ofBitVec (leafVersion rv lv.Kind'))
      (toU8 (ofU8 (_root_.PqGoose.Script.leafScript rs))) =
      (BtcLean.Script.tapleafHash (UInt8.ofBitVec (leafVersion rv lv.Kind'))
        (toU8 (ofU8 (_root_.PqGoose.Script.leafScript rs)))).1 from rfl]
  wp_apply (wpSigHash Sum cv.Tx' tv ctx.tx cv.Spent' ctx.spentOutputs cv.Index'
    (ring.hashType kbs).toBitVec
    (BtcLean.Script.tapleafHash (UInt8.ofBitVec (leafVersion rv lv.Kind'))
      (toU8 (ofU8 (_root_.PqGoose.Script.leafScript rs)))) eSig hsmall) as %h %err %Hsh
  · isplitr
    · iexact HeS
    isplitr
    · iexact Htp
    isplitr
    · iexact Hbody
    isplitr
    · iunfold SpentRep; iexact Hsp
    iexact Hbin
  have hlv : UInt8.ofBitVec (leafVersion rv lv.Kind') = rule.leafVersion l.kind := by
    rw [hk]; exact leafVersion_kindByte rv rule hr l.kind
  have hitem : ring.item rule ctx l kbs =
      (sigHashPreimage ctx.tx ctx.spentOutputs (sint.Z cv.Index') (ring.hashType kbs)
        (BtcLean.Script.tapleafHash (UInt8.ofBitVec (leafVersion rv lv.Kind'))
          (toU8 (ofU8 (_root_.PqGoose.Script.leafScript rs))))).bind fun b =>
        match BtcLean.Script.Pq.keyScheme? l.kind kbs with
        | some .p521 =>
          (ring.signers.p521 kbs (BtcLean.Secp256k1.taggedHash "TapSighash" b)).map fun sig =>
            if ring.hashType kbs = 0 then sig else sig ++ [ring.hashType kbs]
        | some .shrincs => (ring.signers.shrincs kbs
            (BtcLean.Secp256k1.taggedHash "TapSighash" b)).map (· ++ [ring.hashType kbs])
        | none => none := by
    rw [hlv, toU8_ofU8, hs, hix]
    simp only [_root_.PqChain.Tx.Keyring.item, BtcLean.Script.Pq.sigMessage,
      BtcLean.Script.Sighash.taproot, sigHashPreimage, Int.natCast_nonneg, ↓reduceIte,
      Int.toNat_natCast, leafExt, Option.bind_map]
    rfl
  simp only [UInt8.ofBitVec_toBitVec] at Hsh
  cases hpre : sigHashPreimage ctx.tx ctx.spentOutputs (sint.Z cv.Index') (ring.hashType kbs)
      (BtcLean.Script.tapleafHash (UInt8.ofBitVec (leafVersion rv lv.Kind'))
        (toU8 (ofU8 (_root_.PqGoose.Script.leafScript rs)))) with
  | none =>
    rw [hpre] at Hsh
    simp only [SigHashOut] at Hsh
    subst Hsh
    cases err with
    | nil => exact absurd rfl heSig
    | ok ie =>
    wp_auto
    iapply HΦ
    rw [hitem, hpre]
    simp only [Option.bind_none, SigOut]
    ipureintro; exact heSig
  | some b =>
    rw [hpre] at Hsh
    obtain ⟨rfl, rfl⟩ := Hsh
    wp_auto
    ihave %Hkl := ownSlice_len $$ Hks
    rw [hitem, hpre]
    simp only [Option.bind_some]
    have hkl : (ks.len = W64 66) ↔ kbs.length = 66 := by
      simp only [length_ofU8] at Hkl
      constructor
      · intro h; rw [Hkl.1, h]; rfl
      · intro h; rw [h] at Hkl; word
    by_cases h66 : kbs.length = 66
    · rw [decide_eq_true (hkl.mpr h66)]
      have hks : BtcLean.Script.Pq.keyScheme? l.kind kbs = some .p521 := by
        simp [BtcLean.Script.Pq.keyScheme?, h66]
      rw [hks]
      wp_auto
      rw [hii]
      wp_auto
      wp_apply (hP ks kbs (BtcLean.Secp256k1.taggedHash "TapSighash" b)) as %sv %okv Hso
      · isplitr
        · iexact HR
        iexact Hks
      simp only
      cases hsg : ring.signers.p521 kbs (BtcLean.Secp256k1.taggedHash "TapSighash" b) with
      | none =>
        iunfold SignOut at Hso
        icases Hso with %hok
        subst hok
        wp_auto
        wit_sig_err
        simp only [Option.map_none, SigOut]
        ipureintro; exact He0
      | some sg =>
        iunfold SignOut at Hso
        icases Hso with ⟨%hok, #Hsv⟩
        subst hok
        ihave %Hsl := ownSlice_len $$ Hsv
        have hsl0 : (sv.len = W64 0) ↔ sg = [] := by
          simp only [length_ofU8] at Hsl
          constructor
          · intro h; rw [h] at Hsl; exact List.eq_nil_of_length_eq_zero (by rw [Hsl.1]; rfl)
          · intro h; rw [h] at Hsl; simp at Hsl; word
        simp only [Option.map_some, pqtx.SigHashDefault]
        wp_auto
        wp_if_destruct
        · have ht0 : ring.hashType kbs = 0 := UInt8.toBitVec_inj.mp Hif
          wp_if_destruct
          · have hsg0 := hsl0.mp Hif
            wit_sig_err
            simp only [ht0, ↓reduceIte, SigOut, hsg0]
            ipureintro; exact He0
          · have hsg0 : ¬ sg = [] := fun h => Hif (hsl0.mpr h)
            iapply HΦ
            simp only [ht0, ↓reduceIte, SigOut, hsg0]
            isplitr
            · ipureintro; trivial
            iexact Hsv
        · have ht0 : ¬ ring.hashType kbs = 0 := fun h => Hif (by rw [h]; rfl)
          wp_apply (bytes.wp_Clone sv DFrac.discard (ofU8 sg)) as %c ⟨-, Hc, Hcc⟩
          · iexact Hsv
          wp_apply wp_slice_literal (V := w8) [(ring.hashType kbs).toBitVec]
          isplitr
          · ipureintro; rfl
          iintro %lit ⟨Hlit, -⟩
          try wp_auto
          wp_apply (wp_slice_append (V := w8) (t := go.byte) c (ofU8 sg) _ _ (DFrac.own 1))
            $$ [Hc Hcc Hlit] as %s' ⟨Hs', -, -⟩
          · iframe
          ihave %Hl' := ownSlice_len $$ Hs'
          have hne : ¬ s'.len = W64 0 := by
            intro h
            rw [h, show sint.nat (W64 0) = 0 from rfl] at Hl'
            simp at Hl'
          imod ownSlice_persist $$ Hs' with #Hs'
          wp_auto
          rw [decide_eq_false hne]
          wp_auto
          iapply HΦ
          simp only [ht0, ↓reduceIte, SigOut, List.append_eq_nil_iff,
            List.cons_ne_nil, _root_.and_false]
          isplitr
          · ipureintro; trivial
          rw [ofU8_append, show ofU8 [ring.hashType kbs] = [(ring.hashType kbs).toBitVec] from rfl]
          iexact Hs'
    · rw [decide_eq_false (fun h => h66 (hkl.mp h))]
      wp_auto
      have hkl48 : (ks.len = W64 48) ↔ kbs.length = 48 := by
        simp only [length_ofU8] at Hkl
        constructor
        · intro h; rw [Hkl.1, h]; rfl
        · intro h; rw [h] at Hkl; word
      have hkind : lv.Kind' = W8 1 ↔ l.kind = .pqc := by
        rw [hk]; cases l.kind <;> simp [kindByte]
      wp_if_destruct
      · have h48 := hkl48.mp Hif
        wp_if_destruct
        · have hpq := hkind.mp (of_decide_eq_true Hif.symm)
          have hks : BtcLean.Script.Pq.keyScheme? l.kind kbs = some .shrincs := by
            simp [BtcLean.Script.Pq.keyScheme?, h48, hpq]
          rw [hks]
          rw [hii]
          wp_auto
          wp_apply (hS ks kbs (BtcLean.Secp256k1.taggedHash "TapSighash" b)) as %sv %okv Hso
          · isplitr
            · iexact HR
            iexact Hks
          simp only
          cases hsg : ring.signers.shrincs kbs (BtcLean.Secp256k1.taggedHash "TapSighash" b) with
          | none =>
            iunfold SignOut at Hso
            icases Hso with %hok
            subst hok
            wp_auto
            wit_sig_err
            simp only [Option.map_none, SigOut]
            ipureintro; exact He0
          | some sg =>
            iunfold SignOut at Hso
            icases Hso with ⟨%hok, #Hsv⟩
            subst hok
            simp only [Option.map_some]
            wp_auto
            wp_apply (bytes.wp_Clone sv DFrac.discard (ofU8 sg)) as %c ⟨-, Hc, Hcc⟩
            · iexact Hsv
            wp_apply wp_slice_literal (V := w8) [(ring.hashType kbs).toBitVec]
            isplitr
            · ipureintro; rfl
            iintro %lit ⟨Hlit, -⟩
            try wp_auto
            wp_apply (wp_slice_append (V := w8) (t := go.byte) c (ofU8 sg) _ _ (DFrac.own 1))
              $$ [Hc Hcc Hlit] as %s' ⟨Hs', -, -⟩
            · iframe
            ihave %Hl' := ownSlice_len $$ Hs'
            have hne : ¬ s'.len = W64 0 := by
              intro h
              rw [h, show sint.nat (W64 0) = 0 from rfl] at Hl'
              simp at Hl'
            imod ownSlice_persist $$ Hs' with #Hs'
            wp_auto
            rw [decide_eq_false hne]
            wp_auto
            iapply HΦ
            simp only [↓reduceIte, SigOut, List.append_eq_nil_iff,
              List.cons_ne_nil, _root_.and_false]
            isplitr
            · ipureintro; trivial
            rw [ofU8_append, show ofU8 [ring.hashType kbs] = [(ring.hashType kbs).toBitVec] from rfl]
            iexact Hs'
        · have hks : BtcLean.Script.Pq.keyScheme? l.kind kbs = none := by
            have : ¬ l.kind = .pqc := fun h => Hif (by rw [decide_eq_true (hkind.mpr h)])
            simp [BtcLean.Script.Pq.keyScheme?, h66, this]
          rw [hks]
          simp only [show zero_val Bool = false from rfl, Bool.not_false]
          wp_auto
          wit_sig_err
          simp only [SigOut]
          ipureintro; exact He0
      · have hks : BtcLean.Script.Pq.keyScheme? l.kind kbs = none := by
          have : ¬ kbs.length = 48 := fun h => Hif (hkl48.mpr h)
          simp [BtcLean.Script.Pq.keyScheme?, h66, this]
        rw [hks]
        simp only [show zero_val Bool = false from rfl, Bool.not_false]
        wp_auto
        wit_sig_err
        simp only [SigOut]
        ipureintro; exact He0

end

end PqGoose
end Perennial
