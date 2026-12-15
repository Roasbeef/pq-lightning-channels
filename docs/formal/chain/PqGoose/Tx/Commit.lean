import PqGoose.Tx.Join
/-!
  # pqtx's commitment methods

  The methods of `Commitment` that read only its numbers: `LockTime`,
  `Sequence`, `trimmed` and `AnchorValue`, against the definitions of
  `PqChain.Tx.Commitment`. A Go commitment is related to a Lean one field by
  field by `CommitNums`; its keys and trees are not read here.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [pqtx.Assumptions]

/-- A Go entry holds a Lean entry's amount. -/
def EntryAmt (g : pqtx.Entry) (e : _root_.PqChain.Tx.Entry) : Prop :=
  g.Amount' = e.amount.toBitVec

/-- A Go commitment holds a Lean commitment's amounts, dust limit and
obscured commitment number. -/
def CommitNums (g : pqtx.Commitment) (c : _root_.PqChain.Tx.Commitment) : Prop :=
  g.FundingValue' = c.fundingValue.toBitVec ∧ g.ToLocal' = c.toLocal.toBitVec ∧
    g.ToRemote' = c.toRemote.toBitVec ∧ g.DustLimit' = c.dustLimit.toBitVec ∧
    g.Obscured'.toNat = c.obscured

/-- `c.LockTime()` returns `Commitment.lockTime` (CT2). -/
theorem wpLockTime (cp : Loc) (g : pqtx.Commitment) (c : _root_.PqChain.Tx.Commitment)
    (hc : CommitNums g c) :
    {{ (□ typedPointsto cp g DFrac.discard : IProp GF) }}
      (App (Val (cp @!! go.GoType.PointerType pqtx.Commitment.ty @!! go!"LockTime")) (Val #()))
    {{ RET #(c.lockTime.toBitVec); True }} := by
  rw [method_unfold]
  wp_start as #Hc
  icases (pqtx.Commitment.Commitment_access_load_Obscured (GF := GF) cp g DFrac.discard).access_strict
    $$ Hc with ⟨#Ho, -⟩
  wp_auto
  obtain ⟨-, -, -, -, ho⟩ := hc
  have e : (W32 536870912 + W32 (uint.Z (g.Obscured' % W64 16777216))) =
      c.lockTime.toBitVec := by
    simp only [_root_.PqChain.Tx.Commitment.lockTime, ← ho]
    apply BitVec.eq_of_toNat_eq
    simp [UInt32.toBitVec_ofNat]
  rw [e]
  iapply HΦ
  itrivial

/-- `c.Sequence()` returns `Commitment.sequence` (CT2). -/
theorem wpSequence (cp : Loc) (g : pqtx.Commitment) (c : _root_.PqChain.Tx.Commitment)
    (hc : CommitNums g c) :
    {{ (□ typedPointsto cp g DFrac.discard : IProp GF) }}
      (App (Val (cp @!! go.GoType.PointerType pqtx.Commitment.ty @!! go!"Sequence")) (Val #()))
    {{ RET #(c.sequence.toBitVec); True }} := by
  rw [method_unfold]
  wp_start as #Hc
  icases (pqtx.Commitment.Commitment_access_load_Obscured (GF := GF) cp g DFrac.discard).access_strict
    $$ Hc with ⟨#Ho, -⟩
  wp_auto
  obtain ⟨-, -, -, -, ho⟩ := hc
  have e : (W32 2147483648 + W32 (uint.Z (g.Obscured' >>> W64 24 % W64 16777216))) =
      c.sequence.toBitVec := by
    simp only [_root_.PqChain.Tx.Commitment.sequence, ← ho]
    apply BitVec.eq_of_toNat_eq
    simp [UInt32.toBitVec_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [e]
  iapply HΦ
  itrivial

/-- `c.trimmed(e)` returns `Commitment.trimmed` (CT4). -/
theorem wpTrimmed (cp : Loc) (g : pqtx.Commitment) (c : _root_.PqChain.Tx.Commitment)
    (hc : CommitNums g c) (ge : pqtx.Entry) (e : _root_.PqChain.Tx.Entry) (he : EntryAmt ge e) :
    {{ (□ typedPointsto cp g DFrac.discard : IProp GF) }}
      (App (Val (cp @!! go.GoType.PointerType pqtx.Commitment.ty @!! go!"trimmed")) (Val #ge))
    {{ RET #(c.trimmed e); True }} := by
  rw [method_unfold]
  wp_start as #Hc
  icases (pqtx.Commitment.Commitment_access_load_DustLimit (GF := GF) cp g DFrac.discard).access_strict
    $$ Hc with ⟨#Hd, -⟩
  wp_auto
  have e : decide (uint.Z ge.Amount' < uint.Z g.DustLimit') = c.trimmed e := by
    unfold EntryAmt at he
    simp only [_root_.PqChain.Tx.Commitment.trimmed, he, hc.2.2.2.1, UInt64.lt_iff_toNat_lt]
    simp [uint.Z]
  rw [e]
  iapply HΦ
  itrivial

/-- The sum of the trimmed amounts of a list of entries. -/
def trimSum (c : _root_.PqChain.Tx.Commitment) (es : List _root_.PqChain.Tx.Entry) : Nat :=
  ((es.filter c.trimmed).map (·.amount.toNat)).sum

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics] [pqtx.Assumptions] in
/-- One more entry adds its amount to the sum when it is trimmed. -/
theorem trimSum_take_succ (c : _root_.PqChain.Tx.Commitment) (es : List _root_.PqChain.Tx.Entry)
    (k : Nat) (hk : k < es.length) :
    trimSum c (es.take (k + 1)) =
      trimSum c (es.take k) + (if c.trimmed es[k] then es[k].amount.toNat else 0) := by
  unfold trimSum
  rw [List.take_succ_eq_append_getElem hk, List.filter_append]
  split <;> simp_all

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics] [pqtx.Assumptions] in
/-- The sum over a prefix is at most the sum over the whole list. -/
theorem trimSum_mono (c : _root_.PqChain.Tx.Commitment) (es : List _root_.PqChain.Tx.Entry)
    (k : Nat) : trimSum c (es.take k) ≤ trimSum c es := by
  unfold trimSum
  conv => rhs; rw [← List.take_append_drop k es]
  rw [List.filter_append, List.map_append, List.sum_append]
  omega

/-- `c.AnchorValue()` returns `Commitment.anchorValue` (CT9), for a dust
limit at most 2^64 - 240, so that Go's running sum of amounts below it
cannot wrap before it reaches the cap. -/
theorem wpAnchorValue (cp : Loc) (g : pqtx.Commitment) (c : _root_.PqChain.Tx.Commitment)
    (hc : CommitNums g c) (gents : List pqtx.Entry) (hlen : gents.length = c.entries.length)
    (he : ∀ k (h1 : k < gents.length) (h2 : k < c.entries.length),
      EntryAmt gents[k] c.entries[k])
    (hdl : c.dustLimit.toNat + 240 ≤ 2 ^ 64) :
    {{ (□ typedPointsto cp g DFrac.discard ∗ g.Entries' ↦*□ gents : IProp GF) }}
      (App (Val (cp @!! go.GoType.PointerType pqtx.Commitment.ty @!! go!"AnchorValue")) (Val #()))
    {{ RET #(c.anchorValue.toBitVec); True }} := by
  rw [method_unfold]
  wp_start as ⟨#Hc, #He⟩
  icases (pqtx.Commitment.Commitment_access_load_Entries (GF := GF) cp g DFrac.discard).access_strict
    $$ Hc with ⟨#Hen, -⟩
  ihave %Hel := ownSlice_len $$ He
  wp_auto
  have hn : gents.length = sint.nat g.Entries'.len := Hel.1
  ihave IH : iprop(∃ (iv sv : w64) (ev : pqtx.Entry),
      "Hiv" ∷ i_ptr ↦ iv ∗ "Hsv" ∷ sum_ptr ↦ sv ∗ "Hev" ∷ e_ptr ↦ ev ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z g.Entries'.len⌝ ∗
      "%Hs" ∷ ⌜uint.Z sv = trimSum c (c.entries.take (sint.Z iv).toNat) ∧
        trimSum c (c.entries.take (sint.Z iv).toNat) < 240⌝) $$ [i sum e]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨⟨le_refl _, Hel.2⟩, ?_⟩
    simp [trimSum]
  wp_for IH
  obtain ⟨hsv, hlt⟩ := Hs
  by_cases live : sint.Z iv < sint.Z g.Entries'.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    set k := (sint.Z iv).toNat with hkdef
    have hk : k < gents.length := by rw [hn]; word
    have hkl : k < c.entries.length := by omega
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index g.Entries' (sint.Z iv) gents DFrac.discard gents[k]
      Hi.1 $$ [] as -
    · isplitr
      · iexact He
      ipureintro; exact List.getElem?_eq_getElem hk
    try wp_auto
    have hek := he k hk hkl
    wp_apply (wpTrimmed cp g c hc gents[k] c.entries[k] hek) $$ []
    · iexact Hc
    have hstep := trimSum_take_succ c c.entries k hkl
    have hnext : (sint.Z (iv + W64 1)).toNat = k + 1 := by word
    have hbnd : 0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z g.Entries'.len :=
      ⟨by word, by word⟩
    have ham : uint.Z gents[k].Amount' = c.entries[k].amount.toNat := by
      unfold EntryAmt at hek; rw [hek]; rfl
    cases htr : c.trimmed c.entries[k] with
    | false =>
      wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      rw [hnext, hstep, htr]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨hbnd, hsv, hlt⟩
    | true =>
      have htk : uint.Z gents[k].Amount' < uint.Z g.DustLimit' := by
        have := htr
        simp only [_root_.PqChain.Tx.Commitment.trimmed, decide_eq_true_eq,
          UInt64.lt_iff_toNat_lt] at this
        rw [ham, hc.2.2.2.1]; simpa using this
      have hdz : uint.Z g.DustLimit' = c.dustLimit.toNat := by rw [hc.2.2.2.1]; rfl
      have hnw : uint.Z (sv + gents[k].Amount') = uint.Z sv + uint.Z gents[k].Amount' := by
        have : uint.Z sv + uint.Z gents[k].Amount' < 2 ^ 64 := by omega
        word
      have hsum : uint.Z (sv + gents[k].Amount') =
          trimSum c (c.entries.take (k + 1)) := by
        rw [hnw, hstep, hsv, ham]; simp [htr]
      wp_auto
      by_cases hcap : uint.Z (W64 240) ≤ uint.Z (sv + gents[k].Amount')
      · simp only [decide_eq_true hcap]
        wp_auto
        iapply wp_for_post_return
        wp_auto
        have h240 : uint.Z (W64 240) = 240 := rfl
        have hmono := trimSum_mono c c.entries (k + 1)
        have e : c.anchorValue.toBitVec = W64 240 := by
          have hge : 240 ≤ trimSum c c.entries := by omega
          unfold _root_.PqChain.Tx.Commitment.anchorValue
          rw [show min _root_.PqChain.Tx.anchorCap
            ((c.entries.filter c.trimmed).map (·.amount.toNat)).sum = 240 from by
              unfold _root_.PqChain.Tx.anchorCap; unfold trimSum at hge; omega]
          rfl
        rw [e]
        iapply HΦ
        itrivial
      · simp only [decide_eq_false hcap]
        wp_auto
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        ipureintro
        rw [hnext]
        refine ⟨hbnd, hsum, ?_⟩
        have : uint.Z (W64 240) = 240 := rfl
        omega
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hend : (sint.Z iv).toNat = c.entries.length := by rw [← hlen, hn]; word
    rw [hend, List.take_length] at hsv hlt
    have e : c.anchorValue.toBitVec = sv := by
      unfold _root_.PqChain.Tx.Commitment.anchorValue
      rw [show min _root_.PqChain.Tx.anchorCap
        ((c.entries.filter c.trimmed).map (·.amount.toNat)).sum = trimSum c c.entries from by
          unfold _root_.PqChain.Tx.anchorCap; unfold trimSum at hlt ⊢; omega]
      apply BitVec.eq_of_toNat_eq
      have : (trimSum c c.entries : Int) = uint.Z sv := hsv.symm
      simp only [UInt64.toNat_toBitVec]
      have h3 : (UInt64.ofNat (trimSum c c.entries)).toNat = trimSum c c.entries := by
        simp only [UInt64.toNat_ofNat']; omega
      rw [h3]
      have h2 : uint.Z sv = (sv.toNat : Int) := rfl
      omega
    rw [e]
    iapply HΦ
    itrivial

end

end PqGoose
end Perennial
