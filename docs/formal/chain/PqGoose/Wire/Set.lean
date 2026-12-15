import PqGoose.Wire.Encode
import PqGoose.Wire.SetPure
import Perennial.Proof.bytes.Equal
/-!
  # The shared steps of the `pqwire` message decoders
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

/-- `fmt.Sprintf(format, args...)` returns a string, given that package
`fmt` is initialised and the caller owns the arguments' slice. Package
`pqwire` uses the string only as part of an error message, so nothing more
is asked of it. -/
def SprintfContract : Prop :=
  ∀ (f : GoString) (args : GoSlice) (xs : List GoInterface) (dq : DFrac),
    {{ (isPkgInit pkg_id.fmt ∗ args ↦*{dq} xs : IProp GF) }}
      (App (App (Val #(functions fmt.Sprintf [])) (Val #f)) (Val #args))
    {{ (s : GoString), RET #s; True }}

/-- The error variables of package `pqwire` and the packages its decoders
call, as the package's unproved initialiser leaves them: each variable holds
some error, and the three that a decoder returns as they are, `ErrShort`,
`ErrNotCanonical` and `ErrTooMany`, are not nil, which is what `errors.New`
returns. -/
noncomputable def WireEnv : IProp GF :=
  iprop(□ ∃ (eShort eNon eOrd eUnk eMiss eBad eCanon eMany : GoInterface),
    ⌜eShort ≠ interface.nil ∧ eCanon ≠ interface.nil ∧ eMany ≠ interface.nil⌝ ∗
    globalAddr pqwire.ErrShort ↦□ eShort ∗ globalAddr pqwire.ErrNonMinimal ↦□ eNon ∗
    globalAddr pqwire.ErrOrder ↦□ eOrd ∗ globalAddr pqwire.ErrUnknownEven ↦□ eUnk ∗
    globalAddr pqwire.ErrMissing ↦□ eMiss ∗ globalAddr pqwire.ErrBadValue ↦□ eBad ∗
    globalAddr pqwire.ErrNotCanonical ↦□ eCanon ∗ globalAddr pqwire.ErrTooMany ↦□ eMany ∗
    isPkgInit pkg_id.fmt ∗ isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.encoding.binary)

instance WireEnv_persistent : Persistent (WireEnv (GF := GF)) := by
  unfold WireEnv; infer_instance

set_option hygiene false in
/-- Call `fmt.Errorf` on a slice literal of the arguments, through the named
contract `Errorf`, and name the error `e` with `He0 : e ≠ nil`. -/
macro "call_errorf" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := GoInterface)
  isplitr
  · ipureintro; rfl
  iintro %args ⟨Hargs, -⟩
  try wp_auto
  wp_apply (Errorf _ _ _ _) $$ [Hargs] as %e %He0
  · iexact Hargs
  try wp_auto))

/-- `badLen(what, n)` returns a non-nil error. -/
theorem wpBadLen (Errorf : ErrorfContract GF) (what : GoString) (n : w64) :
    {{ (WireEnv : IProp GF) }}
      (App (App (Val #(functions pqwire.badLen [])) (Val #what)) (Val #n))
    {{ (e : GoInterface), RET #e; ⌜e ≠ interface.nil⌝ }} := by
  wp_start as #Henv
  iunfold WireEnv at Henv
  icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, -, -, -, -, -, -, #HeB, -, -, #Hfmt, -⟩
  wp_auto
  call_errorf
  iapply HΦ
  ipureintro; exact He0


/-- What `lookup` returns, against `List.find?`. -/
noncomputable def LookupOut (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64)
    (rd : pqwire.Record) (ok : Bool) : IProp GF :=
  match rs.find? (fun r => r.type == t) with
  | some r => iprop(⌜ok = true ∧ rd.Type' = r.type.toBitVec⌝ ∗ rd.Value' ↦*□ ofU8 r.value.1)
  | none => iprop(⌜ok = false⌝)

theorem wpLookup (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) :
    {{ (rsl ↦*□ rds ∗ RecsRep rds rs : IProp GF) }}
      (App (App (Val #(functions pqwire.lookup' [])) (Val #rsl)) (Val #t.toBitVec))
    {{ (rd : pqwire.Record) (ok : Bool), RET (PairV #rd #ok); LookupOut rs t rd ok }} := by
  wp_start as ⟨#Hrs, #Hrep⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hrs
  iunfold RecsRep at Hrep
  icases Hrep with ⟨%Htys, #Hvals⟩
  have hlen : rds.length = rs.length := by simpa using congrArg List.length Htys
  ihave IH : iprop(∃ (iv : w64) (rv : pqwire.Record),
      "i" ∷ i_ptr ↦ iv ∗ "r" ∷ r_ptr ↦ rv ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z rsl.len ∧
        ∀ j (hj : j < (sint.Z iv).toNat) (hj' : j < rs.length), rs[j].type ≠ t⌝) $$ [i r]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨le_refl 0, Hlen.2, ?_⟩
    intro j hj
    simp at hj
  wp_for IH
  by_cases live : sint.Z iv < sint.Z rsl.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < rds.length := by rw [Hlen.1]; word
    have hj' : (sint.Z iv).toNat < rs.length := by rw [← hlen]; exact hj
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index rsl (sint.Z iv) rds DFrac.discard rds[(sint.Z iv).toNat] Hi.1
      $$ [] as -
    · isplitr; iexact Hrs; ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    have hty : rds[(sint.Z iv).toNat].Type' = rs[(sint.Z iv).toNat].type.toBitVec := by
      have := congrArg (·[(sint.Z iv).toNat]?) Htys
      simpa [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] using this
    wp_if_destruct
    · try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ
      have hf := _root_.PqGoose.Wire.find?_of_prefix rs t (sint.Z iv).toNat hj'
        (fun j hj2 => Hi.2.2 j hj2 _) (by rw [hty] at Hif; exact UInt64.toBitVec_inj.mp Hif)
      have hz : (rds.zip rs)[(sint.Z iv).toNat]? =
          some (rds[(sint.Z iv).toNat], rs[(sint.Z iv).toNat]) := by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
      ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ p => iprop(p.1.Value' ↦*□ ofU8 p.2.value.1))
        hz $$ Hvals
      simp only [LookupOut, hf]
      isplitr
      · ipureintro; exact ⟨trivial, hty⟩
      iexact Hv
    · try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      intro j hj2 hj3
      have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
      rw [hnext] at hj2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with h | h
      · exact Hi.2.2 j h hj3
      · subst h
        intro he
        apply Hif
        rw [hty, he]
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    have hend : (sint.Z iv).toNat = rs.length := by rw [← hlen, Hlen.1]; word
    have hn := _root_.PqGoose.Wire.find?_none_of_all rs t (fun j hj => Hi.2.2 j (by omega) hj)
    simp only [LookupOut, hn]
    ipureintro; trivial


/-- `fixed(v, n, what)` returns `v` and the nil error when `v` holds `n`
bytes, and a non-nil error otherwise. -/
theorem wpFixed (Errorf : ErrorfContract GF) (v : GoSlice) (vs : List w8) (n : Nat)
    (hn : n < 2 ^ 63) (what : GoString) :
    {{ (WireEnv ∗ v ↦*□ vs : IProp GF) }}
      (App (App (App (Val #(functions pqwire.fixed [])) (Val #v)) (Val #(W64 n))) (Val #what))
    {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err);
        ⌜if vs.length = n then err = interface.nil ∧ r = v else err ≠ interface.nil⌝ }} := by
  wp_start as ⟨#Henv, #Hv⟩
  ihave %Hl := ownSlice_len $$ Hv
  wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    ipureintro
    have : vs.length = n := by
      rw [Hl.1, Hif, show sint.nat (W64 n) = (sint.Z (W64 n)).toNat from rfl]
      have : sint.Z (W64 n) = n := by word
      omega
    simp [this]
  · wp_apply (wpBadLen Errorf) $$ [] as %e %He
    · iexact Henv
    try wp_auto
    iapply HΦ
    ipureintro
    have : vs.length ≠ n := by
      intro h; apply Hif
      have h1 := Hl.1
      rw [h, show sint.nat v.len = (sint.Z v.len).toNat from rfl] at h1
      have h2 := Hl.2
      have h3 : sint.Z (W64 n) = n := by word
      have h4 : sint.Z v.len = sint.Z (W64 n) := by omega
      word
    simp [this, He]

/-- What `required` returns, against `List.find?`. -/
noncomputable def RequiredOut (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64)
    (v : GoSlice) (err : GoInterface) : IProp GF :=
  match rs.find? (fun r => r.type == t) with
  | some r => iprop(⌜err = interface.nil⌝ ∗ v ↦*□ ofU8 r.value.1)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `required(rs, t)` returns the value of the first record of type `t`, or a
non-nil error if there is none. -/
theorem wpRequired (Errorf : ErrorfContract GF) (rsl : GoSlice) (rds : List pqwire.Record)
    (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) :
    {{ (WireEnv ∗ rsl ↦*□ rds ∗ RecsRep rds rs : IProp GF) }}
      (App (App (Val #(functions pqwire.required [])) (Val #rsl)) (Val #t.toBitVec))
    {{ (v : GoSlice) (err : GoInterface), RET (PairV #v #err); RequiredOut rs t v err }} := by
  wp_start as ⟨#Henv, #Hrs, #Hrep⟩
  wp_auto
  wp_apply (wpLookup rsl rds rs t) $$ [] as %rd %ok Hout
  · isplitr; iexact Hrs; iexact Hrep
  iunfold WireEnv at Henv
  icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, -, -, -, -, -, #HeM, -, -, -, #Hfmt, -⟩
  cases hf : rs.find? (fun r => r.type == t) with
  | none =>
    simp only [LookupOut, hf]
    icases Hout with %Hok
    subst Hok
    wp_auto
    call_errorf
    iapply HΦ
    simp only [RequiredOut, hf]
    ipureintro; exact He0
  | some r =>
    simp only [LookupOut, hf]
    icases Hout with ⟨%Hok, #Hv⟩
    obtain ⟨rfl, -⟩ := Hok
    wp_auto
    iapply HΦ
    simp only [RequiredOut, hf]
    isplitr
    · ipureintro; trivial
    iexact Hv

/-- What `requiredFixed` returns, against `fixedLookup`. -/
noncomputable def FixedOut (rs : List _root_.PqChain.Wire.TlvRecord) (t : UInt64) (n : Nat)
    (v : GoSlice) (err : GoInterface) : IProp GF :=
  match _root_.PqGoose.Wire.fixedLookup rs t n with
  | some bs => iprop(⌜err = interface.nil⌝ ∗ v ↦*□ ofU8 bs)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `requiredFixed(rs, t, n)` returns the value of the first record of type
`t` if it is `n` bytes, and a non-nil error otherwise. -/
theorem wpRequiredFixed (Errorf : ErrorfContract GF) (Sprintf : SprintfContract (GF := GF))
    (rsl : GoSlice) (rds : List pqwire.Record) (rs : List _root_.PqChain.Wire.TlvRecord)
    (t : UInt64) (n : Nat) (hn : n < 2 ^ 63) :
    {{ (WireEnv ∗ rsl ↦*□ rds ∗ RecsRep rds rs : IProp GF) }}
      (App (App (App (Val #(functions pqwire.requiredFixed [])) (Val #rsl)) (Val #t.toBitVec))
        (Val #(W64 n)))
    {{ (v : GoSlice) (err : GoInterface), RET (PairV #v #err); FixedOut rs t n v err }} := by
  wp_start as ⟨#Henv, #Hrs, #Hrep⟩
  wp_auto
  wp_apply (wpRequired Errorf rsl rds rs t) $$ [] as %v %err Hout
  · isplitr; iexact Henv; isplitr; iexact Hrs; iexact Hrep
  cases hf : rs.find? (fun r => r.type == t) with
  | none =>
    simp only [RequiredOut, hf]
    icases Hout with %He
    cases err with
    | nil => exact absurd rfl He
    | ok ie => ?_
    wp_auto
    iapply HΦ
    simp only [FixedOut, _root_.PqGoose.Wire.fixedLookup, hf]
    ipureintro; exact He
  | some r =>
    simp only [RequiredOut, hf]
    icases Hout with ⟨%He, #Hv⟩
    subst He
    wp_auto
    ihave #Henv2 := Henv
    iunfold WireEnv at Henv
    icases Henv with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, -, -, -, -, -, -, -, -, -, #Hfmt, -⟩
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %args ⟨Hargs, -⟩
    try wp_auto
    wp_apply (Sprintf _ _ _ _) $$ [Hargs] as %str -
    · iexact Hargs
    try wp_auto
    wp_apply (wpFixed Errorf v _ n hn str) $$ [] as %r2 %e2 %Hfx
    · isplitr; iexact Henv2; iexact Hv
    simp only [length_ofU8] at Hfx
    by_cases hlen : r.value.1.length = n
    · rw [if_pos hlen] at Hfx
      obtain ⟨rfl, rfl⟩ := Hfx
      try wp_auto
      iapply HΦ
      simp only [FixedOut, _root_.PqGoose.Wire.fixedLookup, hf, hlen, ↓reduceIte]
      isplitr
      · ipureintro; trivial
      iexact Hv
    · rw [if_neg hlen] at Hfx
      cases e2 with
      | nil => exact absurd rfl Hfx
      | ok ie => ?_
      try wp_auto
      iapply HΦ
      simp only [FixedOut, _root_.PqGoose.Wire.fixedLookup, hf, hlen, ↓reduceIte]
      ipureintro; exact Hfx

/-- `rec(t, v)` is the record of type `t` with value `v`. -/
theorem wpRec (t : w64) (v : GoSlice) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions pqwire.rec [])) (Val #t)) (Val #v))
    {{ RET #(pqwire.Record.mk t v); True }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

/-- `isKnown(known, t)` says whether `t` is in the slice. -/
theorem wpIsKnown (ksl : GoSlice) (ks : List w64) (t : w64) :
    {{ (ksl ↦*□ ks : IProp GF) }}
      (App (App (Val #(functions pqwire.isKnown [])) (Val #ksl)) (Val #t))
    {{ RET #(decide (t ∈ ks)); True }} := by
  wp_start as #Hk
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hk
  ihave IH : iprop(∃ (iv : w64) (kv : w64),
      "i" ∷ i_ptr ↦ iv ∗ "k" ∷ k_ptr ↦ kv ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z ksl.len ∧ t ∉ ks.take (sint.Z iv).toNat⌝)
      $$ [i k]
  · iexists _, _
    iframe
    ipureintro
    exact ⟨le_refl 0, Hlen.2, by simp⟩
  wp_for IH
  by_cases live : sint.Z iv < sint.Z ksl.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hj : (sint.Z iv).toNat < ks.length := by rw [Hlen.1]; word
    rw [ite_eq_left ⟨Hi.1, live⟩]
    wp_apply wp_load_slice_index ksl (sint.Z iv) ks DFrac.discard ks[(sint.Z iv).toNat] Hi.1
      $$ [] as -
    · isplitr; iexact Hk; ipureintro; exact List.getElem?_eq_getElem hj
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      try wp_auto
      rw [decide_eq_true (List.getElem_mem hj)]
      iapply HΦ
      itrivial
    · try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      have hnext : (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by word
      refine ⟨by word, by word, ?_⟩
      rw [hnext, List.take_succ_eq_append_getElem hj]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨Hi.2.2, fun h => Hif h.symm⟩
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hend : (sint.Z iv).toNat = ks.length := by rw [Hlen.1]; word
    have hm : t ∉ ks := by have := Hi.2.2; rwa [hend, List.take_length] at this
    rw [decide_eq_false hm]
    iapply HΦ
    itrivial


omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- One loop step below a slice length: the counter stays in range and its
natural number grows by one. -/
theorem step_bounds (iv n : w64) (h0 : 0 ≤ sint.Z iv) (h : sint.Z iv < sint.Z n) :
    0 ≤ sint.Z (iv + W64 1) ∧ sint.Z (iv + W64 1) ≤ sint.Z n ∧
      (sint.Z (iv + W64 1)).toNat = (sint.Z iv).toNat + 1 := by
  refine ⟨by word, by word, by word⟩

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
/-- Go's evenness test on a type, against Lean's. -/
theorem even_iff (t : UInt64) : (t.toBitVec % W64 2 = W64 0) ↔ t % 2 = 0 := by
  rw [← UInt64.toBitVec_inj, UInt64.toBitVec_mod]
  rfl

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
theorem odd_of_not_even (t : UInt64) (h : ¬ t % 2 = 0) : t % 2 = 1 := by
  have h2 : (t % 2).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 e)
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_mod] at h2 ⊢
  have : (2 : UInt64).toNat = 2 := rfl
  rw [this] at h2 ⊢
  have : (1 : UInt64).toNat = 1 := rfl
  rw [this]
  omega

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [pqwire.Assumptions] in
theorem ofU8_inj {a b : List UInt8} (h : ofU8 a = ofU8 b) : a = b := by
  have := congrArg toU8 h
  simpa using this

/-- `sameRecords(a, b)` says whether the Go records hold the same Lean
records, type for type and value for value, in order. -/
theorem wpSameRecords [bytes.Assumptions] (a : GoSlice) (ads : List pqwire.Record)
    (xs : List _root_.PqChain.Wire.TlvRecord) (b : GoSlice) (bds : List pqwire.Record)
    (ys : List _root_.PqChain.Wire.TlvRecord) :
    {{ (isPkgInit pkg_id.bytes ∗ a ↦*□ ads ∗ RecsRep ads xs ∗ b ↦*□ bds ∗ RecsRep bds ys :
        IProp GF) }}
      (App (App (Val #(functions pqwire.sameRecords [])) (Val #a)) (Val #b))
    {{ RET #(decide (xs = ys)); True }} := by
  wp_start as H
  icases H with ⟨#Ha, #HrepA, #Hb, #HrepB⟩
  wp_auto
  ihave %HlA := ownSlice_len $$ Ha
  ihave %HlB := ownSlice_len $$ Hb
  iunfold RecsRep at HrepA
  icases HrepA with ⟨%HtA, #HvA⟩
  iunfold RecsRep at HrepB
  icases HrepB with ⟨%HtB, #HvB⟩
  have hlA : ads.length = xs.length := by simpa using congrArg List.length HtA
  have hlB : bds.length = ys.length := by simpa using congrArg List.length HtB
  wp_if_destruct
  · rename_i ki_ptr
    ihave IH : iprop(∃ (iv kv : w64),
        "i" ∷ i_ptr ↦ iv ∗ "k" ∷ ki_ptr ↦ kv ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z a.len ∧
          ∀ j (h1 : j < (sint.Z iv).toNat) (h2 : j < xs.length) (h3 : j < ys.length),
            xs[j].type = ys[j].type ∧ xs[j].value.1 = ys[j].value.1⌝) $$ [-HΦ «$res0» a b]
    · iexists _, _
      iframe
      ipureintro
      refine ⟨le_refl 0, HlA.2, ?_⟩
      intro j hj
      simp at hj
    wp_for IH
    by_cases live : sint.Z iv < sint.Z a.len
    · simp only [decide_eq_true live, ↓reduceIte]
      have hjA : (sint.Z iv).toNat < ads.length := by rw [HlA.1]; word
      have hjB : (sint.Z iv).toNat < bds.length := by rw [HlB.1, ← Hif]; word
      have hjx : (sint.Z iv).toNat < xs.length := by omega
      have hjy : (sint.Z iv).toNat < ys.length := by omega
      icases ownSlice_elem_acc (sint.Z iv) ads[(sint.Z iv).toNat] a DFrac.discard ads Hi.1
        (List.getElem?_eq_getElem hjA) $$ Ha with ⟨#HelA, -⟩
      icases ownSlice_elem_acc (sint.Z iv) bds[(sint.Z iv).toNat] b DFrac.discard bds Hi.1
        (List.getElem?_eq_getElem hjB) $$ Hb with ⟨#HelB, -⟩
      icases (pqwire.Record.Record_access_load_Type (GF := GF) _ _ DFrac.discard).access_strict
        $$ HelA with ⟨#HtyA, -⟩
      icases (pqwire.Record.Record_access_load_Type (GF := GF) _ _ DFrac.discard).access_strict
        $$ HelB with ⟨#HtyB, -⟩
      icases (pqwire.Record.Record_access_load_Value (GF := GF) _ _ DFrac.discard).access_strict
        $$ HelA with ⟨#HvalA, -⟩
      icases (pqwire.Record.Record_access_load_Value (GF := GF) _ _ DFrac.discard).access_strict
        $$ HelB with ⟨#HvalB, -⟩
      have hbnd : 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z b.len := ⟨Hi.1, by rw [← Hif]; exact live⟩
      wp_auto
      rw [ite_eq_left ⟨Hi.1, live⟩]
      wp_auto
      rw [ite_eq_left ⟨Hi.1, live⟩]
      wp_auto
      rw [ite_eq_left hbnd]
      wp_auto
      have hTA : ads[(sint.Z iv).toNat].Type' = xs[(sint.Z iv).toNat].type.toBitVec := by
        have := congrArg (·[(sint.Z iv).toNat]?) HtA
        simpa [List.getElem?_map, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjx]
          using this
      have hTB : bds[(sint.Z iv).toNat].Type' = ys[(sint.Z iv).toNat].type.toBitVec := by
        have := congrArg (·[(sint.Z iv).toNat]?) HtB
        simpa [List.getElem?_map, List.getElem?_eq_getElem hjB, List.getElem?_eq_getElem hjy]
          using this
      have hne_at : ∀ (h : ¬ (xs[(sint.Z iv).toNat].type = ys[(sint.Z iv).toNat].type ∧
          xs[(sint.Z iv).toNat].value.1 = ys[(sint.Z iv).toNat].value.1)), xs ≠ ys := by
        intro h heq
        exact h ((_root_.PqGoose.Wire.records_eq_iff xs ys).1 heq |>.2 _ hjx hjy)
      wp_if_destruct
      · have HtyEq := Hif
        rw [ite_eq_left ⟨Hi.1, live⟩]
        wp_auto
        rw [ite_eq_left hbnd]
        wp_auto
        ihave #HwA := BigSepL.bigSepL_lookup (i := (sint.Z iv).toNat)
          (x := (ads[(sint.Z iv).toNat], xs[(sint.Z iv).toNat]))
          (by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem hjA,
            List.getElem?_eq_getElem hjx]) $$ HvA
        ihave #HwB := BigSepL.bigSepL_lookup (i := (sint.Z iv).toNat)
          (x := (bds[(sint.Z iv).toNat], ys[(sint.Z iv).toNat]))
          (by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem hjB,
            List.getElem?_eq_getElem hjy]) $$ HvB
        wp_apply bytes.Equal.wp_proof $$ [] as -
        · isplitr; iexact HwA; iexact HwB
        try wp_auto
        wp_if_destruct
        · try wp_auto
          wp_for_post
          iframe
          iexists _, _
          iframe
          ipureintro
          obtain ⟨hs1, hs2, hnext⟩ := step_bounds iv a.len Hi.1 live
          refine ⟨hs1, hs2, ?_⟩
          intro j hj h2 h3
          rw [hnext] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact Hi.2.2 j hj h2 h3
          · subst hj
            refine ⟨?_, ofU8_inj (by simpa using Hif)⟩
            have : xs[(sint.Z iv).toNat].type.toBitVec = ys[(sint.Z iv).toNat].type.toBitVec := by
              rw [← hTA, ← hTB]; exact HtyEq
            exact UInt64.toBitVec_inj.1 this
        · try wp_auto
          wp_for_post
          try wp_auto
          have hv : xs[(sint.Z iv).toNat].value.1 ≠ ys[(sint.Z iv).toNat].value.1 := by
            intro h; apply Hif; simp only; rw [h]
          rw [decide_eq_false (hne_at (fun h => hv h.2))]
          iapply HΦ
          itrivial
      · try wp_auto
        wp_for_post
        try wp_auto
        have ht : xs[(sint.Z iv).toNat].type ≠ ys[(sint.Z iv).toNat].type := by
          intro h; apply Hif; rw [hTA, hTB, h]
        rw [decide_eq_false (hne_at (fun h => ht h.1))]
        iapply HΦ
        itrivial
    · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      have hend : (sint.Z iv).toNat = xs.length := by rw [← hlA, HlA.1]; word
      have hlen : xs.length = ys.length := by
        rw [← hlA, ← hlB, HlA.1, HlB.1, Hif]
      have heq : xs = ys := by
        refine (_root_.PqGoose.Wire.records_eq_iff xs ys).2 ⟨hlen, fun j h1 h2 => Hi.2.2 j (by omega) h1 h2⟩
      rw [decide_eq_true heq]
      iapply HΦ
      itrivial
  · have hne : xs ≠ ys := by
      intro h
      subst h
      apply Hif
      have h1 : sint.Z a.len = sint.Z b.len := by
        have := HlA.1; have := HlB.1
        rw [show sint.nat a.len = (sint.Z a.len).toNat from rfl] at *
        rw [show sint.nat b.len = (sint.Z b.len).toNat from rfl] at *
        omega
      word
    rw [decide_eq_false hne]
    iapply HΦ
    itrivial


/-- `checkCanonical(read, encoded)` returns nil when the two record lists hold
the same Lean records and a non-nil error otherwise. -/
theorem wpCheckCanonical [bytes.Assumptions] (a : GoSlice) (ads : List pqwire.Record)
    (xs : List _root_.PqChain.Wire.TlvRecord) (b : GoSlice) (bds : List pqwire.Record)
    (ys : List _root_.PqChain.Wire.TlvRecord) :
    {{ (WireEnv ∗ a ↦*□ ads ∗ RecsRep ads xs ∗ b ↦*□ bds ∗ RecsRep bds ys : IProp GF) }}
      (App (App (Val #(functions pqwire.checkCanonical [])) (Val #a)) (Val #b))
    {{ (err : GoInterface), RET #err; ⌜(err = interface.nil) ↔ xs = ys⌝ }} := by
  wp_start as ⟨#Henv, #Ha, #HrepA, #Hb, #HrepB⟩
  ihave #Henv2 := Henv
  iunfold WireEnv at Henv2
  icases Henv2 with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, -, -, -, -, -, -, #HeC, -,
    -, #Hbytes, -⟩
  wp_auto
  wp_apply (wpSameRecords a ads xs b bds ys) $$ []
  · isplitr; iexact Ha
    isplitr; iexact HrepA
    isplitr; iexact Hb
    iexact HrepB
  by_cases h : xs = ys
  · rw [decide_eq_true h]
    wp_auto
    iapply HΦ
    ipureintro
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [decide_eq_false h]
    wp_auto
    iapply HΦ
    ipureintro
    exact ⟨fun e => absurd e Hne.2.1, fun e => absurd e h⟩


/-- What `readSet` returns, against `readSetL`. The records are given back
read-only, since the decoders only read them. -/
noncomputable def ReadSetOut (known : List UInt64) (lenient : Bool) (bs : List w8)
    (rsl : GoSlice) (err : GoInterface) : IProp GF :=
  match _root_.PqGoose.Wire.readSetL known lenient (toU8 bs) with
  | some rs => iprop(⌜err = interface.nil⌝ ∗ ∃ rds, rsl ↦*□ rds ∗ RecsRep rds rs)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `readSet(b, known, lenient)` decodes the stream and keeps its records as
`readSetL` keeps them. -/
theorem wpReadSet (Errorf : ErrorfContract GF) (b : GoSlice) (bs : List w8) (ksl : GoSlice)
    (known : List UInt64) (lenient : Bool) :
    {{ (WireEnv ∗ b ↦*□ bs ∗ ksl ↦*□ known.map UInt64.toBitVec : IProp GF) }}
      (App (App (App (Val #(functions pqwire.readSet [])) (Val #b)) (Val #ksl)) (Val #lenient))
    {{ (rsl : GoSlice) (err : GoInterface), RET (PairV #rsl #err);
        ReadSetOut known lenient bs rsl err }} := by
  wp_start as ⟨#Henv, #Hb, #Hk⟩
  ihave #Henv2 := Henv
  iunfold WireEnv at Henv2
  icases Henv2 with ⟨%eS, %eN, %eO, %eU, %eM, %eB, %eC, %eT, %Hne, #HeS, #HeN, #HeO, #HeU, -,
    -, -, -, #Hfmt, -, -⟩
  wp_auto
  wp_apply (wpDecodeStream Errorf b bs eS eN eO Hne.1) $$ [] as %rsl %err Hout
  · isplitr; iexact Hb
    isplitr; iexact HeS
    isplitr; iexact HeN
    isplitr; iexact HeO
    iexact Hfmt
  unfold DecodeStreamOut
  cases hd : _root_.PqChain.Wire.TlvStream.decode (toU8 bs) with
  | none =>
    simp only [hd]
    icases Hout with %Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok ie => ?_
    wp_auto
    iapply HΦ
    simp only [ReadSetOut, _root_.PqGoose.Wire.readSetL, hd, Option.bind_none]
    ipureintro; exact Herr
  | some st =>
    simp only [hd]
    icases Hout with ⟨%Herr, %rds, Hrs, #Hrep⟩
    subst Herr
    imod ownSlice_persist $$ Hrs with #Hrs
    wp_auto
    cases lenient with
    | false =>
      wp_auto
      iapply HΦ
      simp only [ReadSetOut, _root_.PqGoose.Wire.readSetL, hd, Option.bind_some,
        _root_.PqGoose.Wire.keepL, Bool.false_eq_true, ↓reduceIte]
      isplitr
      · ipureintro; trivial
      iexists rds
      isplitr; iexact Hrs; iexact Hrep
    | true =>
      wp_auto
      ihave %Hlen := ownSlice_len $$ Hrs
      iunfold RecsRep at Hrep
      icases Hrep with ⟨%Htys, #Hvals⟩
      have hlen : rds.length = st.1.length := by simpa using congrArg List.length Htys
      wp_apply (wp_slice_make3 (V := pqwire.Record) (W64 0) rsl.len ⟨le_refl 0, Hlen.2⟩)
        as %sl0 ⟨Hsl0, Hcap0, -⟩
      try wp_auto
      rename_i r_ptr kept_ptr
      ihave IH : iprop(∃ (iv : w64) (rv : pqwire.Record) (kslc : GoSlice)
          (kds : List pqwire.Record) (kept : List _root_.PqChain.Wire.TlvRecord),
          "i" ∷ i_ptr ↦ iv ∗ "r" ∷ r_ptr ↦ rv ∗ "kept" ∷ kept_ptr ↦ kslc ∗
          "Hks" ∷ kslc ↦* kds ∗ "Hkc" ∷ ownSliceCap pqwire.Record kslc (DFrac.own 1) ∗
          "#Hkrep" ∷ RecsRep kds kept ∗
          "%Hi" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z rsl.len ∧
            _root_.PqGoose.Wire.LenientInv known st.1 (sint.Z iv).toNat kept⌝)
          $$ [-HΦ «$res0» «$res1» known]
      · iexists (W64 0), _, sl0, [], []
        iframe
        isplitr
        · simp only [RecsRep, List.zip_nil_left, List.map_nil]
          isplitr
          · ipureintro; trivial
          · iapply BigSepL.bigSepL_nil.2
            iempintro
        ipureintro
        refine ⟨le_refl 0, Hlen.2, ?_⟩
        simp [_root_.PqGoose.Wire.LenientInv]
      wp_for IH
      by_cases live : sint.Z iv < sint.Z rsl.len
      · obtain ⟨hs1, hs2, hnext⟩ := step_bounds iv rsl.len Hi.1 live
        simp only [decide_eq_true live, decide_true, ↓reduceIte]
        wp_auto
        have hj : (sint.Z iv).toNat < rds.length := by rw [Hlen.1]; word
        have hj' : (sint.Z iv).toNat < st.1.length := by rw [← hlen]; exact hj
        rw [ite_eq_left ⟨Hi.1, live⟩]
        wp_apply wp_load_slice_index rsl (sint.Z iv) rds DFrac.discard rds[(sint.Z iv).toNat] Hi.1
          $$ [] as -
        · isplitr; iexact Hrs; ipureintro; exact List.getElem?_eq_getElem hj
        try wp_auto
        have hty : rds[(sint.Z iv).toNat].Type' = st.1[(sint.Z iv).toNat].type.toBitVec := by
          have := congrArg (·[(sint.Z iv).toNat]?) Htys
          simpa [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj']
            using this
        icases (pqwire.Record.Record_access_load_Type (GF := GF) r_ptr _ (DFrac.own 1)).access_strict
          $$ r with ⟨Hty, Hclose⟩
        rw [hty]
        wp_apply (wpIsKnown ksl (known.map UInt64.toBitVec) st.1[(sint.Z iv).toNat].type.toBitVec)
          $$ []
        · iexact Hk
        have hmem : (st.1[(sint.Z iv).toNat].type.toBitVec ∈ known.map UInt64.toBitVec) ↔
            st.1[(sint.Z iv).toNat].type ∈ known := by
          constructor
          · intro h
            obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
            rwa [← UInt64.toBitVec_inj.1 hyx]
          · intro h; exact List.mem_map_of_mem h
        by_cases hk : st.1[(sint.Z iv).toNat].type ∈ known
        · rw [decide_eq_true (hmem.2 hk)]
          ihave r := Hclose $$ [Hty]
          · rw [← hty]; iexact Hty
          wp_auto
          have hz : (rds.zip st.1)[(sint.Z iv).toNat]? =
              some (rds[(sint.Z iv).toNat], st.1[(sint.Z iv).toNat]) := by
            rw [List.getElem?_zip_eq_some]
            exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
          ihave #Hval := BigSepL.bigSepL_lookup
            (Φ := fun _ p => iprop(p.1.Value' ↦*□ ofU8 p.2.value.1)) hz $$ Hvals
          wp_apply wp_slice_literal (V := pqwire.Record) [rds[(sint.Z iv).toNat]]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          try wp_auto
          wp_apply wp_slice_append (V := pqwire.Record) (t := pqwire.Record.ty) kslc kds _
            [rds[(sint.Z iv).toNat]] (DFrac.own 1) $$ [Hks Hkc Hsingle] as %grown ⟨Hgrown, Hcap2, -⟩
          · isplitl [Hks]
            · iexact Hks
            isplitl [Hkc]
            · iexact Hkc
            iexact Hsingle
          try wp_auto
          wp_for_post
          iframe
          iexists _, _, grown, kds ++ [rds[(sint.Z iv).toNat]], kept ++ [st.1[(sint.Z iv).toNat]]
          iframe
          iunfold RecsRep at Hkrep
          icases Hkrep with ⟨%Hktys, #Hkvals⟩
          isplitr
          · iunfold RecsRep
            isplitr
            · ipureintro; simp [Hktys, hty]
            have hkl : kds.length = kept.length := by simpa using congrArg List.length Hktys
            rw [List.zip_append hkl, List.zip_cons_cons, List.zip_nil_left]
            iapply BigSepL.bigSepL_snoc.2
            isplitr
            · iexact Hkvals
            · iexact Hval
          ipureintro
          refine ⟨hs1, hs2, ?_⟩
          rw [hnext]
          unfold _root_.PqGoose.Wire.LenientInv
          rw [List.take_succ_eq_append_getElem hj']
          exact _root_.PqGoose.Wire.lenient_step known _ kept _ Hi.2.2.1 Hi.2.2.2 hk
        · rw [decide_eq_false (fun h => hk (hmem.1 h))]
          wp_auto
          by_cases hev : st.1[(sint.Z iv).toNat].type % 2 = 0
          · rw [decide_eq_true ((even_iff _).2 hev)]
            wp_auto
            call_errorf
            wp_for_post
            try wp_auto
            iapply HΦ
            have hnone : _root_.PqGoose.Wire.readSetL known true (toU8 bs) = none := by
              simp only [_root_.PqGoose.Wire.readSetL, hd, Option.bind_some]
              exact _root_.PqGoose.Wire.lenient_fail known st.1 _ _ _
                (by rw [List.cons_getElem_drop_succ, List.take_append_drop]) hk hev
            simp only [ReadSetOut, hnone]
            ipureintro; exact He0
          · rw [decide_eq_false (fun h => hev ((even_iff _).1 h))]
            wp_auto
            ihave r := Hclose $$ [Hty]
            · rw [← hty]; iexact Hty
            wp_for_post
            iframe
            iexists _, _, kslc, kds, kept
            iframe
            isplitr
            · iexact Hkrep
            ipureintro
            refine ⟨hs1, hs2, ?_⟩
            rw [hnext]
            unfold _root_.PqGoose.Wire.LenientInv
            rw [List.take_succ_eq_append_getElem hj']
            have hodd : st.1[(sint.Z iv).toNat].type % 2 = 1 := odd_of_not_even _ hev
            exact _root_.PqGoose.Wire.lenient_skip known _ kept _ Hi.2.2.1 Hi.2.2.2 hk hodd
      · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
        imod ownSlice_persist $$ Hks with #Hks
        wp_auto
        have hend : (sint.Z iv).toNat = st.1.length := by rw [← hlen, Hlen.1]; word
        iapply HΦ
        have hsome : _root_.PqGoose.Wire.readSetL known true (toU8 bs) = some kept := by
          simp only [_root_.PqGoose.Wire.readSetL, hd, Option.bind_some]
          have h := Hi.2.2
          unfold _root_.PqGoose.Wire.LenientInv at h
          rw [hend, List.take_length] at h
          exact _root_.PqGoose.Wire.lenient_done known _ _ h.1 h.2
        simp only [ReadSetOut, hsome]
        isplitr
        · ipureintro; trivial
        iexists kds
        isplitr; iexact Hks; iexact Hkrep

/-- What a set's `fromRecords` returns, against the schema's `ofRecords`: an
error when `ofRecords` fails, and otherwise the records the set it read
encodes to, with `Q` of that set. -/
noncomputable def ReadOut {R : Type} (S : _root_.PqChain.Wire.Schema R) (Q : R → IProp GF)
    (rs : List _root_.PqChain.Wire.TlvRecord) (enc : GoSlice) (err : GoInterface) : IProp GF :=
  match S.ofRecords rs with
  | some r => iprop(⌜err = interface.nil⌝ ∗
      (∃ eds, enc ↦*□ eds ∗ RecsRep eds (S.toStream r).1) ∗ Q r)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- The contract of the `read` closure `decodeWith` is given: from `P` and
any records, it returns what `ReadOut` says. -/
noncomputable def ReadSpec {R : Type} (S : _root_.PqChain.Wire.Schema R) (P : IProp GF)
    (Q : R → IProp GF) (read : GoFunc) : IProp GF :=
  iprop(∀ (rsl : GoSlice) (rds : List pqwire.Record) (rs : List _root_.PqChain.Wire.TlvRecord),
    {{ P ∗ rsl ↦*□ rds ∗ RecsRep rds rs }}
      (App (Val #read) (Val #rsl))
    {{ (enc : GoSlice) (err : GoInterface), RET (PairV #enc #err); ReadOut S Q rs enc err }})

instance ReadSpec_persistent {R : Type} (S : _root_.PqChain.Wire.Schema R) (P : IProp GF)
    (Q : R → IProp GF) (read : GoFunc) : Persistent (ReadSpec S P Q read) := by
  unfold ReadSpec; infer_instance

/-- What a set's decoder returns, against `PqChain.Wire`'s strict or lenient
decoder. -/
noncomputable def DecodeOut {R : Type} (S : _root_.PqChain.Wire.Schema R) (lenient : Bool)
    (Q : R → IProp GF) (bs : List w8) (err : GoInterface) : IProp GF :=
  match _root_.PqGoose.Wire.decodeBy S lenient (toU8 bs) with
  | some r => iprop(⌜err = interface.nil⌝ ∗ Q r)
  | none => iprop(⌜err ≠ interface.nil⌝)

/-- `decodeWith(b, known, lenient, read)` is the schema's strict decoder when
`lenient` is false and its lenient decoder when it is true, given that `known`
holds the schema's types and `read` meets `ReadSpec`. -/
theorem wpDecodeWith [bytes.Assumptions] (Errorf : ErrorfContract GF) {R : Type}
    (S : _root_.PqChain.Wire.Schema R) (P : IProp GF) (Q : R → IProp GF)
    (b : GoSlice) (bs : List w8) (ksl : GoSlice) (lenient : Bool) (read : GoFunc) :
    {{ WireEnv ∗ b ↦*□ bs ∗ ksl ↦*□ S.known.map UInt64.toBitVec ∗ ReadSpec S P Q read ∗ P }}
      (App (App (App (App (Val #(functions pqwire.decodeWith [])) (Val #b)) (Val #ksl))
        (Val #lenient)) (Val #read))
    {{ (err : GoInterface), RET #err; DecodeOut S lenient Q bs err }} := by
  wp_start as ⟨#Henv, #Hb, #Hk, #Hread, HP⟩
  wp_auto
  wp_apply (wpReadSet Errorf b bs ksl S.known lenient) $$ [] as %rsl %err Hout
  · isplitr; iexact Henv
    isplitr; iexact Hb; iexact Hk
  unfold ReadSetOut
  unfold DecodeOut
  rw [_root_.PqGoose.Wire.decodeBy_eq]
  cases hr : _root_.PqGoose.Wire.readSetL S.known lenient (toU8 bs) with
  | none =>
    try simp only [hr]
    icases Hout with %Herr
    cases err with
    | nil => exact absurd rfl Herr
    | ok ie => ?_
    wp_auto
    iapply HΦ
    simp only [Option.bind_none]
    ipureintro; exact Herr
  | some rs =>
    simp only [Option.bind_some]
    icases Hout with ⟨%Herr, %rds, #Hrs, #Hrep⟩
    subst Herr
    wp_auto
    iunfold ReadSpec at Hread
    ihave Hrd := Hread $$ %rsl %rds %rs
    wp_apply Hrd $$ [HP] as %enc %err2 Hro
    · isplitl [HP]; iexact HP
      isplitr; iexact Hrs; iexact Hrep
    unfold ReadOut
    unfold _root_.PqGoose.Wire.ofList
    cases ho : S.ofRecords rs with
    | none =>
      simp only [ho]
      icases Hro with %Herr2
      cases err2 with
      | nil => exact absurd rfl Herr2
      | ok ie => ?_
      wp_auto
      iapply HΦ
      simp only [Option.bind_none]
      ipureintro; exact Herr2
    | some r =>
      simp only [ho, Option.bind_some]
      icases Hro with ⟨%Herr2, ⟨%eds, #Henc, #Herep⟩, HQ⟩
      subst Herr2
      wp_auto
      wp_apply (wpCheckCanonical rsl rds rs enc eds (S.toStream r).1) $$ [] as %e3 %He3
      · isplitr; iexact Henv
        isplitr; iexact Hrs
        isplitr; iexact Hrep
        isplitr; iexact Henc
        iexact Herep
      try wp_auto
      iapply HΦ
      by_cases heq : (S.toStream r).1 = rs
      · rw [if_pos heq]
        isplitr
        · ipureintro; exact He3.2 heq.symm
        iexact HQ
      · rw [if_neg heq]
        ipureintro
        intro h
        exact heq (He3.1 h).symm

/-- `slice_array` for any fraction: an array's points-to is a slice's over
the whole array. -/
theorem slice_array_dq (l : Loc) (n : Int) (a : GoArray w8 n) (dq : DFrac)
    (hlen : a.arr.length < 2 ^ 63) :
    (typedPointsto l a dq : IProp GF) ⊢ slice.mk l (W64 n) (W64 n) ↦*{dq} a.arr := by
  obtain ⟨arr⟩ := a
  iintro H
  icases array_len _ _ _ _ $$ H with %Hn
  rw [ownSlice_unseal]; unfold ownSliceDef
  iright
  have : sint.Z (W64 n) = n := by subst Hn; word
  simp only
  rw [this]
  iframe H
  ipureintro; omega

/-- `array_of_slice` for any positive length below `2 ^ 63`: an owned slice
over a whole array is the array's points-to. -/
theorem array_of_slice_n (l : Loc) (n : Nat) (h0 : 0 < n) (hn : n < 2 ^ 63) (vs : List w8) :
    (slice.mk l (W64 n) (W64 n) ↦* vs : IProp GF) ⊢
      typedPointsto (GF := GF) l (array.mk n vs : GoArray w8 n) (DFrac.own 1) := by
  have e : sint.Z (W64 (n : Int)) = (n : Int) := by word
  rw [ownSlice_unseal]; unfold ownSliceDef
  simp only
  rw [e]
  iintro (⟨%h, -⟩ | ⟨H, -⟩)
  · exfalso
    have := congrArg (fun s : GoSlice => s.len) h
    simp only [slice.nil] at this
    have h2 : sint.Z (W64 (n : Int)) = 0 := by rw [this]; rfl
    rw [e] at h2
    omega
  · iexact H

omit [GooseSemantics] [pqwire.Assumptions] in
/-- The slice `l[0:n]` of an `n`-byte array at `l`, as the translation writes
it. -/
theorem slice_arrayIndexRef_zeroW (l : Loc) (n : w64) :
    slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (n - W64 0) (n - W64 0) =
      slice.mk l n n := by
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
  simp

/-- What a decoder returns against a Lean decoder's result. -/
noncomputable def DecodeResult {R : Type} (Q : R → IProp GF) (res : Option R)
    (err : GoInterface) : IProp GF :=
  match res with
  | some r => iprop(⌜err = interface.nil⌝ ∗ Q r)
  | none => iprop(⌜err ≠ interface.nil⌝)

end

end PqGoose
end Perennial
