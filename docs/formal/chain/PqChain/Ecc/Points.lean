import PqChain.Ecc.Verify
import Adaptor
import AdaptorGroup
import DraftHD

/-!
  # libp521's executable points, read as curve points

  libp521's executable code computes with Jacobian triples `J`, and its
  proofs relate them to mathlib's points of the curve through
  `affinePoint`. This module proves the facts about that relation that the
  adaptor laws, MuSig2 and the key derivations use and that libp521 does
  not export: `affinePoint` is injective, `negate` is negation, a
  successful `liftX` or `unpack` names a point, and `verify` and
  `preVerify` accept exactly when the group equations their code computes
  hold.

  The statements are about the functions as written. They assume nothing
  about the hash functions and nothing about the hardness of any problem.
-/

namespace PqChain.Ecc

open _root_.P521 P521.Spec P521.Spec.Triple WeierstrassCurve.Affine

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

/-- Two triples with equal coordinates are equal. -/
theorem J.ext' {a b : J} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

/-- **`affinePoint` is injective.** The point at infinity has `z = 0`, a finite
point `z = 1`, and a finite point's coordinates are their values. -/
theorem affinePoint_inj {A B : curve.Point} (h : affinePoint A = affinePoint B) : A = B := by
  cases A with
  | zero => cases B with
    | zero => rfl
    | some => simp [affinePoint] at h
  | some x y hA => cases B with
    | zero => simp [affinePoint] at h
    | some u v hB =>
      simp only [affinePoint, J.mk.injEq] at h
      obtain ⟨hx, hy, -⟩ := h
      have := ZMod.val_injective _ hx
      have := ZMod.val_injective _ hy
      subst_vars
      rfl

/-- A successful `liftX` names a finite point with the given x coordinate and
parity. -/
theorem liftX_point {bs : P521.Bytes} {par : Nat} {q : J} (h : liftX bs par = some q) :
    bs.size = 66 ∧ ∃ (x y : K) (hq : curve.Nonsingular x y), num bs = x.val ∧
      y.val % 2 = par ∧ q = affinePoint (.some x y hq) := by
  obtain ⟨hs, x, y, hq, hx, hy, rfl⟩ := liftX_sound bs par q h
  exact ⟨hs, x, y, hq, hx, hy, rfl⟩

/-- `z*G + (n - e)*Q` is `z*G - e*Q` for `z, e < n`, in the affine encoding.
libp521 proves the same step privately in `DraftVerify`. -/
theorem difference (z e : Nat) (Q : curve.Point) (hz : z < n) (he : e < n) :
    plus [base z, times (n - e) (affinePoint Q)] = affinePoint (z • generator - e • Q) := by
  have neg : (n - e) • Q = -(e • Q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul, Nat.sub_add_cancel he.le]
    exact all_killed Q
  rw [base_affine _ hz, times_correct, neg, sub_eq_add_neg]
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    using plus_correct [z • generator, -(e • Q)]

/-- libp521's hash to a scalar is below the group order. -/
theorem hash_lt (s : Profile) (label : String) (parts : List P521.Bytes) : hash s label parts < n :=
  Nat.mod_lt _ prime_n.pos

/-- What `equation`, the parsing step of `verify`, checks when it succeeds. -/
theorem equation_some {pk m sig : P521.Bytes} {t : Equation} (h : equation shake pk m sig = some t) :
    sig.size = 132 ∧ liftX pk 0 = some t.key ∧ liftX (sig.extract 0 66) 0 = some t.nonce ∧
      t.response = num (sig.extract 66 132) ∧ t.response < n ∧
      t.e = hash shake "schnorr/challenge" [sig.extract 0 66, pk, m] := by
  by_cases hs : sig.size = 132
  · have hs' : (sig.size = 132) = True := eq_true hs
    cases hk : liftX pk 0 with
    | none => simp only [equation, hs', guard_true, pure_bind, hk, Option.bind_eq_bind, Option.bind_none] at h; cases h
    | some key =>
      cases hn : liftX (sig.extract 0 66) 0 with
      | none =>
        simp only [equation, hs', guard_true, pure_bind, hk, hn, Option.bind_eq_bind, Option.bind_none, Option.bind_some] at h; cases h
      | some nonce =>
        by_cases hlt : num (sig.extract 66 132) < n
        · have hlt' : (num (sig.extract 66 132) < n) = True := eq_true hlt
          simp only [equation, hs', hlt', guard_true, hk, hn, Option.bind_eq_bind,
            Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          exact ⟨hs, rfl, rfl, rfl, hlt, rfl⟩
        · have hlt' : (num (sig.extract 66 132) < n) = False := eq_false hlt
          simp only [equation, hs', hlt', guard_true, guard_false, pure_bind, hk, hn,
            Option.bind_eq_bind, Option.bind_some] at h
          cases h
  · have hs' : (sig.size = 132) = False := eq_false hs
    simp only [equation, hs', guard_false, Option.bind_eq_bind] at h
    cases h

/-- The even point of an x coordinate is unique. -/
theorem even_eq {bs : P521.Bytes} {A B : curve.Point} (ha : Batch.evenPoint bs A)
    (hb : Batch.evenPoint bs B) : A = B := Batch.even_unique ha hb

/-- **What an accepted signature satisfies.** If libp521's verifier accepts,
the key and the nonce bytes lift to points with even y, the scalar is below
`n`, the nonce point is finite, and `s*G - e*P` is the nonce point. -/
theorem verify_sound {pk m sig : P521.Bytes} (h : P521.Spec.verify shake pk m sig = true) :
    sig.size = 132 ∧ num (sig.extract 66 132) < n ∧
      ∃ Kp N : curve.Point, liftX pk 0 = some (affinePoint Kp) ∧
        liftX (sig.extract 0 66) 0 = some (affinePoint N) ∧ N ≠ 0 ∧
        num (sig.extract 66 132) • generator -
          hash shake "schnorr/challenge" [sig.extract 0 66, pk, m] • Kp = N := by
  unfold P521.Spec.verify at h
  cases he : equation shake pk m sig with
  | none => rw [he] at h; cases h
  | some t =>
    rw [he] at h
    obtain ⟨hs, hk, hn, hr, hlt, hE⟩ := equation_some he
    obtain ⟨-, x, y, hq, -, -, hkey⟩ := liftX_point hk
    obtain ⟨-, u, v, hv, hu, hpar, hnonce⟩ := liftX_point hn
    refine ⟨hs, hr ▸ hlt, .some x y hq, .some u v hv, hk.trans (by rw [hkey]), hn.trans (by rw [hnonce]),
      by simp, ?_⟩
    dsimp only at h
    rw [hkey, hE, hr, difference _ _ _ (hr ▸ hlt) (hash_lt _ _ _)] at h
    generalize num (sig.extract 66 132) • generator -
      hash shake "schnorr/challenge" [sig.extract 0 66, pk, m] • Point.some x y hq = X at h ⊢
    rw [hnonce] at h
    cases X with
    | zero => simp [affinePoint] at h
    | some a b hab =>
      simp only [affinePoint, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
      obtain ⟨⟨-, hb⟩, hax⟩ := h
      exact even_eq (bs := sig.extract 0 66) ⟨a, b, hab, rfl, hu.trans (ZMod.val_injective _ hax ▸ rfl), hb⟩
        ⟨u, v, hv, rfl, hu, hpar⟩

/-- **The converse of `verify_sound`.** A signature whose lifts exist and
whose scalar satisfies `s*G - e*P = N` is accepted. -/
theorem verify_of_eq {pk m sig : P521.Bytes} (hs : sig.size = 132)
    (hlt : num (sig.extract 66 132) < n) {Kp N : curve.Point}
    (hk : liftX pk 0 = some (affinePoint Kp)) (hn : liftX (sig.extract 0 66) 0 = some (affinePoint N))
    (heq : num (sig.extract 66 132) • generator -
      hash shake "schnorr/challenge" [sig.extract 0 66, pk, m] • Kp = N) :
    P521.Spec.verify shake pk m sig = true := by
  have hs' : (sig.size = 132) = True := eq_true hs
  have hlt' : (num (sig.extract 66 132) < n) = True := eq_true hlt
  have he : equation shake pk m sig = some ⟨affinePoint Kp, affinePoint N, num (sig.extract 66 132),
      hash shake "schnorr/challenge" [sig.extract 0 66, pk, m]⟩ := by
    simp only [equation, hs', hlt', guard_true, hk, hn, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  obtain ⟨-, u, v, hv, -, hpar, hnonce⟩ := liftX_point hn
  have hN := affinePoint_inj hnonce
  unfold P521.Spec.verify
  rw [he]
  dsimp only
  rw [difference _ _ _ hlt (hash_lt _ _ _), heq, hN]
  simp [affinePoint, hpar]

/-- `negate` is negation on the affine encoding. -/
theorem negate_affine (Q : curve.Point) : negate (affinePoint Q) = affinePoint (-Q) := by
  cases Q with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    simp only [negate, affinePoint, J.mk.injEq, true_and, and_true]
    rw [neg_y]
    by_cases hy : y = 0
    · subst hy
      simp only [ZMod.val_zero, neg_zero, sub, Nat.zero_mod, Nat.sub_zero, zero_add, Nat.mod_self]
    · let _ : NeZero y := ⟨hy⟩
      rw [ZMod.val_neg_of_ne_zero, congrArg (· - y.val) modulus_eq]
      have hlt : y.val < p := lt_of_lt_of_eq y.val_lt modulus_eq
      have hpos : 0 < y.val := Nat.pos_of_ne_zero fun e => hy ((ZMod.val_eq_zero y).mp e)
      unfold sub
      rw [Nat.mod_eq_of_lt hlt, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt (by omega) hpos)]

/-- A successful `unpack` reads a tag of 2 or 3 and lifts the x coordinate
with the tag's parity. -/
theorem unpack_lift {raw : P521.Bytes} {q : J} (h : unpack raw = some q) :
    raw.size = 67 ∧ (raw[0]!.toNat = 2 ∨ raw[0]!.toNat = 3) ∧
      liftX (raw.extract 1 67) (raw[0]!.toNat % 2) = some q := by
  by_cases hs : raw.size = 67
  · by_cases c : raw[0]!.toNat = 2 ∨ raw[0]!.toNat = 3
    · refine ⟨hs, c, ?_⟩
      have hs' : (raw.size = 67) = True := eq_true hs
      have c' : (raw[0]!.toNat = 2 ∨ raw[0]!.toNat = 3) = True := eq_true c
      rw [← h]
      simp only [unpack, hs', c', guard_true, pure_bind]
    · have hs' : (raw.size = 67) = True := eq_true hs
      have c' : (raw[0]!.toNat = 2 ∨ raw[0]!.toNat = 3) = False := eq_false c
      simp only [unpack, hs', c', guard_true, guard_false, pure_bind] at h
      cases h
  · have hs' : (raw.size = 67) = False := eq_false hs
    simp only [unpack, hs', guard_false] at h
    cases h

/-- A successful `unpack` names a finite point whose y parity is the tag's. -/
theorem unpack_point {raw : P521.Bytes} {q : J} (h : unpack raw = some q) :
    raw.size = 67 ∧ (raw[0]!.toNat = 2 ∨ raw[0]!.toNat = 3) ∧
      ∃ (x y : K) (hq : curve.Nonsingular x y), num (raw.extract 1 67) = x.val ∧
        y.val % 2 = raw[0]!.toNat % 2 ∧ q = affinePoint (.some x y hq) := by
  obtain ⟨hs, ht, hl⟩ := unpack_lift h
  obtain ⟨-, x, y, hq, hx, hy, rfl⟩ := liftX_point hl
  exact ⟨hs, ht, x, y, hq, hx, hy, rfl⟩

set_option linter.unnecessarySimpa false in
/-- **What an accepted pre-signature satisfies.** If libp521's `preVerify`
accepts, the key, the adaptor point and the pre-signature's nonce point `R`
exist, `R - T` is finite, and `z*G - e*P` is `R - T` with the sign that
makes its y even, libp521's `flip` at the y of `R`. -/
theorem preVerify_sound {pk m tp pre : P521.Bytes}
    (h : P521.Spec.preVerify shake pk m tp pre = true) :
    pre.size = 133 ∧ num (pre.extract 67 133) < n ∧
      ∃ Kp T R : curve.Point, liftX pk 0 = some (affinePoint Kp) ∧
        unpack tp = some (affinePoint T) ∧ unpack (pre.extract 0 67) = some (affinePoint R) ∧
        R - T ≠ 0 ∧
        num (pre.extract 67 133) • generator -
          hash shake "schnorr/challenge" [pre.extract 1 67, pk, m] • Kp =
          P521.Spec.flip (affinePoint R).y (R - T) := by
  unfold P521.Spec.preVerify at h
  cases hk : liftX pk 0 with
  | none => rw [hk] at h; cases h
  | some key =>
  cases ht : unpack tp with
  | none => rw [hk, ht] at h; cases h
  | some t =>
  cases hr : unpack (pre.extract 0 67) with
  | none => rw [hk, ht, hr] at h; cases h
  | some r =>
  rw [hk, ht, hr] at h
  dsimp only at h
  obtain ⟨-, x, y, hq, -, -, rfl⟩ := liftX_point hk
  obtain ⟨-, -, tx, ty, htq, -, -, rfl⟩ := unpack_point ht
  obtain ⟨-, -, rx, ry, hrq, -, -, rfl⟩ := unpack_point hr
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hsz, hlt⟩, hu⟩, hz⟩, hx⟩, hy⟩ := h
  refine ⟨hsz, hlt, _, _, _, rfl, rfl, rfl, ?_⟩
  rw [negate_affine] at hz hx hy hu
  have hsum : plus [affinePoint (.some rx ry hrq), affinePoint (-(.some tx ty htq))] =
      affinePoint (.some rx ry hrq - .some tx ty htq) := by
    rw [sub_eq_add_neg]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      using plus_correct [.some rx ry hrq, -(.some tx ty htq)]
  rw [hsum] at hz hx hy hu
  rw [difference _ _ _ hlt (hash_lt _ _ _)] at hz hx hy
  constructor
  · intro e
    rw [e] at hu
    exact hu rfl
  · apply affinePoint_inj
    unfold P521.Spec.flip
    split
    · exact J.ext' (by simpa [*] using hx) (by simpa [*] using hy) (by simpa [*] using hz)
    · rw [← negate_affine]
      exact J.ext' (by simpa [*] using hx) (by simpa [*] using hy) (by simpa [*] using hz)

/-- The even lift of a finite point's x coordinate is `flip` of the point at
its own y. -/
theorem liftX_flip (bs : P521.Bytes) (x y : K) (hq : curve.Nonsingular x y) (hs : bs.size = 66)
    (hx : num bs = x.val) :
    liftX bs 0 = some (affinePoint (P521.Spec.flip y.val (.some x y hq))) := by
  unfold P521.Spec.flip
  split
  · rename_i even
    have := liftX_recovers bs x y hq hs hx
    rwa [even] at this
  · rename_i odd
    have ny : y ≠ 0 := fun e => by subst e; simp at odd
    rw [Point.neg_some]
    have h1 := liftX_recovers bs x (curve.negY x y) ((nonsingular_neg x y).mpr hq) hs hx
    have hp : (curve.negY x y).val % 2 = 0 := by rw [neg_y, parity_flip y ny]; omega
    rw [hp] at h1
    exact h1

/-- libp521's `signed` reads only the parity of its second argument. -/
theorem signed_parity (d a b : Nat) (h : a % 2 = b % 2) : signed d a = signed d b := by
  unfold signed; rw [h]

/-- The two halves of a 132-byte signature. -/
theorem split66 (r t : P521.Bytes) (hr : r.size = 66) (ht : t.size = 66) :
    (r ++ t).size = 132 ∧ (r ++ t).extract 0 66 = r ∧ (r ++ t).extract 66 132 = t := by
  refine ⟨by simp [hr, ht], ?_, ?_⟩
  · rw [← hr, Array.extract_append_left]
    simp
  · rw [show 132 = r.size + t.size by omega, ← hr, Array.extract_append_right]
    simp

/-- `be w x` has `w` bytes. -/
theorem be_size (w x : Nat) : (be w x).size = w := by simp [be]

/-- A scalar below `n` survives its 66-byte encoding. -/
theorem num_be_lt {x : Nat} (h : x < n) : num (be 66 x) = x :=
  Triple.num_be _ _ (lt_trans h (by decide))

end PqChain.Ecc
