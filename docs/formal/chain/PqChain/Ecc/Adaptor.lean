import PqChain.Ecc.Points
import PqChain.Props.Sighash

/-!
  # libp521's adaptor signatures as an instance of the interface

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. The adaptor scheme is a libp521 draft with no
  security proof, and a PTLC is not post-quantum (rule PT1).

  `PqChain.Props.Adaptor` states the PTLC properties for an abstract
  adaptor scheme whose three law fields (two equations and
  `adapt_completes`) are hypotheses about a scheme that nothing
  constructed. This module constructs one from libp521's draft and proves
  the three for it, over the rule's P-521 verification instantiated
  with libp521's verifier (`PqChain.Ecc.verify`).

  | Field | Here | libp521 |
  |---|---|---|
  | `Scalar`, `Point`, `base` | `ZMod n`, the points of P-521, `t ↦ t*G` | the same (`SchnorrCurve`) |
  | `PreSig` | a byte list, 133 bytes when it pre-verifies | the same |
  | `preVerify key m T pre` | libp521's `preVerify` on the compressed encoding of `T`; false at the point at infinity, which has none | `preVerify` |
  | `adapt pre t` | `adaptBytes`: the nonce bytes of `pre` and `(z + ±t) mod n` | `adapt`, which also checks its inputs. `adapt_eq` shows the two agree on every pre-signature that pre-verifies under `t*G` |
  | `extract pre sig` | `extractScalar`: `±(s - z) mod n` | `extract`, which also checks its inputs and compares the result with `T` |
  | `Completes pre sig` | if `pre` has 133 bytes, the first 66 bytes of `sig` are its nonce bytes. Every pre-signature that pre-verifies has 133 bytes | the check `extract` makes |

  ## What is proved

  * `adapt_verifies`: a pre-signature that pre-verifies under `t*G`,
    completed with `t`, verifies. This is the law `adapt_equation`, for the
    byte-level functions.
  * `extract_reveals`: from a pre-signature that pre-verifies under `T`,
    and a signature that verifies under the same key on the same message
    and carries its nonce bytes, `extractScalar` is a scalar of `T`. This
    is the law `extract_equation`.
  * `adapt_eq`: on those pre-signatures, libp521's partial `adapt`
    succeeds and returns `adaptBytes`.
  * `adaptor`: the instance, with the three law fields proved and not
    assumed.

  libp521 proves the group identities (`AdaptorGroup.adapt_equation`,
  `AdaptorGroup.extract_equation`) and argues the step to the byte-level
  functions in prose. Here that step is machine checked: `preVerify` and
  `verify` are read back to group equations by `preVerify_sound`,
  `verify_sound` and `verify_of_eq` in `PqChain.Ecc.Points`, and "the same
  nonce bytes, key and message" gives the same challenge because the
  challenge is a function of those bytes.

  ## What is not proved

  Nothing here says who can produce a signature or a pre-signature. That a
  signature in a witness is the completion of a particular pre-signature,
  and not another signature under the same key on the same message, needs
  unforgeability of P-521 Schnorr, which is not assumed. That the scalar
  of `T` cannot be computed from `T` is the hardness of discrete logarithms
  on P-521, which is not assumed either.
-/

namespace PqChain.Ecc

open _root_.P521 P521.Spec P521.Spec.Triple WeierstrassCurve.Affine BtcLean.Script.Pq

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

noncomputable section

/-- The compressed encoding of a point, `none` for the point at infinity. -/
def compress : curve.Point → Option P521.Bytes
  | .zero => none
  | q@(.some _ _ _) => some (pack (affinePoint q))

/-- `unpack` reads back the compressed encoding of a finite point. -/
theorem unpack_compress {T : curve.Point} {tp : P521.Bytes} (h : compress T = some tp) :
    unpack tp = some (affinePoint T) := by
  cases T with
  | zero => cases h
  | some x y hq =>
    cases h
    exact unpack_pack x y hq

/-- The completed signature: libp521's `adapt` without its checks. -/
def adaptBytes (pre : P521.Bytes) (t : Nat) : P521.Bytes :=
  pre.extract 1 67 ++ be 66 ((num (pre.extract 67 133) + signed t pre[0]!.toNat) % n)

/-- The adaptor scalar read off a pre-signature and a signature: libp521's
`extract` without its checks. -/
def extractScalar (pre sig : P521.Bytes) : Nat :=
  signed ((num (sig.extract 66 132) + n - num (pre.extract 67 133)) % n) pre[0]!.toNat

/-- The tag and nonce bytes of a 133-byte pre-signature. -/
theorem extract_extract_pre (pre : P521.Bytes) (h : pre.size = 133) :
    (pre.extract 0 67).extract 1 67 = pre.extract 1 67 ∧ (pre.extract 0 67)[0]! = pre[0]! ∧
      (pre.extract 1 67).size = 66 := by
  refine ⟨by simp [Array.extract_extract], ?_, by simp [h]⟩
  simp [h]

/-- The facts of a pre-signature that pre-verifies under a point `T`. -/
theorem preVerify_facts {pk m pre : P521.Bytes} {T : curve.Point} {tp : P521.Bytes}
    (hc : compress T = some tp) (h : P521.Spec.preVerify shake pk m tp pre = true) :
    pre.size = 133 ∧ num (pre.extract 67 133) < n ∧
      ∃ (Kp : curve.Point) (rx ry : K) (hr : curve.Nonsingular rx ry),
        liftX pk 0 = some (affinePoint Kp) ∧ (pre[0]!.toNat = 2 ∨ pre[0]!.toNat = 3) ∧
        num (pre.extract 1 67) = rx.val ∧ ry.val % 2 = pre[0]!.toNat % 2 ∧
        num (pre.extract 67 133) • generator -
          hash shake "schnorr/challenge" [pre.extract 1 67, pk, m] • Kp =
          P521.Spec.flip ry.val (.some rx ry hr - T) := by
  obtain ⟨hsz, hlt, Kp, T', R, hk, ht, hr, -, heq⟩ := preVerify_sound h
  have hT : T' = T := affinePoint_inj (Option.some.inj ((unpack_compress hc).symm.trans ht)).symm
  subst hT
  obtain ⟨e1, e2, -⟩ := extract_extract_pre pre hsz
  obtain ⟨-, htag, rx, ry, hrq, hx, hy, hR⟩ := unpack_point hr
  have hR' := affinePoint_inj hR
  subst hR'
  rw [e1] at hx
  rw [e2] at htag hy
  exact ⟨hsz, hlt, Kp, rx, ry, hrq, hk, htag, hx, hy, heq⟩

/-- **Completion law, at the byte level.** A pre-signature that pre-verifies
under `t*G`, completed with `t`, verifies. -/
theorem adapt_verifies {pk m pre : P521.Bytes} {t : SchnorrCurve.Scalar} {tp : P521.Bytes}
    (hc : compress (t • generator) = some tp) (h : P521.Spec.preVerify shake pk m tp pre = true) :
    P521.Spec.verify shake pk m (adaptBytes pre t.val) = true := by
  obtain ⟨hsz, hlt, Kp, rx, ry, hrq, hk, -, hx, hy, heq⟩ := preVerify_facts hc h
  have hsize : (pre.extract 1 67).size = 66 := (extract_extract_pre pre hsz).2.2
  obtain ⟨s1, s2, s3⟩ := split66 (pre.extract 1 67)
    (be 66 ((num (pre.extract 67 133) + signed t.val pre[0]!.toNat) % n)) hsize (be_size _ _)
  have hres : (num (pre.extract 67 133) + signed t.val pre[0]!.toNat) % n < n :=
    Nat.mod_lt _ prime_n.pos
  have heq' : t • generator = t.val • generator := SchnorrCurve.scalar_action t generator
  rw [heq'] at heq
  have key := P521.Spec.adapt_equation _ _ t.val ry.val Kp (.some rx ry hrq) t.val_lt heq
  rw [signed_parity t.val ry.val pre[0]!.toNat hy] at key
  unfold adaptBytes
  apply verify_of_eq s1 (by rw [s3, num_be_lt hres]; exact hres) hk
    (by rw [s2]; exact liftX_flip _ rx ry hrq hsize hx)
  rw [s3, s2, num_be_lt hres]
  exact key

/-- **Extraction law, at the byte level.** -/
theorem extract_reveals {pk m pre sig : P521.Bytes} {T : curve.Point} {tp : P521.Bytes}
    (hc : compress T = some tp) (h : P521.Spec.preVerify shake pk m tp pre = true)
    (hv : P521.Spec.verify shake pk m sig = true) (hn : sig.extract 0 66 = pre.extract 1 67) :
    (extractScalar pre sig : SchnorrCurve.Scalar) • generator = T := by
  obtain ⟨hsz, hlt, Kp, rx, ry, hrq, hk, -, hx, hy, heq⟩ := preVerify_facts hc h
  obtain ⟨-, hslt, Kp', N, hk', hN, -, heq2⟩ := verify_sound hv
  have hK : Kp = Kp' := affinePoint_inj (Option.some.inj (hk.symm.trans hk'))
  subst hK
  have hsize : (pre.extract 1 67).size = 66 := (extract_extract_pre pre hsz).2.2
  rw [hn] at hN heq2
  have hN' : N = P521.Spec.flip ry.val (.some rx ry hrq) :=
    affinePoint_inj (Option.some.inj (hN.symm.trans (liftX_flip _ rx ry hrq hsize hx)))
  rw [hN'] at heq2
  obtain ⟨tt, htt⟩ := SchnorrCurve.generator_bijective.2 T
  have hT : T = tt.val • generator := by rw [← htt]; exact SchnorrCurve.scalar_action tt generator
  rw [hT] at heq
  have key := P521.Spec.extract_equation _ _ _ tt.val ry.val Kp (.some rx ry hrq) hlt heq heq2
  rw [signed_parity _ ry.val pre[0]!.toNat hy] at key
  rw [SchnorrCurve.nat_action, hT]
  exact key

/-- A point with a compressed encoding is finite. -/
theorem compress_ne {T : curve.Point} {tp : P521.Bytes} (h : compress T = some tp) : T ≠ 0 := by
  rintro rfl; cases h

/-- **The completion is libp521's.** For a pre-signature that pre-verifies
under `t*G`, libp521's `adapt` succeeds and returns `adaptBytes`. -/
theorem adapt_eq {pk m pre : P521.Bytes} {t : SchnorrCurve.Scalar} {tp : P521.Bytes}
    (hc : compress (t • generator) = some tp) (h : P521.Spec.preVerify shake pk m tp pre = true) :
    P521.Spec.adapt pre (be 66 t.val) = some (adaptBytes pre t.val) := by
  obtain ⟨hsz, hlt, -, -, -, -, -, htag, -⟩ := preVerify_facts hc h
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact compress_ne hc (zero_smul SchnorrCurve.Scalar generator)
  have hpos : 0 < t.val := Nat.pos_of_ne_zero fun e => ht0 ((ZMod.val_eq_zero t).mp e)
  have hnum : num (be 66 t.val) = t.val := num_be_lt t.val_lt
  have g1 : (pre.size = 133 ∧ (be 66 t.val).size = 66) = True := eq_true ⟨hsz, be_size _ _⟩
  have g2 : ((pre[0]!.toNat = 2 ∨ pre[0]!.toNat = 3) ∧ num (pre.extract 67 133) < n ∧
      0 < t.val ∧ t.val < n) = True :=
    eq_true ⟨htag, hlt, hpos, t.val_lt⟩
  simp only [P521.Spec.adapt, g1, hnum, g2, guard_true, Option.pure_def, adaptBytes,
    Option.bind_eq_bind, Option.bind_some]

/-- `t*G` as a homomorphism of additive groups. -/
def baseHom : SchnorrCurve.Scalar →+ curve.Point where
  toFun t := t • generator
  map_zero' := zero_smul SchnorrCurve.Scalar generator
  map_add' a b := add_smul a b _

/-- **libp521's adaptor scheme as an instance of the interface**, over any
verification functions whose P-521 half is libp521's verifier. The two
equation fields are the theorems above, and `adapt_completes` is proved
in place. -/
def adaptor (S : SigSchemes) (hS : S.verifyP521 = verify) : PqChain.Props.Adaptor S where
  Scalar := SchnorrCurve.Scalar
  Point := curve.Point
  base := baseHom
  PreSig := List UInt8
  preVerify key message T pre := match compress T with
    | none => false
    | some tp => P521.Spec.preVerify shake key.toArray message.toArray tp pre.toArray
  adapt pre t := (adaptBytes pre.toArray t.val).toList
  extract pre sig := (extractScalar pre.toArray sig.toArray : SchnorrCurve.Scalar)
  Completes pre sig := pre.length = 133 → sig.toArray.extract 0 66 = pre.toArray.extract 1 67
  adapt_completes pre t hl := by
    have hsz : (pre.toArray.extract 1 67).size = 66 := by simp [hl]
    change (adaptBytes pre.toArray t.val).toList.toArray.extract 0 66 = _
    rw [Array.toArray_toList]
    exact (split66 _ _ hsz (be_size _ _)).2.1
  adapt_equation key message pre t h := by
    rw [hS]
    change (match compress (t • generator) with
      | none => false
      | some tp => P521.Spec.preVerify shake key.toArray message.toArray tp pre.toArray) = true at h
    unfold verify
    split at h
    · cases h
    · rename_i tp hc
      simpa using adapt_verifies hc h
  extract_equation key message T pre sig h hv hc := by
    rw [hS] at hv
    change (match compress T with
      | none => false
      | some tp => P521.Spec.preVerify shake key.toArray message.toArray tp pre.toArray) = true at h
    split at h
    · cases h
    · rename_i tp hct
      exact extract_reveals hct h hv (hc (by simpa using (preVerify_sound h).1))

end

end PqChain.Ecc
