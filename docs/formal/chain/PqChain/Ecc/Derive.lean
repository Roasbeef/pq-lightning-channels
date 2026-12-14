import PqChain.Ecc.Points
import PqChain.Script.Keys

/-!
  # Key derivation (rules KY1 to KY13)

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. P-521 is not post-quantum, and nothing here
  assumes that discrete logarithms on it are hard.

  Rule KY1 takes BOLT 3's key derivations to P-521, "with the hash to a
  scalar of the README", and KY2 makes the per-commitment point the
  per-commitment secret, read as a scalar, times the generator. How bytes
  become a 521-bit scalar is open point 3 of appendix B. This module does
  not choose it: `HashToScalar` is a named parameter, and every definition
  and theorem below is stated for every value of it. The derivations apply
  it to exactly BOLT 3's inputs, with a point written in its 67-byte
  compressed form (appendix B, provisional choice 3). Whether the two uses,
  the secret to a scalar and the tweak, should be separated by a domain tag
  is part of open point 3 and is not decided here.

  BOLT 3, `03-transactions.md` at commit `191462825a` (read 2026-12-14),
  section "Key Derivation", gives:

  ```text
  pubkey            = basepoint + SHA256(per_commitment_point || basepoint) * G
  privkey           = basepoint_secret + SHA256(per_commitment_point || basepoint)
  revocationpubkey  = revocation_basepoint * SHA256(revocation_basepoint || per_commitment_point)
                      + per_commitment_point * SHA256(per_commitment_point || revocation_basepoint)
  revocationprivkey = revocation_basepoint_secret * SHA256(revocation_basepoint || per_commitment_point)
                      + per_commitment_secret * SHA256(per_commitment_point || revocation_basepoint)
  ```

  Here `SHA256(..)` as a scalar is `HashToScalar.toScalar` reduced modulo
  the group order `n`.

  ## What is here

  | Name | Rule | What it is |
  |---|---|---|
  | `HashToScalar` | KY1, KY2, open point 3 | the parameter: bytes to a natural number, reduced modulo `n` where it is used |
  | `commitScalar`, `commitPoint` | KY2 | the per-commitment secret as a scalar, and the per-commitment point |
  | `derivePub`, `derivePriv` | KY1 | BOLT 3's `pubkey` and `privkey`, for `local_delayedpubkey`, `local_htlcpubkey` and `remote_htlcpubkey` |
  | `revocationPub`, `revocationPriv` | KY1 | BOLT 3's `revocationpubkey` and `revocationprivkey` |
  | `xonly` | README, encodings | a point's 66-byte x coordinate, the form a script holds |
  | `secretOf` | KY2 | BOLT 3's `generate_from_seed`, the shachain |
  | `deriveSecret` | KY2 | BOLT 3's `derive_secret`, a secret from one with the same index prefix |
  | `Basepoints`, `NodeKeys`, `commitKeys` | KY1, KY3, KY6, KY8, KY10, KY11 | the keys of one commitment's trees from the two nodes' keys, as `PqChain.Script.CommitKeys` |

  The executable forms, on libp521's Jacobian triples, carry a `J` suffix
  and are tied to the group forms by `derivePubJ_eq`, `revocationPubJ_eq`,
  `derivePrivJ_eq` and `revocationPrivJ_eq`.

  ## What is proved

  * `derivePriv_spec`, `revocationPriv_spec`: each private key times `G` is
    its public key. In particular **the revocation private key is
    computable from the two secrets**, the remote node's
    `revocation_basepoint_secret` and the owner's per-commitment secret,
    and `revocation_signs` says a signature made with it by libp521's
    signer verifies under `revocation_pubkey`.
  * `xonly_eq_iff`: two finite points have the same x-only key exactly when
    they are equal or negatives. So `keys_differ`: two keys whose private
    scalars are nonzero and differ, also in sign, differ as 66-byte
    strings. `htlcKeys_differ` and `revocation_ne_delayed` are that fact for
    two pairs of keys of one tree, under the stated condition on their
    scalars. Nothing says the condition holds: with a real hash it is a
    matter of probability, and no hypothesis about the hash is made here.
  * `generate_derive`: the shachain secret at index `I` is `deriveSecret`
    applied to the secret at `I` with its low `bits` cleared, for every
    seed, the property BOLT 3's compact storage rests on.

  The shachain is checked against BOLT 3's five `generate_from_seed` test
  vectors in `PqChain.Ecc.Tests`.

  ## What is not modelled

  KY4 (leaf *n* of `pq_funding_key` signs commitment *n*) is the ledger
  model's rule and is not restated here. KY5 (stateful and stateless
  signing) and the generation of the SHRINCS keys of KY8 to KY10 need a
  model of SHRINCS, which no layer has: `commitKeys` takes the two
  per-commitment SHRINCS HTLC keys as inputs. KY7 (where
  `per_commitment_hash` travels) is a wire rule. KY12 and KY13 are the
  nonce rules of `PqChain.Ecc.MuSig`. There is no model of who knows a
  secret.
-/

namespace PqChain.Ecc

open _root_.P521 P521.Spec P521.Spec.Triple WeierstrassCurve.Affine
open BtcLean LeanScript.Pq PqChain.Script

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

/-- **The hash to a scalar**, open point 3 of appendix B. A parameter, not
a choice: every definition and theorem here holds for every value. -/
structure HashToScalar where
  /-- Bytes to a natural number, reduced modulo `n` where it is used. -/
  toScalar : List UInt8 → Nat

variable (H : HashToScalar)

/-! ## The group forms -/

section Group

noncomputable section

/-- A point in its 67-byte compressed form, the input of the hash. At the
point at infinity, which no key is, it is libp521's `pack` of the triple
`(0, 0, 0)`. -/
def enc (P : curve.Point) : List UInt8 := (pack (affinePoint P)).toList

/-- BOLT 3's `SHA256(a || b)` as a scalar, with the hash to a scalar `H`. -/
def tweak (P B : curve.Point) : Nat := H.toScalar (enc P ++ enc B) % n

/-- The per-commitment secret as a scalar (KY2). -/
def commitScalar (secret : List UInt8) : Nat := H.toScalar secret % n

/-- The per-commitment point (KY2). -/
def commitPoint (secret : List UInt8) : curve.Point := commitScalar H secret • generator

/-- BOLT 3's `pubkey` from a basepoint and the per-commitment point. -/
def derivePub (B P : curve.Point) : curve.Point := B + tweak H P B • generator

/-- BOLT 3's `privkey` from a basepoint secret and the per-commitment
point. -/
def derivePriv (b : Nat) (P : curve.Point) : Nat := (b + tweak H P (b • generator)) % n

/-- BOLT 3's `revocationpubkey` from the revocation basepoint and the
per-commitment point. -/
def revocationPub (RB P : curve.Point) : curve.Point :=
  tweak H RB P • RB + tweak H P RB • P

/-- BOLT 3's `revocationprivkey` from the revocation basepoint secret and
the per-commitment secret, as scalars. -/
def revocationPriv (rb pc : Nat) : Nat :=
  (rb * tweak H (rb • generator) (pc • generator) +
    pc * tweak H (pc • generator) (rb • generator)) % n

/-- A point's 66-byte x-only key, the form a script holds. -/
def xonly (P : curve.Point) : List UInt8 := (be 66 (affinePoint P).x).toList

/-- **A derived private key generates the derived public key.** -/
theorem derivePriv_spec (b : Nat) (P : curve.Point) :
    derivePriv H b P • generator = derivePub H (b • generator) P := by
  rw [derivePriv, reduce_action generator generator_annihilated, add_smul, derivePub]

/-- **The revocation private key generates `revocation_pubkey`.** It is
computed from the two secrets: the revocation basepoint secret `rb` and the
per-commitment scalar `pc`. -/
theorem revocationPriv_spec (rb pc : Nat) :
    revocationPriv H rb pc • generator =
      revocationPub H (rb • generator) (pc • generator) := by
  rw [revocationPriv, reduce_action generator generator_annihilated, add_smul, revocationPub,
    smul_smul, smul_smul, Nat.mul_comm rb, Nat.mul_comm pc]

/-- With the per-commitment secret: the revocation private key of the
commitment whose point is `commitPoint secret`. -/
theorem revocation_of_secret (rb : Nat) (secret : List UInt8) :
    revocationPriv H rb (commitScalar H secret) • generator =
      revocationPub H (rb • generator) (commitPoint H secret) :=
  revocationPriv_spec H rb _

/-- **Two finite points have one x-only key exactly when they are equal or
negatives.** -/
theorem xonly_eq_iff {P Q : curve.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    xonly P = xonly Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hp =>
  cases Q with
  | zero => exact absurd rfl hQ
  | some u v hq =>
  constructor
  · intro h
    have hb : be 66 x.val = be 66 u.val := by
      have := congrArg List.toArray h
      simpa [xonly, affinePoint] using this
    have hx : x = u := by
      apply ZMod.val_injective
      have := congrArg num hb
      rwa [num_be_lt' (lt_of_lt_of_eq x.val_lt modulus_eq),
        num_be_lt' (lt_of_lt_of_eq u.val_lt modulus_eq)] at this
    subst hx
    have hsq : y ^ 2 = v ^ 2 := by rw [cubic hp, cubic hq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
    · subst e; exact .inl rfl
    · right
      rw [Point.neg_some]
      subst e
      simp only [neg_y]
  · rintro (e | e)
    · rw [e]
    · rw [e, Point.neg_some]
      simp [xonly, affinePoint]
where
  num_be_lt' {a : Nat} (h : a < p) : num (be 66 a) = a :=
    Triple.num_be _ _ (lt_trans h (by decide))

/-- **Keys with different scalars differ.** Two keys whose scalars, as
elements of `ZMod n`, are nonzero, differ and are not negatives of each
other have different x-only keys. -/
theorem keys_differ {a b : SchnorrCurve.Scalar} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hneg : a ≠ -b) : xonly (a • generator) ≠ xonly (b • generator) := by
  have nz : ∀ c : SchnorrCurve.Scalar, c ≠ 0 → c • generator ≠ 0 := fun c hc h =>
    hc (SchnorrCurve.generator_bijective.1
      (show c • generator = (0 : SchnorrCurve.Scalar) • generator from
        h.trans (zero_smul SchnorrCurve.Scalar generator).symm))
  rw [Ne, xonly_eq_iff (nz a ha) (nz b hb)]
  rintro (e | e)
  · exact hab (SchnorrCurve.generator_bijective.1 e)
  · exact hneg (SchnorrCurve.generator_bijective.1 (e.trans (neg_smul b generator).symm))

/-- **The two HTLC keys of a commitment differ** when their private
scalars, the owner's and the remote node's `derivePriv` at the same
per-commitment point, are nonzero and differ in value and in sign. Without
this the claim and timeout leaves of an offered PTLC would be one script.
The condition is on the scalars; nothing here says it holds. -/
theorem htlcKeys_differ {lb rb : Nat} {P : curve.Point}
    (hl : (derivePriv H lb P : SchnorrCurve.Scalar) ≠ 0)
    (hr : (derivePriv H rb P : SchnorrCurve.Scalar) ≠ 0)
    (hne : (derivePriv H lb P : SchnorrCurve.Scalar) ≠ derivePriv H rb P)
    (hneg : (derivePriv H lb P : SchnorrCurve.Scalar) ≠ -(derivePriv H rb P : SchnorrCurve.Scalar)) :
    xonly (derivePub H (lb • generator) P) ≠ xonly (derivePub H (rb • generator) P) := by
  rw [← derivePriv_spec, ← derivePriv_spec, ← SchnorrCurve.nat_action, ← SchnorrCurve.nat_action]
  exact keys_differ hl hr hne hneg

/-- **`revocation_pubkey` differs from `local_delayedpubkey`** under the same
kind of condition on their scalars: the revocation private key of
`revocationPriv` and the owner's delayed private key. -/
theorem revocation_ne_delayed {rb pc db : Nat}
    (hr : (revocationPriv H rb pc : SchnorrCurve.Scalar) ≠ 0)
    (hd : (derivePriv H db (pc • generator) : SchnorrCurve.Scalar) ≠ 0)
    (hne : (revocationPriv H rb pc : SchnorrCurve.Scalar) ≠ derivePriv H db (pc • generator))
    (hneg : (revocationPriv H rb pc : SchnorrCurve.Scalar) ≠
      -(derivePriv H db (pc • generator) : SchnorrCurve.Scalar)) :
    xonly (revocationPub H (rb • generator) (pc • generator)) ≠
      xonly (derivePub H (db • generator) (pc • generator)) := by
  rw [← revocationPriv_spec, ← derivePriv_spec, ← SchnorrCurve.nat_action,
    ← SchnorrCurve.nat_action]
  exact keys_differ hr hd hne hneg

/-- libp521's public key of a 66-byte secret below `n` is the x-only key of
its multiple of `G`. -/
theorem publicKey_be {d : Nat} (h0 : 0 < d) (hn : d < n) :
    publicKey (be 66 d).toList = some (xonly (d • generator)) := by
  have hnum : num (be 66 d) = d := num_be_lt hn
  have g : ((be 66 d).size = 66 ∧ 0 < d ∧ d < n) = True := eq_true ⟨be_size _ _, h0, hn⟩
  simp only [publicKey, Array.toArray_toList, publicX, hnum, g, guard_true,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, base_affine _ hn, xonly]

/-- **A signature by a scalar verifies under its x-only key.** For a scalar
`0 < d < n`, a signature libp521's signer returns for the 66-byte encoding
of `d` verifies under `xonly (d*G)`. -/
theorem sign_xonly {d : Nat} (h0 : 0 < d) (hn : d < n) {m aux sig : List UInt8}
    (h : sign (be 66 d).toList m aux = some sig) : verify (xonly (d • generator)) m sig = true := by
  obtain ⟨key, hk, hv⟩ := sign_verifies h
  rw [publicKey_be h0 hn] at hk
  cases hk
  exact hv

/-- **The revocation key can sign from the two secrets.** A signature
libp521's signer makes with the revocation private key, computed from the
revocation basepoint secret and the per-commitment secret, verifies under
`revocation_pubkey` of the commitment whose point is `commitPoint secret`.
The signer can return `none`, at a zero nonce. -/
theorem revocation_signs {rb : Nat} {secret m aux sig : List UInt8}
    (h0 : 0 < revocationPriv H rb (commitScalar H secret))
    (h : sign (be 66 (revocationPriv H rb (commitScalar H secret))).toList m aux = some sig) :
    verify (xonly (revocationPub H (rb • generator) (commitPoint H secret))) m sig = true := by
  rw [← revocation_of_secret]
  exact sign_xonly h0 (Nat.mod_lt _ prime_n.pos) h

end

end Group

/-! ## The executable forms -/

/-- `tweak` on libp521's triples. -/
def tweakJ (P B : J) : Nat := H.toScalar ((pack P).toList ++ (pack B).toList) % n

/-- `derivePub` on libp521's triples. -/
def derivePubJ (B P : J) : J := plus [B, base (tweakJ H P B)]

/-- `derivePriv` with libp521's `base`. -/
def derivePrivJ (b : Nat) (P : J) : Nat := (b + tweakJ H P (base b)) % n

/-- `revocationPub` on libp521's triples. -/
def revocationPubJ (RB P : J) : J := plus [times (tweakJ H RB P) RB, times (tweakJ H P RB) P]

/-- `revocationPriv` with libp521's `base`. -/
def revocationPrivJ (rb pc : Nat) : Nat :=
  (rb * tweakJ H (base rb) (base pc) + pc * tweakJ H (base pc) (base rb)) % n

/-- `commitPoint` with libp521's `base`. -/
def commitPointJ (secret : List UInt8) : J := base (H.toScalar secret % n)

/-- A triple's 66-byte x-only key, as a script key. -/
def xonlyJ (q : J) : P521Key := ⟨(be 66 q.x).toList, by simp [be]⟩

section Bridge

noncomputable section

/-- `tweak` is below the group order. -/
theorem tweak_lt (P B : curve.Point) : tweak H P B < n := Nat.mod_lt _ prime_n.pos

/-- `tweakJ` is `tweak` on the affine encodings. -/
theorem tweakJ_eq (P B : curve.Point) : tweakJ H (affinePoint P) (affinePoint B) = tweak H P B := rfl

/-- **The executable `derivePub` is `derivePub`.** -/
theorem derivePubJ_eq (B P : curve.Point) :
    derivePubJ H (affinePoint B) (affinePoint P) = affinePoint (derivePub H B P) := by
  rw [derivePubJ, tweakJ_eq, base_affine _ (tweak_lt H P B), derivePub]
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    using plus_correct [B, tweak H P B • generator]

/-- **The executable `revocationPub` is `revocationPub`.** -/
theorem revocationPubJ_eq (RB P : curve.Point) :
    revocationPubJ H (affinePoint RB) (affinePoint P) = affinePoint (revocationPub H RB P) := by
  rw [revocationPubJ, tweakJ_eq, tweakJ_eq, times_correct, times_correct, revocationPub]
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    using plus_correct [tweak H RB P • RB, tweak H P RB • P]

/-- **The executable `derivePriv` is `derivePriv`** for a secret below `n`. -/
theorem derivePrivJ_eq {b : Nat} (hb : b < n) (P : curve.Point) :
    derivePrivJ H b (affinePoint P) = derivePriv H b P := by
  rw [derivePrivJ, base_affine _ hb, tweakJ_eq, derivePriv]

/-- **The executable `revocationPriv` is `revocationPriv`** for secrets
below `n`. -/
theorem revocationPrivJ_eq {rb pc : Nat} (hrb : rb < n) (hpc : pc < n) :
    revocationPrivJ H rb pc = revocationPriv H rb pc := by
  rw [revocationPrivJ, base_affine _ hrb, base_affine _ hpc, tweakJ_eq, tweakJ_eq, revocationPriv]

/-- `xonlyJ` is `xonly` on the affine encoding. -/
theorem xonlyJ_eq (P : curve.Point) : (xonlyJ (affinePoint P)).1 = xonly P := rfl

end

end Bridge

/-! ## The keys of one commitment -/

/-- One node's P-521 basepoints, as affine triples (KY1). -/
structure Basepoints where
  /-- `revocation_basepoint`. -/
  revocation : J
  /-- `delayed_payment_basepoint`. -/
  delayed : J
  /-- `htlc_basepoint`. -/
  htlc : J
  /-- `payment_basepoint`, used untweaked as `remotepubkey`. -/
  payment : J

/-- One node's keys that are fixed for the channel: its basepoints and its
fixed SHRINCS keys (KY3). -/
structure NodeKeys where
  /-- The P-521 basepoints. -/
  basepoints : Basepoints
  /-- `pq_revocation_key` (KY6). -/
  pqRevocation : ShrincsKey
  /-- `pq_delayed_key`. -/
  pqDelayed : ShrincsKey
  /-- `pq_payment_key` (KY11). -/
  pqPayment : ShrincsKey

/-- **The keys of one commitment's trees** (document 3), named from the
owner's side, from the two nodes' fixed keys, the owner's per-commitment
point and `per_commitment_hash`, and the two per-commitment SHRINCS HTLC
keys, which are inputs because SHRINCS key generation (KY8 to KY10) is not
modelled. -/
def commitKeys (owner signer : NodeKeys) (point : J) (hash : Hash256)
    (localPqHtlc remotePqHtlc : ShrincsKey) (toSelfDelay : LockValue) : CommitKeys where
  localDelayed := xonlyJ (derivePubJ H owner.basepoints.delayed point)
  revocation := xonlyJ (revocationPubJ H signer.basepoints.revocation point)
  remotePayment := xonlyJ signer.basepoints.payment
  localHtlc := xonlyJ (derivePubJ H owner.basepoints.htlc point)
  remoteHtlc := xonlyJ (derivePubJ H signer.basepoints.htlc point)
  localPqDelayed := owner.pqDelayed
  remotePqRevocation := signer.pqRevocation
  remotePqPayment := signer.pqPayment
  localPqHtlc := localPqHtlc
  remotePqHtlc := remotePqHtlc
  perCommitmentHash := hash
  toSelfDelay := toSelfDelay

/-- **KY3: the fixed SHRINCS keys do not depend on the commitment.** Two
commitments of one channel have the same `local_pq_delayed_key`,
`remote_pq_revocation_key` and `remote_pq_payment_key`, whatever their
points, hashes and HTLC keys. -/
theorem commitKeys_fixed (owner signer : NodeKeys) (p₁ p₂ : J) (h₁ h₂ : Hash256)
    (a₁ b₁ a₂ b₂ : ShrincsKey) (d : LockValue) :
    let k₁ := commitKeys H owner signer p₁ h₁ a₁ b₁ d
    let k₂ := commitKeys H owner signer p₂ h₂ a₂ b₂ d
    k₁.localPqDelayed = k₂.localPqDelayed ∧ k₁.remotePqRevocation = k₂.remotePqRevocation ∧
      k₁.remotePqPayment = k₂.remotePqPayment ∧ k₁.remotePayment = k₂.remotePayment :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **KY1 and KY2 for `revocation_pubkey`.** For a signer whose revocation
basepoint is `rb*G` and an owner whose per-commitment point is that of
`secret`, the revocation key of the commitment is the x-only key of the
revocation private key computed from `rb` and the secret. -/
theorem commitKeys_revocation (owner signer : NodeKeys) {rb : Nat}
    (hRB : signer.basepoints.revocation = affinePoint (rb • generator)) (secret : List UInt8)
    (hash : Hash256) (a b : ShrincsKey) (d : LockValue) :
    (commitKeys H owner signer (commitPointJ H secret) hash a b d).revocation.1 =
      xonly (revocationPriv H rb (commitScalar H secret) • generator) := by
  have hP : commitPointJ H secret = affinePoint (commitPoint H secret) :=
    base_affine _ (Nat.mod_lt _ prime_n.pos)
  rw [revocation_of_secret, commitKeys]
  simp only [hRB, hP, revocationPubJ_eq, xonlyJ_eq]

/-! ## The shachain (KY2) -/

/-- BOLT 3's `flip(B)`: alternate bit `B mod 8` of byte `B div 8`. -/
def flipBit (P : List UInt8) (B : Nat) : List UInt8 :=
  P.modify (B / 8) fun b => b ^^^ (1 <<< (B % 8)).toUInt8

/-- One step of BOLT 3's loop: if bit `B` of `I` is set, flip bit `B` and
hash. -/
def chainStep (I : Nat) (P : List UInt8) (B : Nat) : List UInt8 :=
  if I.testBit B then Sha256.sha256 (flipBit P B) else P

/-- BOLT 3's `derive_secret(base, bits, I)`: the steps for bits `bits - 1`
down to 0. -/
def deriveSecret (base : List UInt8) (bits I : Nat) : List UInt8 :=
  ((List.range bits).reverse).foldl (chainStep I) base

/-- BOLT 3's `generate_from_seed(seed, I)`: the steps for bits 47 down to
0. -/
def secretOf (seed : List UInt8) (I : Nat) : List UInt8 := deriveSecret seed 48 I

/-- `I` with its low `bits` bits cleared. -/
def prefixOf (I bits : Nat) : Nat := (I >>> bits) <<< bits

/-- The bits from `bits` to 47, highest first. -/
private def highBits (bits : Nat) : List Nat := ((List.range (48 - bits)).map (bits + ·)).reverse

private theorem range_split {bits : Nat} (h : bits ≤ 48) :
    (List.range 48).reverse = highBits bits ++ (List.range bits).reverse := by
  conv_lhs => rw [show 48 = bits + (48 - bits) by omega, List.range_add]
  simp [highBits, List.reverse_append]

private theorem testBit_prefix (I bits B : Nat) :
    (prefixOf I bits).testBit B = (decide (bits ≤ B) && I.testBit B) := by
  rw [prefixOf, Nat.testBit_shiftLeft]
  by_cases h : bits ≤ B
  · simp [h, Nat.testBit_shiftRight, Nat.add_sub_cancel' h]
  · simp [h]

private theorem fold_congr (I I' : Nat) (bs : List Nat) (P : List UInt8)
    (h : ∀ B ∈ bs, I.testBit B = I'.testBit B) :
    bs.foldl (chainStep I) P = bs.foldl (chainStep I') P := by
  induction bs generalizing P with
  | nil => rfl
  | cons B bs ih =>
    simp only [List.foldl_cons]
    rw [show chainStep I P B = chainStep I' P B by
      unfold chainStep; rw [h B (by simp)]]
    exact ih _ fun B' hB => h B' (by simp [hB])

private theorem fold_id (I : Nat) (bs : List Nat) (P : List UInt8)
    (h : ∀ B ∈ bs, I.testBit B = false) : bs.foldl (chainStep I) P = P := by
  induction bs generalizing P with
  | nil => rfl
  | cons B bs ih =>
    simp only [List.foldl_cons]
    rw [show chainStep I P B = P by unfold chainStep; rw [h B (by simp)]; rfl]
    exact ih _ fun B' hB => h B' (by simp [hB])

/-- **BOLT 3's compact storage rests on this.** For every seed, the secret
at index `I` is `deriveSecret` applied to the secret at the index with the
same bits from `bits` up and zeros below. -/
theorem generate_derive (seed : List UInt8) (I : Nat) {bits : Nat} (h : bits ≤ 48) :
    secretOf seed I = deriveSecret (secretOf seed (prefixOf I bits)) bits I := by
  unfold secretOf deriveSecret
  rw [range_split h, List.foldl_append, List.foldl_append]
  have hlo := fold_id (prefixOf I bits) (List.range bits).reverse
    ((highBits bits).foldl (chainStep (prefixOf I bits)) seed) (by
      intro B hB
      simp only [List.mem_reverse, List.mem_range] at hB
      rw [testBit_prefix]
      simp [show ¬ bits ≤ B by omega])
  have hhi := fold_congr I (prefixOf I bits) (highBits bits) seed (by
    intro B hB
    simp only [highBits, List.mem_reverse, List.mem_map, List.mem_range] at hB
    obtain ⟨j, -, rfl⟩ := hB
    rw [testBit_prefix]
    simp)
  rw [hlo, hhi]

/-- The shachain index of commitment number `k`: BOLT 3 starts at
`2^48 - 1` and counts down. -/
def chainIndex (k : Nat) : Nat := 2 ^ 48 - 1 - k

end PqChain.Ecc
