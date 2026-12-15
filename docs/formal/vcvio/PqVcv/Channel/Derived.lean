import PqVcv.Channel.Keys
import PqVcv.Channel.Instances

/-!
# Derived P-521 keys

The channel's P-521 keys other than the funding key are not drawn on their
own. KY1 derives `local_delayedpubkey`, `local_htlcpubkey` and
`remote_htlcpubkey` per commitment as BOLT 3 does: the basepoint `P` plus
`t * G`, where the tweak `t` is a hash of the per-commitment point and the
basepoint, and the private key is the basepoint secret plus `t`. These keys
are related to their basepoint by a public tweak, so neither
`PqVcv.Channel.channel_ecc` (one key) nor `PqVcv.Channel.Keys.channel_power`
(independent keys) covers them. This module reduces them to the basepoint,
in the related-key style: a forgery under a derived key gives a forgery
under the basepoint, with no loss.

## The laws of the tweak

`TweakLaws` states three laws of a Schnorr-style Σ-protocol under the
tweak `(pk, sk) ↦ (pk + t • g, sk + t)`: the commitment does not depend on
the key, the response shifts by `r * t` at challenge `r`, and a response `z`
verifies under the tweaked key exactly when `z - r * t` verifies under the
basepoint. `tweakLaws_normalized` proves them for libp521's
`P521.NormalizedSchnorr.sigma` at every field and group, and
`tweakLaws_p521` for its P-521 instance `rSigma`.

## The scheme and the reduction

`tweaked σ hr g M tw` is the Fiat-Shamir scheme of `σ` with the basepoint
as its key: a message `m` is signed and verified under the derived key
`pk + tw pk m • g`. The tweak is a function of the basepoint and the
message. That stands for the fact that the signed data fixes the derived
key: libp521's challenge hashes the public key, and a BIP 341 signature
hash commits to the script that holds the derived key. The typed game here
hashes the message, not the key, so the message must carry the tweak; that
the wire format makes this so is argued here and not proved. The forger
computes `tw pk m`, and VCVio does not count running time, so the bound
means something only when the tweak can be computed efficiently from the
basepoint and the message. In the channel the per-commitment point is
public, so the signer's message can carry it; that is argued, not
modeled.

`untweak adv` is the forger against the basepoint. It runs `adv`, and
answers each signing query `m` by asking its own signing oracle for `(c, z)`
on `m`, querying the challenge `r` at `(m, c)` and returning
`(c, z + r * tw pk m)`. On the forgery `(m, (c, z))` it queries `r` at
`(m, c)` and outputs `(m, (c, z - r * tw pk m))`. The query after each
signing query is at a point the signing oracle has just queried, and the
query for the forgery is at the point the verifier then queries, so each
pair sees one challenge.
`advantage_untweak` says the two advantages are equal, in the random
oracle model. The forger makes the adversary's `qS` signing queries and at
most `qH + qS + 1` hash queries (`signHashQueryBound_untweak`).

`channel_derived` is the channel game with the holder's derived keys: the
channel advantage is at most the EUF-CMA advantage of the named forger
`untweak (reduction r adv)` against the basepoint plus the collision term,
and libp521's reduction turns that forger into a discrete-logarithm solver
with the bound of `PqVcv.P521.channel_euf_cma` at `qH + qS + 1` hash
queries.

## What is not covered

* **The revocation key.** BOLT 3's `revocationpubkey` is
  `B * h1 + P * h2`, a multiplicative tweak of the revocation basepoint `B`
  by `h1` plus the per-commitment point. A forgery under it gives a
  signature under `B` whose challenge is `h1` times the hashed one, which is
  not a forgery in the EUF-CMA game. This module does not cover it;
  `PqVcv.Channel.Revocation` does, by relabelling the challenge oracle.
* **The hash to a scalar.** `tw` is a parameter. How the per-commitment point
  and the basepoint become the tweak is open point 3; the reduction computes
  the tweak and uses no other property of the hash.
* **x-only keys.** The derived key is the full point `pk + t • G` with secret
  `sk + t`. If a leaf holds the x-only form, a signer negates the key for
  about half of the tweaks; that normalization is not modeled. Negating the
  response and the commitment point together, whose x-only encoding is
  unchanged, should carry the reduction over, but it is not proved.
* **Several basepoints at once** are covered when they are independent:
  `channel_power_derived` is `Keys.channel_power` over `N` basepoints, each
  with its derived keys, with each of the `N` terms rewritten by
  `advantage_untweak`. A basepoint that signs untweaked, such as
  `payment_basepoint` as `remotepubkey`, is the case `tw pk m = 0`.
* The byte-level hash, as for `channel_ecc`.
-/

namespace PqVcv.Channel.Derived

open OracleSpec OracleComp SignatureAlg MeasureTheory
open scoped ENNReal

variable {F G C P : Type} [Field F] [AddCommGroup G] [Module F G] {rel : G → F → Bool}

/-- **The laws of an additive key tweak** for a Schnorr-style Σ-protocol whose
witness, challenge and response are field elements and whose public key is a
group element. Tweaking the key pair by `t` leaves the commitment alone,
shifts the response by `r * t`, and shifts what verifies by the same amount. -/
structure TweakLaws (σ : SigmaProtocol ProbComp G F C P F F rel) (g : G) : Prop where
  /-- The commitment does not depend on the key pair. -/
  commit_eq : ∀ pk sk pk' sk', σ.commit pk sk = σ.commit pk' sk'
  /-- The response under the tweaked key is the response under the basepoint
  plus `r * t`. -/
  respond_add : ∀ pk sk t e r, σ.respond (pk + t • g) (sk + t) e r = (· + r * t) <$> σ.respond pk sk e r
  /-- A response verifies under the tweaked key exactly when it, less `r * t`,
  verifies under the basepoint. -/
  verify_add : ∀ pk t x r z, σ.verify (pk + t • g) x r z = σ.verify pk x r (z - r * t)

variable (σ : SigmaProtocol ProbComp G F C P F F rel) (hr : GenerableRelation G F rel) (g : G)
  (M : Type) [DecidableEq M] [DecidableEq C] [SampleableType F] (tw : G → M → F)

/-- This is the challenge oracle of the Fiat-Shamir scheme. -/
abbrev Hs := (M × C →ₒ F)

/-- The Fiat-Shamir scheme of `σ` in the random oracle model. -/
abbrev Base := FiatShamir.inROM σ hr M

/-- **The derived-key scheme.** The key pair is the basepoint's; the message
`m` is signed and verified under the key tweaked by `tw pk m`. -/
def tweaked : SignatureAlg (OracleComp (unifSpec + Hs (C := C) (F := F) M)) M G F (C × F) where
  keygen := (Base σ hr M).keygen
  sign pk sk m := (Base σ hr M).sign (pk + tw pk m • g) (sk + tw pk m) m
  verify pk m s := (Base σ hr M).verify (pk + tw pk m • g) m s

/-- A query to the challenge oracle. -/
def hashQ (q : M × C) : OracleComp (unifSpec + Hs (C := C) (F := F) M) F :=
  HasQuery.query (spec := (M × C →ₒ F)) q

/-- This is the interface of a forger against the base scheme. -/
abbrev Iface := (unifSpec + Hs (C := C) (F := F) M) + (M →ₒ (C × F))

/-- The forger's answers to the adversary's queries: hash and uniform
queries pass through, and a signing query is answered by the base signing
oracle and shifted by the challenge times the tweak. -/
def untweakImpl (pk : G) : QueryImpl (Iface (C := C) (F := F) M) (OracleComp (Iface (C := C) (F := F) M)) where
  toFun
  | .inl t => query (spec := Iface (C := C) (F := F) M) (.inl t)
  | .inr m => do
      let s ← query (spec := Iface (C := C) (F := F) M) (.inr m)
      let r ← (liftM (hashQ (C := C) (F := F) M (m, s.1)) : OracleComp (Iface (C := C) (F := F) M) F)
      pure (s.1, s.2 + r * tw pk m)

variable {σ g M tw}

omit [Field F] in
/-- A second query at a point the oracle has answered returns the same
answer and leaves the cache as it is. -/
theorem hit_hashQ (q : M × C) (cache : (Hs (C := C) (F := F) M).QueryCache)
    {y : F × (Hs (C := C) (F := F) M).QueryCache}
    (hy : y ∈ support ((simulateQ (Hs (C := C) (F := F) M).romImpl (hashQ M q)).run cache)) :
    (simulateQ (Hs (C := C) (F := F) M).romImpl (hashQ M q)).run y.2 = pure y := by
  simp only [hashQ, roSim.simulateQ_HasQuery_query] at hy ⊢
  exact QueryImpl.withCaching_run_some _ (QueryImpl.withCaching_run_caches _ _ _ _ hy)

/-- **One signing query.** In the random oracle model, signing under the
tweaked key has the distribution of signing under the basepoint, querying
the challenge again, and shifting the response. -/
theorem sign_step (hl : TweakLaws σ g) (pk : G) (sk : F) (m : M) (cache : (Hs (C := C) (F := F) M).QueryCache)
    {γ : Type} [MeasurableSpace γ] (post : C × F → (Hs (C := C) (F := F) M).QueryCache → ProbComp γ) :
    𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl ((tweaked σ hr g M tw).sign pk sk m)).run cache >>=
        fun z => post z.1 z.2] =
      𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl ((Base σ hr M).sign pk sk m >>= fun s =>
          hashQ M (m, s.1) >>= fun r => pure (s.1, s.2 + r * tw pk m))).run cache >>=
        fun z => post z.1 z.2] := by
  simp only [tweaked, Base, FiatShamir, hashQ, bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, hl.respond_add pk sk]
  rw [hl.commit_eq (pk + tw pk m • g) (sk + tw pk m) pk sk]
  refine evalDist_bind_congr_of_support _ _ _ fun x _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun y hy => ?_
  have h := hit_hashQ (M := M) (m, x.1) cache hy
  simp only [hashQ] at h
  simp only [h, pure_bind, simulateQ_pure, StateT.run_pure]

/-- These are the messages of a signing log. -/
def msgs (log : QueryLog (M →ₒ (C × F))) : List M := log.map (·.1)

/-- **The adversary's run.** The adversary's run against the derived-key
signing oracle and its run through `untweakImpl` against the base signing
oracle give the same output, the same messages in the log and the same
cache, in distribution, before any continuation. -/
theorem run_untweak (hl : TweakLaws σ g) (pk : G) (sk : F) {α γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (Iface (C := C) (F := F) M) α) (cache : (Hs (C := C) (F := F) M).QueryCache)
    (post : α → List M → (Hs (C := C) (F := F) M).QueryCache → ProbComp γ) :
    𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl
        ((tweaked σ hr g M tw).runWithSigningOracle pk sk oa)).run cache >>=
        fun z => post z.1.1 (msgs z.1.2) z.2] =
      𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl
        ((Base σ hr M).runWithSigningOracle pk sk (simulateQ (untweakImpl M tw pk) oa))).run cache >>=
        fun z => post z.1.1 (msgs z.1.2) z.2] := by
  induction oa using OracleComp.inductionOn generalizing cache post with
  | pure a => simp [runWithSigningOracle]
  | query_bind t k ih =>
    rcases t with t | m
    · simp [runWithSigningOracle, untweakImpl] at ih ⊢
      exact evalDist_bind_congr_of_support _ _ _ fun x _ => ih x.1 x.2 post
    · simp [runWithSigningOracle, untweakImpl, signingOracle,
        PqVcv.Channel.Commute.writerT_run_liftM] at ih ⊢
      have hcons : ∀ (s : C × F) (l : QueryLog (M →ₒ (C × F))),
          msgs (M := M) (⟨m, s⟩ :: l) = m :: msgs l := fun _ _ => rfl
      simp only [hcons]
      refine (evalDist_bind_congr_of_support _ _ _ fun x _ =>
        ih x.1.1 x.1.2 x.2 fun b l c => post b (m :: l) c).trans ?_
      refine Eq.trans (sign_step hr hl pk sk m cache fun s c =>
        (simulateQ (Hs (C := C) (F := F) M).romImpl ((Base σ hr M).runWithSigningOracle pk sk
          (simulateQ (untweakImpl M tw pk) (k s)))).run c >>= fun a =>
            post a.1.1 (m :: msgs a.1.2) a.2) ?_
      simp [bind_assoc, runWithSigningOracle]
      rfl

omit [Field F] [DecidableEq M] [DecidableEq C] [SampleableType F] in
/-- Whether a message is in a log depends only on the log's messages, under
any decision procedure for equality. -/
theorem wasQueried_msgs [dM : DecidableEq M] (d : DecidableEq M) (log : QueryLog (M →ₒ (C × F)))
    (m : M) :
    @QueryLog.wasQueried _ (M →ₒ (C × F)) d log m = @decide (m ∈ msgs log)
      (@List.instDecidableMemOfLawfulBEq M (@instBEqOfDecidableEq M dM) _ m (msgs log)) := by
  rw [@QueryLog.wasQueried_eq_decide_mem_map_fst _ _ d]
  exact decide_eq_decide.mpr Iff.rfl

variable (g tw) in
/-- **The forger against the basepoint.** Run the derived-key adversary with
`untweakImpl`, then turn its forgery into one under the basepoint by
subtracting the challenge times the tweak. -/
def untweak (adv : UnforgeableAdversary (tweaked σ hr g M tw)) : UnforgeableAdversary (Base σ hr M) where
  main pk := do
    let out ← simulateQ (untweakImpl M tw pk) (adv.main pk)
    let r ← (liftM (hashQ (C := C) (F := F) M (out.1, out.2.1)) : OracleComp (Iface (C := C) (F := F) M) F)
    pure (out.1, (out.2.1, out.2.2 - r * tw pk out.1))

/-- **Derived keys reduce to the basepoint (random oracle model).** The
EUF-CMA advantage of an adversary against the derived-key scheme equals that
of the named forger `untweak adv` against the base scheme, given the laws of
the tweak. -/
theorem advantage_untweak (hl : TweakLaws σ g) (adv : UnforgeableAdversary (tweaked σ hr g M tw)) :
    unforgeableAdvantage (ProbCompRuntime.rom (Hs (C := C) (F := F) M)) adv =
      unforgeableAdvantage (ProbCompRuntime.rom (Hs (C := C) (F := F) M)) (untweak hr g tw adv) := by
  unfold unforgeableAdvantage
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  congr 1
  refine PqVcv.Channel.Keys.rom_bind_congr _ _ _ (fun k c => ?_) ∅
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, wasQueried_msgs]
  refine Eq.trans (run_untweak hr hl k.1 k.2 (adv.main k.1) c fun out l c' =>
    (simulateQ (Hs (C := C) (F := F) M).romImpl ((tweaked σ hr g M tw).verify k.1 out.1 out.2)).run c' >>=
      fun a_1 => (fun x => x.1) <$> (simulateQ (Hs (C := C) (F := F) M).romImpl
        (pure (!decide (out.1 ∈ l) && a_1.1))).run a_1.2) ?_
  simp [untweak, runWithSigningOracle, PqVcv.Channel.Commute.writerT_run_liftM, bind_assoc]
  refine evalDist_bind_congr_of_support _ _ _ fun x _ => ?_
  simp only [tweaked, Base, FiatShamir, hl.verify_add, simulateQ_bind, StateT.run_bind, map_bind,
    hashQ]
  refine evalDist_bind_congr_of_support _ _ _ fun a ha => ?_
  have h := hit_hashQ (M := M) (x.1.1.1, x.1.1.2.1) x.2 ha
  simp only [hashQ] at h
  simp only [h, pure_bind]

omit [Field F] [DecidableEq M] [DecidableEq C] [SampleableType F] in
/-- A challenge query is one hash query and no signing query. -/
theorem hashQ_bound [DecidableEq M] [DecidableEq C] (q : M × C) :
    IsQueryBoundP (liftM (hashQ (C := C) (F := F) M q) : OracleComp (Iface (C := C) (F := F) M) F)
      (· matches .inl (.inr _)) 1 ∧
    IsQueryBoundP (liftM (hashQ (C := C) (F := F) M q) : OracleComp (Iface (C := C) (F := F) M) F)
      (· matches .inr _) 0 := by
  have e : (liftM (hashQ (C := C) (F := F) M q) : OracleComp (Iface (C := C) (F := F) M) F) =
      query (spec := Iface (C := C) (F := F) M) (.inl (.inr q)) := rfl
  rw [e]
  exact ⟨(isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos,
    (isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h⟩

omit [SampleableType F] in
/-- **The forger's budget.** With `qS` signing and `qH` hash queries from the
adversary, the forger makes `qS` signing queries and at most `qH + qS + 1`
hash queries: one more per signing query and one for the forgery. -/
theorem signHashQueryBound_untweak (adv : UnforgeableAdversary (tweaked σ hr g M tw)) (pk : G)
    {qS qH : ℕ}
    (h : FiatShamir.signHashQueryBound (M := M) (Commit := C) (Chal := F) (S' := C × F)
      (oa := adv.main pk) qS qH) :
    FiatShamir.signHashQueryBound (M := M) (Commit := C) (Chal := F) (S' := C × F)
      (oa := (untweak hr g tw adv).main pk) qS (qH + qS + 1) := by
  constructor
  · have h1 := h.1.simulateQ_of_step (impl := untweakImpl M tw pk)
      (q := (· matches .inr _)) ?_ ?_
    · rw [show qS = qS + 0 by simp]
      exact isQueryBoundP_bind h1 fun out _ =>
        isQueryBoundP_bind_zero _ _ (hashQ_bound _).2 fun _ => trivial
    · rintro (t | m) ht
      · simp at ht
      · simp only [untweakImpl]
        rw [show 1 = 1 + 0 by simp]
        exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) fun s _ =>
          (hashQ_bound _).2
    · rintro (t | m) ht
      · simp [untweakImpl]
      · simp at ht
  · have h2 := (h.2.or h.1).simulateQ_of_step (impl := untweakImpl M tw pk)
      (q := (· matches .inl (.inr _))) ?_ ?_
    · refine (isQueryBoundP_bind (m := 1 + 0) h2 fun out _ =>
        isQueryBoundP_bind (hashQ_bound _).1 fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)
    · rintro ((n | q) | m) ht
      · simp at ht
      · simp [untweakImpl]
      · simp only [untweakImpl]
        rw [show 1 = 0 + 1 by simp]
        exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h) fun s _ =>
          (hashQ_bound _).1
    · rintro ((n | q) | m) ht
      · simp [untweakImpl]
      · simp at ht
      · simp at ht

section Schnorr

variable {F' G' C' : Type} [Field F'] [SampleableType F'] [AddCommGroup G'] [Module F' G']
  [DecidableEq G'] [SampleableType G'] (g' : G') (e' : P521.NormalizedSchnorr.Codec G' C')

/-- **The tweak laws for libp521's Schnorr Σ-protocol**, at every field and
group: the commitment ignores the key, the response is `k + c * sk`, and
verification checks `z • g = R + c • pk`. -/
theorem tweakLaws_normalized : TweakLaws (P521.NormalizedSchnorr.sigma F' g' e') g' where
  commit_eq _ _ _ _ := rfl
  respond_add pk sk t k c := by
    simp [P521.NormalizedSchnorr.sigma, mul_add, add_assoc]
  verify_add pk t x c z := by
    simp only [P521.NormalizedSchnorr.sigma, decide_eq_decide, sub_smul, mul_smul, smul_add]
    constructor <;> intro h
    · rw [h]; abel
    · rw [sub_eq_iff_eq_add] at h; rw [h]; abel

end Schnorr

section Ecc

open DiffieHellman P521.Spec.SchnorrCurve

noncomputable section

set_option maxRecDepth 6000

local instance : Fintype Point := Fintype.ofFinite _
local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : SampleableType Point := SampleableType.ofFintype _

/-- The tweak laws hold for libp521's P-521 Σ-protocol `rSigma`. -/
theorem tweakLaws_p521 : TweakLaws rSigma P521.Spec.generator :=
  tweakLaws_normalized _ _

/-- The holder's derived P-521 keys: libp521's Schnorr with the basepoint as
the key and the tweak `tw` read from the basepoint and the message. -/
abbrev EccDerived (tw : Point → P521.Bytes → Scalar) :=
  tweaked rSigma keyGen P521.Spec.generator P521.Bytes tw

/-- libp521's runtime is the random oracle model from the empty cache. The
two differ only in the decision procedure for equality on the oracle's
inputs. -/
theorem runtime_eq_rom :
    (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes) =
      ProbCompRuntime.rom (Hs (C := Option XOnly) (F := Scalar) P521.Bytes) := by
  have h : ∀ i₁ i₂ : DecidableEq (P521.Bytes × Option XOnly),
      @ProbCompRuntime.rom _ (P521.Bytes × Option XOnly →ₒ Scalar) i₁ (fun _ => inferInstance) ∅ =
        @ProbCompRuntime.rom _ (P521.Bytes × Option XOnly →ₒ Scalar) i₂ (fun _ => inferInstance) ∅ :=
    fun i₁ i₂ => by rw [Subsingleton.elim i₁ i₂]
  exact h _ _

/-- This is `advantage_untweak` at P-521. -/
theorem advantage_untweak_ecc (tw : Point → P521.Bytes → Scalar)
    (adv : UnforgeableAdversary (EccDerived tw)) :
    unforgeableAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        adv =
      unforgeableAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
        P521.Bytes) (untweak keyGen P521.Spec.generator tw adv) := by
  rw [runtime_eq_rom]
  exact advantage_untweak keyGen tweakLaws_p521 adv

/-- **The channel with derived P-521 keys (random oracle model, discrete
logarithm).** Let the channel adversary against the holder's derived keys
make, for every public key, at most `qS = updates * perUpdate + extra` signing
queries and `qH` hash queries. Then its advantage is at most the EUF-CMA
advantage `ε₀` of the named forger `untweak keyGen generator tw (reduction r
adv)` against P-521 under the basepoint, plus the probability that
`collisionFinder r adv` outputs a SHA-256 collision; and with
`qH' = qH + qS + 1` and `ε = ε₀ - qS (qS + qH') 2 / n`, libp521's reduction
solves the discrete logarithm on P-521 with probability at least
`ε (ε / (qH' + 1) - 1 / n)`. -/
theorem channel_derived {Ctx : Type} (tw : Point → P521.Bytes → Scalar)
    (r : Rule P521.Bytes Point (Option XOnly × Scalar) Ctx)
    (adv : Adversary (EccDerived tw) Ctx) (updates perUpdate extra qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := P521.Bytes) (Commit := Option XOnly)
      (Chal := Scalar) (S' := Option XOnly × Scalar) (oa := adv.main pk)
      (PqVcv.P521.channelSigns updates perUpdate extra) qH) :
    channelAdvantage r (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        adv ≤
      unforgeableAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
          P521.Bytes) (untweak keyGen P521.Spec.generator tw (reduction r adv)) +
        collisionAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
          P521.Bytes) (collisionFinder r adv) ∧
    let qS := PqVcv.P521.channelSigns updates perUpdate extra
    let qH' := qH + qS + 1
    let eps := unforgeableAdvantage
      (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        (untweak keyGen P521.Spec.generator tw (reduction r adv)) -
          ((qS : ℝ≥0∞) * (qS + qH') * (2 * (P521.Spec.n : ℝ≥0∞)⁻¹))
    eps * (eps / (qH' + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Scalar) ≤
      Pr{let x ← (dlogExperiment P521.Spec.generator (unnormalize (FiatShamir.cmaReduction rSigma
        keyGen P521.Bytes (P521.NormalizedSchnorr.simulator Scalar P521.Spec.generator codec)
          (untweak keyGen P521.Spec.generator tw (reduction r adv)) qH')))}[x = true] := by
  refine ⟨(channel_reduction r _ adv).trans ?_, ?_⟩
  · rw [advantage_untweak_ecc]
  · exact PqVcv.P521.channel_euf_cma _ updates perUpdate extra _ fun pk =>
      signHashQueryBound_untweak keyGen _ pk
        ⟨(isQueryBoundP_map_iff _ _ _).mpr (hQ pk).1, (isQueryBoundP_map_iff _ _ _).mpr (hQ pk).2⟩

/-- **Several basepoints, each with derived keys (random oracle model).** For
a rule over `N` independent basepoints, each signing under the keys derived
from it by `tw`, the channel advantage is at most the sum over `i < N` of the
EUF-CMA advantages against P-521 of the named forgers
`untweak (embed (EccDerived tw) i (reduction r adv))`, plus the collision
term. This is `Keys.channel_power` with each term rewritten by
`advantage_untweak`. Applying libp521's reduction to each term, as
`channel_derived` does for one basepoint, is not stated as a theorem. -/
theorem channel_power_derived {Ctx : Type} (tw : Point → P521.Bytes → Scalar) {N : ℕ}
    (r : Rule (Fin N × P521.Bytes) (Fin N → Point) (Option XOnly × Scalar) Ctx)
    (adv : Adversary (Keys.power (EccDerived tw) N) Ctx) :
    channelAdvantage r (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        adv ≤
      ∑ i, unforgeableAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
          P521.Bytes) (untweak keyGen P521.Spec.generator tw
            (Keys.embed (EccDerived tw) i (reduction r adv))) +
        collisionAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
          P521.Bytes) (collisionFinder r adv) := by
  rw [runtime_eq_rom]
  exact (Keys.channel_power _ r adv).trans (add_le_add_left
    (Finset.sum_le_sum fun i _ => (advantage_untweak keyGen tweakLaws_p521 _).le) _)

/-- **`Resample` for libp521's P-521 Schnorr**, from `Keys.resample_rom`. -/
theorem resample_ecc (N : ℕ) : Keys.Resample
    (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes) EccScheme N := by
  rw [runtime_eq_rom]
  exact Keys.resample_rom _

end

end Ecc

section Pq

open SLHDSA SLHDSA.Security SLHDSA.Concrete PqVcv.Shrincs.Stateless

/-- **`Resample` for the stateless path of SHRINCS**, from `Keys.resample_rom`.
Its key generation queries the random oracle to compute the root. -/
theorem resample_pq (e : core.SkSeed ≃ core.Y) (optRand : PublicKeyCore core → ProbComp core.Y)
    (pkSeedDist : ProbComp core.PkSeed) (N : ℕ) :
    Keys.Resample (ProbCompRuntime.rom (hashSpec core)) (PqScheme e optRand pkSeedDist) N :=
  Keys.resample_rom _

end Pq

end PqVcv.Channel.Derived
