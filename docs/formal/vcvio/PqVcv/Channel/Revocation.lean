import PqVcv.Channel.Derived
import VCVio.OracleComp.QueryTracking.RandomOracle.AnswerRelabel

/-!
# The revocation key

BOLT 3's `revocationpubkey` is `B * h1 + P * h2`, where `B` is the holder's
revocation basepoint, `P` the counterparty's per-commitment point,
`h1 = SHA256(B ‖ P)` and `h2 = SHA256(P ‖ B)`. Its secret is
`b * h1 + p * h2`, which the holder can compute once the counterparty
reveals the per-commitment secret `p` on revocation. The key is an affine
tweak of the basepoint: a multiplicative tweak `u = h1` and an additive
tweak `t = p * h2`. `PqVcv.Channel.Derived` covers additive tweaks only,
since there a forgery under the derived key is a forgery under the basepoint
with the same challenge. With a multiplicative tweak it is not: a signature
`(R, z)` under `u • B + t • G` at challenge `c` gives
`(z - c * t) • G = R + (c * u) • B`, a signature under `B` at challenge
`c * u`, which the EUF-CMA game does not accept.

This module closes the gap in the random oracle model by relabelling the
challenge oracle. The forger against the basepoint answers the adversary's
challenge query at `(m, R)` with `H(m, R) / u`, where `H` is its own oracle
and `u` the multiplicative tweak of the key `m` is signed under. Since
`u ≠ 0`, dividing by `u` is a bijection of the scalars, so the adversary
sees a random oracle (VCVio's `RandomOracleAnswerRelabel.world_step`). A
forgery at the adversary's challenge `c = H(m, R) / u` satisfies
`(z - c * t) • G = R + H(m, R) • B`, a forgery under `B` with the
challenge the base game computes. Signing queries are answered the same
way in reverse: a base signature `(R, z)` with `z = k + H(m, R) * b`
becomes `(R, z + c * t)`, a signature under the derived key at challenge `c`.

## The laws

`AffineLaws` states the laws of the tweak `(pk, sk) ↦ (u • pk + t • g, u * sk + t)`
for a Schnorr-style Σ-protocol: the commitment does not depend on the key,
the response at challenge `r` under the tweaked key is the response at
challenge `r * u` under the basepoint plus `r * t`, and a response `z`
verifies at challenge `r` under the tweaked key exactly when `z - r * t`
verifies at challenge `r * u` under the basepoint. `affineLaws_normalized`
proves them for libp521's `P521.NormalizedSchnorr.sigma`, and
`affineLaws_p521` for its P-521 instance. With `u = 1` they are the laws of
`PqVcv.Channel.Derived.TweakLaws`.

## The reduction

`affine σ hr g M mu tw` is the Fiat-Shamir scheme of `σ` whose message `m`
is signed and verified under `mu pk m • pk + tw pk m • g`. `unaffine adv` is
the forger against the basepoint. `advantage_unaffine` says that its
advantage equals the adversary's, in the random oracle model, and
`signHashQueryBound_unaffine` that it makes the adversary's signing queries
and at most `qH + qS + 1` hash queries, as `untweak` does.
`channel_revocation` puts this in the channel game and composes it with
libp521's reduction to discrete logarithm.

## What the model assumes

* **The multiplicative tweak is a unit.** `mu` takes values in the units of
  the scalar field, so `h1 = 0` is excluded by the type. BOLT 3's `h1` is a
  SHA-256 output read as a scalar; that it is never zero is a property the
  hash to a scalar must have (open point 3), not one proved here.
* **The reduction computes the tweaks.** The forger computes `mu pk m` and
  `tw pk m` from the basepoint and the signed message, as in
  `PqVcv.Channel.Derived`, and VCVio does not count running time. The
  additive tweak of the revocation key is `p * h2`, which needs the
  per-commitment secret `p`. The theorems hold for every `tw`, but the bound
  means something only when the tweaks can be computed efficiently from the
  basepoint and the message, which for `p * h2` is after the counterparty
  revealed `p`. Before that, computing `p * h2` from the per-commitment
  point is a discrete logarithm, so for spends before revocation the bound
  is vacuous; they are not excluded from the game. This reading is argued,
  not proved. That the signed message determines `p`, `h1` and
  `h2` stands for the signature hash committing to the script that holds the
  key, and is argued, not proved.
* The byte-level hash and x-only keys, as for `PqVcv.Channel.Derived`.
-/

namespace PqVcv.Channel.Revocation

open OracleSpec OracleComp SignatureAlg MeasureTheory PqVcv.Channel.Derived
open OracleComp.RandomOracleAnswerRelabel
open scoped ENNReal

variable {F G C P : Type} [Field F] [AddCommGroup G] [Module F G] {rel : G → F → Bool}

/-- **The laws of an affine key tweak** for a Schnorr-style Σ-protocol whose
witness, challenge and response are field elements and whose public key is a
group element. Tweaking the key pair by a unit `u` and a scalar `t` leaves the
commitment alone, turns the response at challenge `r` into the basepoint's
response at challenge `r * u` plus `r * t`, and turns what verifies in the
same way. -/
structure AffineLaws (σ : SigmaProtocol ProbComp G F C P F F rel) (g : G) : Prop where
  /-- The commitment does not depend on the key pair. -/
  commit_eq : ∀ pk sk pk' sk', σ.commit pk sk = σ.commit pk' sk'
  /-- The response under the tweaked key at challenge `r` is the response under
  the basepoint at challenge `r * u`, plus `r * t`. -/
  respond_affine : ∀ pk sk (u : Fˣ) t e r,
    σ.respond ((u : F) • pk + t • g) ((u : F) * sk + t) e r =
      (· + r * t) <$> σ.respond pk sk e (r * u)
  /-- A response verifies at challenge `r` under the tweaked key exactly when it,
  less `r * t`, verifies at challenge `r * u` under the basepoint. -/
  verify_affine : ∀ pk (u : Fˣ) t x r z,
    σ.verify ((u : F) • pk + t • g) x r z = σ.verify pk x (r * u) (z - r * t)

variable (σ : SigmaProtocol ProbComp G F C P F F rel) (hr : GenerableRelation G F rel) (g : G)
  (M : Type) [DecidableEq M] [DecidableEq C] [SampleableType F]
  (mu : G → M → Fˣ) (tw : G → M → F)

/-- The key a message is signed under: the basepoint scaled by `mu pk m` plus
`tw pk m` times the generator. -/
def derivedKey (pk : G) (m : M) : G := (mu pk m : F) • pk + tw pk m • g

/-- **The scheme with affinely tweaked keys.** The key pair is the basepoint's;
the message `m` is signed and verified under `derivedKey g M mu tw pk m`. -/
def affine : SignatureAlg (OracleComp (unifSpec + Hs (C := C) (F := F) M)) M G F (C × F) where
  keygen := (Base σ hr M).keygen
  sign pk sk m := (Base σ hr M).sign (derivedKey g M mu tw pk m) ((mu pk m : F) * sk + tw pk m) m
  verify pk m s := (Base σ hr M).verify (derivedKey g M mu tw pk m) m s

/-- The relabelling of the challenge oracle under basepoint `pk`: the adversary's
answer `c` at `(m, R)` corresponds to the base oracle's answer `c * mu pk m`. -/
def relab (pk : G) : ∀ q : M × C, (Hs (C := C) (F := F) M).Range q ≃ (Hs (C := C) (F := F) M).Range q :=
  fun q => Units.mulRight (mu pk q.1)

/-- A challenge query relabelled under `pk`: the base oracle's answer at `q`
divided by `mu pk q.1`. -/
def relabQ (pk : G) (q : M × C) : OracleComp (unifSpec + Hs (C := C) (F := F) M) F :=
  QueryImpl.relabel (worldAnswers (relab M mu pk)) (.inr q)

/-- The forger's answers to the adversary's queries: uniform queries pass
through, challenge queries are relabelled, and a signing query is answered by
the base signing oracle, with the response shifted by the relabelled
challenge times the additive tweak. -/
def unaffineImpl (pk : G) :
    QueryImpl (Iface (C := C) (F := F) M) (OracleComp (Iface (C := C) (F := F) M)) where
  toFun
  | .inl t => liftM (QueryImpl.relabel (worldAnswers (relab M mu pk)) t)
  | .inr m => do
      let s ← query (spec := Iface (C := C) (F := F) M) (.inr m)
      let c ← (liftM (relabQ M mu pk (m, s.1)) : OracleComp (Iface (C := C) (F := F) M) F)
      pure (s.1, s.2 + c * tw pk m)

/-- **The forger against the basepoint.** Run the adversary with
`unaffineImpl`, then turn its forgery into one under the basepoint by
subtracting the relabelled challenge times the additive tweak. -/
def unaffine (adv : UnforgeableAdversary (affine σ hr g M mu tw)) :
    UnforgeableAdversary (Base σ hr M) where
  main pk := do
    let out ← simulateQ (unaffineImpl M mu tw pk) (adv.main pk)
    let c ← (liftM (relabQ M mu pk (out.1, out.2.1)) : OracleComp (Iface (C := C) (F := F) M) F)
    pure (out.1, (out.2.1, out.2.2 - c * tw pk out.1))

variable {σ g M mu tw}

/-- **One relabelled query.** In the random oracle model, a query relabelled
under `pk` from the image of a cache has the distribution of the plain query
from the cache, with the final cache mapped. -/
theorem relabel_step {γ : Type} [MeasurableSpace γ] (pk : G)
    (t : (unifSpec + Hs (C := C) (F := F) M).Domain) (cache : (Hs (C := C) (F := F) M).QueryCache)
    (post : (unifSpec + Hs (C := C) (F := F) M).Range t × (Hs (C := C) (F := F) M).QueryCache →
      ProbComp γ) :
    𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl
        (QueryImpl.relabel (worldAnswers (relab M mu pk)) t)).run
        (QueryCache.mapAnswers (fun q => relab M mu pk q) cache) >>= post] =
      𝒟[((Hs (C := C) (F := F) M).romImpl t).run cache >>= fun z =>
        post (z.1, QueryCache.mapAnswers (fun q => relab M mu pk q) z.2)] := by
  have h := ((world_step (relab M mu pk) t cache).bind_left post).evalDist_eq
  simpa only [bind_map_left, Prod.map, id_eq] using h

/-- A relabelled challenge query at a point the cache holds returns the
stored answer, read back, and leaves the mapped cache as it is. -/
theorem relabQ_hit (pk : G) (q : M × C) (cache : (Hs (C := C) (F := F) M).QueryCache) {c : F}
    (h : cache q = some c) :
    (simulateQ (Hs (C := C) (F := F) M).romImpl (relabQ M mu pk q)).run
        (QueryCache.mapAnswers (fun q => relab M mu pk q) cache) =
      pure (c, QueryCache.mapAnswers (fun q => relab M mu pk q) cache) := by
  have h' : (QueryCache.mapAnswers (fun q => relab M mu pk q) cache) q = some (relab M mu pk q c) := by
    simp [h]
  simp only [relabQ, QueryImpl.relabel_apply, worldAnswers, simulateQ_map, StateT.run_map]
  rw [simulateQ_spec_query, OracleSpec.romImpl_apply_inr, randomOracle.run_eq, h']
  simp

/-- A relabelled challenge query, from the image of a cache, has the
distribution of the plain challenge query from the cache, with the final cache
mapped. -/
theorem relabQ_step {γ : Type} [MeasurableSpace γ] (pk : G) (q : M × C)
    (cache : (Hs (C := C) (F := F) M).QueryCache)
    (post : F × (Hs (C := C) (F := F) M).QueryCache → ProbComp γ) :
    𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl (relabQ M mu pk q)).run
        (QueryCache.mapAnswers (fun q => relab M mu pk q) cache) >>= post] =
      𝒟[((Hs (C := C) (F := F) M).randomOracle q).run cache >>= fun z =>
        post (z.1, QueryCache.mapAnswers (fun q => relab M mu pk q) z.2)] :=
  relabel_step pk (.inr q) cache post

/-- A plain challenge query is the relabelled query with its answer mapped back
through the relabelling. -/
theorem query_eq_relabQ (pk : G) (q : M × C) :
    (HasQuery.query (spec := (M × C →ₒ F)) (m := OracleComp (unifSpec + Hs (C := C) (F := F) M))
      q : OracleComp (unifSpec + Hs (C := C) (F := F) M) F) =
      (relab M mu pk q) <$> relabQ M mu pk q := by
  simp only [relabQ, QueryImpl.relabel_apply, worldAnswers, Functor.map_map,
    Equiv.apply_symm_apply, id_map']
  rfl

/-- After a challenge query, the cache holds its answer at the queried point. -/
theorem randomOracle_caches (q : M × C) (cache : (Hs (C := C) (F := F) M).QueryCache)
    {y : F × (Hs (C := C) (F := F) M).QueryCache}
    (hy : y ∈ support (((Hs (C := C) (F := F) M).randomOracle q).run cache)) :
    y.2 q = some y.1 :=
  QueryImpl.withCaching_run_caches _ _ _ _ hy

/-- **One signing query.** In the random oracle model, signing under the
derived key from a cache has the distribution of signing under the basepoint
from the mapped cache, querying the relabelled challenge again, and shifting
the response by it times the additive tweak. -/
theorem sign_step (hl : AffineLaws σ g) (pk : G) (sk : F) (m : M)
    (cache : (Hs (C := C) (F := F) M).QueryCache) {γ : Type} [MeasurableSpace γ]
    (post : C × F → (Hs (C := C) (F := F) M).QueryCache → ProbComp γ) :
    𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl ((affine σ hr g M mu tw).sign pk sk m)).run
        cache >>= fun z => post z.1 (QueryCache.mapAnswers (fun q => relab M mu pk q) z.2)] =
      𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl ((Base σ hr M).sign pk sk m >>= fun s =>
          relabQ M mu pk (m, s.1) >>= fun c => pure (s.1, s.2 + c * tw pk m))).run
          (QueryCache.mapAnswers (fun q => relab M mu pk q) cache) >>= fun z => post z.1 z.2] := by
  simp only [affine, derivedKey, Base, FiatShamir, bind_assoc, pure_bind, simulateQ_bind,
    StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left,
    hl.respond_affine pk sk]
  rw [hl.commit_eq ((mu pk m : F) • pk + tw pk m • g) ((mu pk m : F) * sk + tw pk m) pk sk]
  refine evalDist_bind_congr_of_support _ _ _ fun x _ => ?_
  conv_rhs => rw [query_eq_relabQ (mu := mu) pk (m, x.1)]
  simp only [simulateQ_map, StateT.run_map, bind_map_left]
  rw [relabQ_step pk (m, x.1) cache, roSim.simulateQ_HasQuery_query]
  refine evalDist_bind_congr_of_support _ _ _ fun y hy => ?_
  simp only [relabQ_hit pk (m, x.1) y.2 (randomOracle_caches (m, x.1) cache hy), pure_bind,
    simulateQ_pure, StateT.run_pure]
  simp only [relab, Units.mulRight_apply]

/-- **The adversary's run.** The adversary's run against the derived-key
signing oracle from a cache, and its run through `unaffineImpl` against the
base signing oracle from the mapped cache, give the same output, the same
messages in the log and the mapped final cache, in distribution, before any
continuation. -/
theorem run_unaffine (hl : AffineLaws σ g) (pk : G) (sk : F) {α γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (Iface (C := C) (F := F) M) α) (cache : (Hs (C := C) (F := F) M).QueryCache)
    (post : α → List M → (Hs (C := C) (F := F) M).QueryCache → ProbComp γ) :
    𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl
        ((affine σ hr g M mu tw).runWithSigningOracle pk sk oa)).run cache >>=
        fun z => post z.1.1 (msgs z.1.2) (QueryCache.mapAnswers (fun q => relab M mu pk q) z.2)] =
      𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl
        ((Base σ hr M).runWithSigningOracle pk sk (simulateQ (unaffineImpl M mu tw pk) oa))).run
          (QueryCache.mapAnswers (fun q => relab M mu pk q) cache) >>=
        fun z => post z.1.1 (msgs z.1.2) z.2] := by
  induction oa using OracleComp.inductionOn generalizing cache post with
  | pure a => simp [runWithSigningOracle]
  | query_bind t k ih =>
    rcases t with t | m
    · simp [runWithSigningOracle, unaffineImpl, PqVcv.Channel.Commute.writerT_run_liftM,
        -QueryImpl.relabel_apply] at ih ⊢
      rw [relabel_step]
      exact evalDist_bind_congr_of_support _ _ _ fun x _ => ih x.1 x.2 post
    · simp [runWithSigningOracle, unaffineImpl, signingOracle,
        PqVcv.Channel.Commute.writerT_run_liftM, -QueryImpl.relabel_apply] at ih ⊢
      have hcons : ∀ (s : C × F) (l : QueryLog (M →ₒ (C × F))),
          msgs (M := M) (⟨m, s⟩ :: l) = m :: msgs l := fun _ _ => rfl
      simp only [hcons]
      refine (evalDist_bind_congr_of_support _ _ _ fun x _ =>
        ih x.1.1 x.1.2 x.2 fun b l c => post b (m :: l) c).trans ?_
      refine Eq.trans (sign_step hr hl pk sk m cache fun s c =>
        (simulateQ (Hs (C := C) (F := F) M).romImpl ((Base σ hr M).runWithSigningOracle pk sk
          (simulateQ (unaffineImpl M mu tw pk) (k s)))).run c >>= fun a =>
            post a.1.1 (m :: msgs a.1.2) a.2) ?_
      simp [bind_assoc, runWithSigningOracle, -QueryImpl.relabel_apply]
      rfl

/-- A plain challenge query at a point the cache holds, from the mapped cache,
returns the mapped answer. -/
theorem randomOracle_hit (pk : G) (q : M × C) (cache : (Hs (C := C) (F := F) M).QueryCache)
    {c : F} (h : cache q = some c) :
    ((Hs (C := C) (F := F) M).randomOracle q).run
        (QueryCache.mapAnswers (fun q => relab M mu pk q) cache) =
      pure (c * (mu pk q.1 : F), QueryCache.mapAnswers (fun q => relab M mu pk q) cache) := by
  rw [randomOracle.run_eq]
  simp [h, relab]

/-- **The verification.** In the random oracle model, verifying under the
derived key from a cache has the distribution of querying the relabelled
challenge from the mapped cache and verifying under the basepoint with the
response shifted back. -/
theorem verify_step (hl : AffineLaws σ g) (pk : G) (m : M) (sig : C × F)
    (cache : (Hs (C := C) (F := F) M).QueryCache) {γ : Type} [MeasurableSpace γ]
    (post : Bool → (Hs (C := C) (F := F) M).QueryCache → ProbComp γ) :
    𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl ((affine σ hr g M mu tw).verify pk m sig)).run
        cache >>= fun z => post z.1 (QueryCache.mapAnswers (fun q => relab M mu pk q) z.2)] =
      𝒟[(simulateQ (Hs (C := C) (F := F) M).romImpl (relabQ M mu pk (m, sig.1) >>= fun c =>
          (Base σ hr M).verify pk m (sig.1, sig.2 - c * tw pk m))).run
          (QueryCache.mapAnswers (fun q => relab M mu pk q) cache) >>= fun z => post z.1 z.2] := by
  simp only [affine, derivedKey, Base, FiatShamir, bind_assoc, pure_bind, simulateQ_bind,
    StateT.run_bind, simulateQ_pure, StateT.run_pure]
  rw [relabQ_step pk (m, sig.1) cache, roSim.simulateQ_HasQuery_query]
  refine evalDist_bind_congr_of_support _ _ _ fun y hy => ?_
  simp only [randomOracle_hit pk (m, sig.1) y.2 (randomOracle_caches (m, sig.1) cache hy),
    pure_bind, hl.verify_affine]

/-- **Affinely tweaked keys reduce to the basepoint (random oracle model).**
The EUF-CMA advantage of an adversary against the scheme with affinely
tweaked keys equals that of the named forger `unaffine adv` against the base
scheme, given the laws of the tweak. -/
theorem advantage_unaffine (hl : AffineLaws σ g) (adv : UnforgeableAdversary (affine σ hr g M mu tw)) :
    unforgeableAdvantage (ProbCompRuntime.rom (Hs (C := C) (F := F) M)) adv =
      unforgeableAdvantage (ProbCompRuntime.rom (Hs (C := C) (F := F) M))
        (unaffine σ hr g M mu tw adv) := by
  unfold unforgeableAdvantage
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  congr 1
  simp only [unforgeableExperiment, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind,
    simulateQ_pure, StateT.run_pure, map_pure]
  have hkB : (simulateQ (Hs (C := C) (F := F) M).romImpl (Base σ hr M).keygen).run ∅ =
      (fun k => (k, ∅)) <$> hr.gen := by
    simp only [Base, FiatShamir]
    exact OracleSpec.simulateQ_romImpl_liftM_run _ _
  have hkA : (simulateQ (Hs (C := C) (F := F) M).romImpl (affine σ hr g M mu tw).keygen).run ∅ =
      (fun k => (k, ∅)) <$> hr.gen := hkB
  rw [hkA, hkB, bind_map_left, bind_map_left]
  refine evalDist_bind_congr_of_support _ _ _ fun k _ => ?_
  refine (evalDist_bind_congr_of_support _ _ _ fun a1 _ =>
    verify_step (mu := mu) (tw := tw) hr hl k.1 a1.1.1.1 a1.1.1.2 a1.2
      (fun v _ => pure (!@QueryLog.wasQueried _ _ (fun a b => Classical.propDecidable (a = b))
        a1.1.2 a1.1.1.1 && v))).trans ?_
  simp only [wasQueried_msgs]
  rw [← QueryCache.mapAnswers_empty (fun q => relab M mu k.1 q)]
  refine (run_unaffine hr hl k.1 k.2 (adv.main k.1) ∅ fun out l c =>
    (simulateQ (Hs (C := C) (F := F) M).romImpl (relabQ M mu k.1 (out.1, out.2.1) >>= fun c =>
      (Base σ hr M).verify k.1 out.1 (out.2.1, out.2.2 - c * tw k.1 out.1))).run c >>= fun z =>
        pure (!decide (out.1 ∈ l) && z.1)).trans ?_
  simp [unaffine, runWithSigningOracle, PqVcv.Channel.Commute.writerT_run_liftM, bind_assoc,
    -QueryImpl.relabel_apply]

/-- A lifted relabelled query is one query of the forger's interface, read
back through the relabelling. -/
theorem relabel_lift_eq (pk : G) (t : (unifSpec + Hs (C := C) (F := F) M).Domain) :
    (liftM (QueryImpl.relabel (worldAnswers (relab M mu pk)) t) :
      OracleComp (Iface (C := C) (F := F) M) _) =
      (worldAnswers (relab M mu pk) t).symm <$>
        query (spec := Iface (C := C) (F := F) M) (.inl t) := by
  simp only [QueryImpl.relabel_apply, liftM_map]
  rfl

/-- A relabelled challenge query is one hash query and no signing query. -/
theorem relabQ_bound (pk : G) (q : M × C) :
    IsQueryBoundP (liftM (relabQ M mu pk q) : OracleComp (Iface (C := C) (F := F) M) F)
      (· matches .inl (.inr _)) 1 ∧
    IsQueryBoundP (liftM (relabQ M mu pk q) : OracleComp (Iface (C := C) (F := F) M) F)
      (· matches .inr _) 0 := by
  have e := relabel_lift_eq (mu := mu) pk (.inr q)
  simp only [relabQ] at e ⊢
  rw [e, isQueryBoundP_map_iff, isQueryBoundP_map_iff]
  exact ⟨(isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos,
    (isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h⟩

/-- **The forger's budget.** With `qS` signing and `qH` hash queries from the
adversary, the forger makes `qS` signing queries and at most `qH + qS + 1`
hash queries: one more per signing query and one for the forgery. -/
theorem signHashQueryBound_unaffine (adv : UnforgeableAdversary (affine σ hr g M mu tw)) (pk : G)
    {qS qH : ℕ}
    (h : FiatShamir.signHashQueryBound (M := M) (Commit := C) (Chal := F) (S' := C × F)
      (oa := adv.main pk) qS qH) :
    FiatShamir.signHashQueryBound (M := M) (Commit := C) (Chal := F) (S' := C × F)
      (oa := (unaffine σ hr g M mu tw adv).main pk) qS (qH + qS + 1) := by
  constructor
  · have h1 := h.1.simulateQ_of_step (impl := unaffineImpl M mu tw pk)
      (q := (· matches .inr _)) ?_ ?_
    · rw [show qS = qS + 0 by simp]
      exact isQueryBoundP_bind h1 fun out _ =>
        isQueryBoundP_bind_zero _ _ (relabQ_bound _ _).2 fun _ => trivial
    · rintro (t | m) ht
      · simp at ht
      · simp only [unaffineImpl]
        rw [show 1 = 1 + 0 by simp]
        exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) fun s _ =>
          isQueryBoundP_bind_zero _ _ (relabQ_bound _ _).2 fun _ => trivial
    · rintro (t | m) ht
      · simp only [unaffineImpl]
        rw [relabel_lift_eq, isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h
      · simp at ht
  · have h2 := (h.2.or h.1).simulateQ_of_step (impl := unaffineImpl M mu tw pk)
      (q := (· matches .inl (.inr _))) ?_ ?_
    · refine (isQueryBoundP_bind (m := 1 + 0) h2 fun out _ =>
        isQueryBoundP_bind (relabQ_bound _ _).1 fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)
    · rintro ((n | q) | m) ht
      · simp at ht
      · simp only [unaffineImpl]
        rw [relabel_lift_eq, isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
      · simp only [unaffineImpl]
        rw [show 1 = 0 + 1 by simp]
        exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h) fun s _ =>
          (isQueryBoundP_bind (m := 0) (relabQ_bound _ _).1 fun _ _ => isQueryBoundP_pure _ _ _).mono
            (by omega)
    · rintro ((n | q) | m) ht
      · simp only [unaffineImpl]
        rw [relabel_lift_eq, isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h
      · simp at ht
      · simp at ht

section Schnorr

variable {F' G' C' : Type} [Field F'] [SampleableType F'] [AddCommGroup G'] [Module F' G']
  [DecidableEq G'] [SampleableType G'] (g' : G') (e' : P521.NormalizedSchnorr.Codec G' C')

/-- **The affine tweak laws for libp521's Schnorr Σ-protocol**, at every field
and group: the commitment ignores the key, the response is `k + c * sk`, and
verification checks `z • g = R + c • pk`. -/
theorem affineLaws_normalized : AffineLaws (P521.NormalizedSchnorr.sigma F' g' e') g' where
  commit_eq _ _ _ _ := rfl
  respond_affine pk sk u t k c := by
    simp only [P521.NormalizedSchnorr.sigma, map_pure]
    congr 1
    ring
  verify_affine pk u t x c z := by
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

/-- The affine tweak laws hold for libp521's P-521 Σ-protocol `rSigma`. -/
theorem affineLaws_p521 : AffineLaws rSigma P521.Spec.generator :=
  affineLaws_normalized _ _

/-- The holder's revocation keys: libp521's Schnorr with the revocation
basepoint as the key, signing a message `m` under
`mu B m • B + tw B m • G`. For BOLT 3's `revocationpubkey`, `mu B m` is
`h1 = SHA256(B ‖ P)` and `tw B m` is `p * h2` with `h2 = SHA256(P ‖ B)`,
where `P` and `p` are the per-commitment point and secret the message is
signed for. -/
abbrev EccRevocation (mu : Point → P521.Bytes → Scalarˣ) (tw : Point → P521.Bytes → Scalar) :=
  affine rSigma keyGen P521.Spec.generator P521.Bytes mu tw

/-- This is `advantage_unaffine` at P-521. -/
theorem advantage_unaffine_ecc (mu : Point → P521.Bytes → Scalarˣ)
    (tw : Point → P521.Bytes → Scalar) (adv : UnforgeableAdversary (EccRevocation mu tw)) :
    unforgeableAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        adv =
      unforgeableAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
        P521.Bytes) (unaffine rSigma keyGen P521.Spec.generator P521.Bytes mu tw adv) := by
  rw [runtime_eq_rom]
  exact advantage_unaffine keyGen affineLaws_p521 adv

/-- **The channel with the revocation key (random oracle model, discrete
logarithm).** Let the channel adversary against the holder's revocation keys
make, for every revocation basepoint, at most
`qS = updates * perUpdate + extra` signing queries and `qH` hash queries.
Then its advantage is at most the EUF-CMA advantage `ε₀` of the named forger
`unaffine keyGen generator mu tw (reduction r adv)` against P-521 under the
basepoint, plus the probability that `collisionFinder r adv` outputs a
SHA-256 collision; and with `qH' = qH + qS + 1` and
`ε = ε₀ - qS (qS + qH') 2 / n`, libp521's reduction solves the discrete
logarithm on P-521 with probability at least `ε (ε / (qH' + 1) - 1 / n)`. -/
theorem channel_revocation {Ctx : Type} (mu : Point → P521.Bytes → Scalarˣ)
    (tw : Point → P521.Bytes → Scalar)
    (r : Rule P521.Bytes Point (Option XOnly × Scalar) Ctx)
    (adv : Adversary (EccRevocation mu tw) Ctx) (updates perUpdate extra qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := P521.Bytes) (Commit := Option XOnly)
      (Chal := Scalar) (S' := Option XOnly × Scalar) (oa := adv.main pk)
      (PqVcv.P521.channelSigns updates perUpdate extra) qH) :
    channelAdvantage r (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        adv ≤
      unforgeableAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
          P521.Bytes) (unaffine rSigma keyGen P521.Spec.generator P521.Bytes mu tw
            (reduction r adv)) +
        collisionAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
          P521.Bytes) (collisionFinder r adv) ∧
    let qS := PqVcv.P521.channelSigns updates perUpdate extra
    let qH' := qH + qS + 1
    let eps := unforgeableAdvantage
      (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        (unaffine rSigma keyGen P521.Spec.generator P521.Bytes mu tw (reduction r adv)) -
          ((qS : ℝ≥0∞) * (qS + qH') * (2 * (P521.Spec.n : ℝ≥0∞)⁻¹))
    eps * (eps / (qH' + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Scalar) ≤
      Pr{let x ← (dlogExperiment P521.Spec.generator (unnormalize (FiatShamir.cmaReduction rSigma
        keyGen P521.Bytes (P521.NormalizedSchnorr.simulator Scalar P521.Spec.generator codec)
          (unaffine rSigma keyGen P521.Spec.generator P521.Bytes mu tw (reduction r adv))
            qH')))}[x = true] := by
  refine ⟨(channel_reduction r _ adv).trans ?_, ?_⟩
  · rw [advantage_unaffine_ecc]
  · exact PqVcv.P521.channel_euf_cma _ updates perUpdate extra _ fun pk =>
      signHashQueryBound_unaffine keyGen _ pk
        ⟨(isQueryBoundP_map_iff _ _ _).mpr (hQ pk).1, (isQueryBoundP_map_iff _ _ _).mpr (hQ pk).2⟩

end

end Ecc

end PqVcv.Channel.Revocation
