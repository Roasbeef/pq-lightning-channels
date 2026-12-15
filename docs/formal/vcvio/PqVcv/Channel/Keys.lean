import PqVcv.Channel.Game
import PqVcv.Channel.Commute
import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# Several independent holder keys

`PqVcv.Channel.channel_reduction` embeds one holder key. A channel's holder
has several: a funding key and a basepoint per role for P-521, and the
SHRINCS keys. This module covers keys that are drawn independently, as a
product scheme: `power X N` has `N` key pairs of `X`, signs `(i, m)` under
the `i`-th key and verifies `(i, m)` under the `i`-th public key. A rule that
needs a signature under key `i` asks for one on the message `(i, sighash)`, so
`channel_reduction` applies to `power X N` unchanged.

`unforgeableAdvantage_power_le` reduces the product to the scheme: an
adversary against `power X N` forges with probability at most the sum over
`i` of the advantages of the named forgers `embed X i adv`. The forger
`embed X i adv` receives a public key, draws `N` key pairs itself, replaces
the `i`-th public key with the received one, answers the adversary's signing queries at
index `i` with its own signing oracle and the others with the keys it drew,
and outputs the adversary's forgery. The sum has `N` terms, each the
advantage of a different forger, and each forger also draws `N` key pairs
and signs at the other indices.

The step from the product experiment to the forger at index `i` needs the
received key to be distributed as the `i`-th key of the product, with the
other keys independent of it. `Resample` states this for a runtime, and
`resample_rom` proves it in the random oracle model for every scheme, from
two facts about VCVio's lazily sampled oracle: independent draws commute
(`rom_swap`), and a draw whose result is discarded can be dropped
(`rom_drop`). Neither needs the key generation to avoid the oracle, so it
covers SHRINCS's stateless path, whose key generation computes the root
through the oracle, as well as P-521. `channel_power` therefore has no
hypothesis beyond its query-free form.

## What is not covered

The channel's P-521 keys other than the funding key are derived per
commitment from basepoints and per-commitment points (KY1, KY2): they are
not independent, and `power X N` does not model them.
`PqVcv.Channel.Derived` covers the additively tweaked ones.
-/

namespace PqVcv.Channel.Keys

open OracleSpec OracleComp SignatureAlg MeasureTheory
open scoped ENNReal

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}

/-- Draw `N` key pairs, one after another. -/
def sampleAll (X : SignatureAlg (OracleComp spec) M PK SK S) :
    (N : ℕ) → OracleComp spec (Fin N → PK × SK)
  | 0 => pure Fin.elim0
  | N + 1 => do
    let k ← X.keygen
    let ks ← sampleAll X N
    pure (Fin.cons k ks)

/-- **The product scheme.** `N` independent key pairs of `X`; the message
`(i, m)` is signed and verified under the `i`-th key. -/
def power (X : SignatureAlg (OracleComp spec) M PK SK S) (N : ℕ) :
    SignatureAlg (OracleComp spec) (Fin N × M) (Fin N → PK) (Fin N → SK) S where
  keygen := (fun ks => (fun i => (ks i).1, fun i => (ks i).2)) <$> sampleAll X N
  sign pks sks im := X.sign (pks im.1) (sks im.1) im.2
  verify pks im s := X.verify (pks im.1) im.2 s

variable (X : SignatureAlg (OracleComp spec) M PK SK S) {N : ℕ}

/-- The product's signing queries at index `i`, answered by the scheme's
signing oracle, and at every other index, answered with the given keys. -/
def embedImpl (i : Fin N) (pks : Fin N → PK) (sks : Fin N → SK) :
    QueryImpl (spec + ((Fin N × M) →ₒ S)) (OracleComp (spec + (M →ₒ S))) where
  toFun
  | .inl t => query (spec := spec + (M →ₒ S)) (.inl t)
  | .inr im => if im.1 = i then query (spec := spec + (M →ₒ S)) (.inr im.2)
      else liftM (X.sign (pks im.1) (sks im.1) im.2)

/-- The entries of a product log at index `i`, as a log of the scheme. -/
def proj (i : Fin N) (log : QueryLog ((Fin N × M) →ₒ S)) : QueryLog (M →ₒ S) :=
  log.filterMap fun e => if e.1.1 = i then some ⟨e.1.2, e.2⟩ else none

/-- **The forger at index `i`.** Draw `N` key pairs, replace the `i`-th public
key with the received one, run the product adversary with its signing
queries answered by `embedImpl`, and output its forgery's message and
signature. -/
def embed (i : Fin N) (adv : UnforgeableAdversary (power X N)) : UnforgeableAdversary X where
  main pk := do
    let ks ← (liftM (sampleAll X N) : OracleComp (spec + (M →ₒ S)) _)
    let pks := Function.update (fun j => (ks j).1) i pk
    let sks := fun j => (ks j).2
    let out ← simulateQ (embedImpl X i pks sks) (adv.main pks)
    return (out.1.2, out.2)

@[simp] theorem proj_nil (i : Fin N) : proj i ([] : QueryLog ((Fin N × M) →ₒ S)) = [] := rfl

@[simp] theorem proj_append (i : Fin N) (a b : QueryLog ((Fin N × M) →ₒ S)) :
    proj i (a ++ b) = proj i a ++ proj i b := by
  simp [proj, List.filterMap_append]

@[simp] theorem proj_cons_self (i : Fin N) (m : M) (s : S) (l : QueryLog ((Fin N × M) →ₒ S)) :
    proj i ((⟨(i, m), s⟩ : (t : ((Fin N × M) →ₒ S).Domain) × ((Fin N × M) →ₒ S).Range t) :: l) =
      ⟨m, s⟩ :: proj i l := by
  simp [proj]

theorem proj_cons_ne {i j : Fin N} (h : j ≠ i) (m : M) (s : S) (l : QueryLog ((Fin N × M) →ₒ S)) :
    proj i ((⟨(j, m), s⟩ : (t : ((Fin N × M) →ₒ S).Domain) × ((Fin N × M) →ₒ S).Range t) :: l) =
      proj i l := by
  simp [proj, h]

/-- **The forger's run.** Answering the product's signing queries with
`embedImpl` under the scheme's signing oracle for the `i`-th key gives the
product's run, with the log cut down to the entries at index `i`. -/
theorem run_embed (i : Fin N) (pks : Fin N → PK) (sks : Fin N → SK) {α : Type}
    (oa : OracleComp (spec + ((Fin N × M) →ₒ S)) α) :
    X.runWithSigningOracle (pks i) (sks i) (simulateQ (embedImpl X i pks sks) oa) =
      (fun z => (z.1, proj i z.2)) <$> (power X N).runWithSigningOracle pks sks oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle]
  | query_bind t k ih =>
    rcases t with t | ⟨j, m⟩
    · simp [runWithSigningOracle, embedImpl] at ih ⊢
      simp [ih]
    · by_cases hj : j = i
      · subst hj
        simp [runWithSigningOracle, embedImpl, signingOracle, power] at ih ⊢
        simp [ih]
      · simp [runWithSigningOracle, embedImpl, signingOracle, power, hj] at ih ⊢
        simp [ih, PqVcv.Channel.Commute.writerT_run_liftM, proj_cons_ne hj]

section Rom

variable {κ : Type} {H : OracleSpec κ} [DecidableEq κ] [∀ t : H.Domain, SampleableType (H.Range t)]

/-- A continuation that wins at most as often as another, from every cache,
wins at most as often after a common prefix, from every cache. -/
theorem sim_bind_mono {α : Type} (c : OracleComp (unifSpec + H) α)
    (f g : α → OracleComp (unifSpec + H) Bool)
    (h : ∀ a cache, 𝒟[(simulateQ H.romImpl (f a)).run' cache] {true} ≤
      𝒟[(simulateQ H.romImpl (g a)).run' cache] {true}) (cache : H.QueryCache) :
    𝒟[(simulateQ H.romImpl (c >>= f)).run' cache] {true} ≤
      𝒟[(simulateQ H.romImpl (c >>= g)).run' cache] {true} := by
  let : MeasurableSpace (α × H.QueryCache) := ⊤
  have : DiscreteMeasurableSpace (α × H.QueryCache) := ⟨fun _ => trivial⟩
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    Measure.bind_apply (measurableSet_singleton true) (Measurable.of_discrete.aemeasurable),
    Measure.bind_apply (measurableSet_singleton true) (Measurable.of_discrete.aemeasurable)]
  refine lintegral_mono fun p => ?_
  simpa [StateT.run'_eq] using h p.1 p.2

/-- A pure final step that wins whenever another wins does not win more
often. -/
theorem sim_map_mono (V : OracleComp (unifSpec + H) Bool) (h₁ h₂ : Bool → Bool)
    (h : ∀ v, h₁ v = true → h₂ v = true) (cache : H.QueryCache) :
    𝒟[(simulateQ H.romImpl (V >>= fun v => pure (h₁ v))).run' cache] {true} ≤
      𝒟[(simulateQ H.romImpl (V >>= fun v => pure (h₂ v))).run' cache] {true} := by
  refine sim_bind_mono V _ _ (fun v c => ?_) cache
  cases hv : h₁ v
  · simp
  · simp [h v hv]

/-- A pure final step that never wins does not win. -/
theorem sim_map_false (V : OracleComp (unifSpec + H) Bool) (h₁ : Bool → Bool)
    (h : ∀ v, h₁ v = false) (cache : H.QueryCache) :
    𝒟[(simulateQ H.romImpl (V >>= fun v => pure (h₁ v))).run' cache] {true} = 0 := by
  let : MeasurableSpace (Bool × H.QueryCache) := ⊤
  have : DiscreteMeasurableSpace (Bool × H.QueryCache) := ⟨fun _ => trivial⟩
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply (measurableSet_singleton true) (Measurable.of_discrete.aemeasurable)]
  simp [h]

/-- Two queries in the random oracle model commute: their answers and the
final cache have the same joint distribution in either order. A uniform query
leaves the cache alone, and two hash queries commute by VCVio's
`randomOracle.evalDist_run_bind_run_swap`. -/
theorem romImpl_run_swap {γ : Type} [MeasurableSpace γ] (t t' : (unifSpec + H).Domain)
    (cache : H.QueryCache)
    (f : (unifSpec + H).Range t → (unifSpec + H).Range t' → H.QueryCache → ProbComp γ) :
    𝒟[(H.romImpl t).run cache >>= fun z => (H.romImpl t').run z.2 >>= fun y => f z.1 y.1 y.2] =
      𝒟[(H.romImpl t').run cache >>= fun y => (H.romImpl t).run y.2 >>= fun z =>
        f z.1 y.1 z.2] := by
  rcases t with n | t <;> rcases t' with n' | t'
  · simp only [roSim.run_apply_inl, bind_map_left]
    exact evalDist_bind_bind_swap_of_uniform _ _ _
  · simp only [roSim.run_apply_inl, bind_map_left]
    exact evalDist_bind_bind_swap_of_uniform _ _ _
  · simp only [roSim.run_apply_inl, bind_map_left]
    exact evalDist_bind_bind_swap_of_uniform _ _ _
  · simp only [romImpl_apply_inr]
    exact _root_.randomOracle.evalDist_run_bind_run_swap t t' cache f

/-- A query in the random oracle model commutes with a whole computation
simulated in the same model. -/
theorem romImpl_run_sim_swap {β γ : Type} [MeasurableSpace γ] (t : (unifSpec + H).Domain)
    (ob : OracleComp (unifSpec + H) β) (cache : H.QueryCache)
    (f : (unifSpec + H).Range t → β → H.QueryCache → ProbComp γ) :
    𝒟[(H.romImpl t).run cache >>= fun z => (simulateQ H.romImpl ob).run z.2 >>= fun w =>
        f z.1 w.1 w.2] =
      𝒟[(simulateQ H.romImpl ob).run cache >>= fun w => (H.romImpl t).run w.2 >>= fun z =>
        f z.1 w.1 z.2] := by
  induction ob using OracleComp.inductionOn generalizing cache with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t' k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, bind_assoc]
    rw [romImpl_run_swap t t' cache fun u u' c =>
      (simulateQ H.romImpl (k u')).run c >>= fun w => f u w.1 w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun y _ => ih y.1 y.2

/-- Two computations simulated in the random oracle model commute: their
outputs and the final cache have the same joint distribution in either
order. -/
theorem sim_run_swap {α β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (unifSpec + H) α) (ob : OracleComp (unifSpec + H) β) (cache : H.QueryCache)
    (f : α → β → H.QueryCache → ProbComp γ) :
    𝒟[(simulateQ H.romImpl oa).run cache >>= fun w => (simulateQ H.romImpl ob).run w.2 >>= fun v =>
        f w.1 v.1 v.2] =
      𝒟[(simulateQ H.romImpl ob).run cache >>= fun v => (simulateQ H.romImpl oa).run v.2 >>= fun w =>
        f w.1 v.1 w.2] := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, bind_assoc]
    rw [← romImpl_run_sim_swap t ob cache fun u b c =>
      (simulateQ H.romImpl (k u)).run c >>= fun w => f w.1 b w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun z _ => ih z.1 z.2

/-- **Independent draws commute in the random oracle model.** Running `oa`
then `ob`, or `ob` then `oa`, before a continuation gives the same
distribution from every cache, even when both query the random oracle. -/
theorem rom_swap {α β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (unifSpec + H) α) (ob : OracleComp (unifSpec + H) β)
    (k : α → β → OracleComp (unifSpec + H) γ) (cache : H.QueryCache) :
    𝒟[(simulateQ H.romImpl (oa >>= fun a => ob >>= fun b => k a b)).run' cache] =
      𝒟[(simulateQ H.romImpl (ob >>= fun b => oa >>= fun a => k a b)).run' cache] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact sim_run_swap oa ob cache fun a b c => Prod.fst <$> (simulateQ H.romImpl (k a b)).run c

/-- **A discarded draw does not matter in the random oracle model.** A
computation whose result is ignored changes only the cache, at points it
queried, and the answers there are uniform and independent of the rest, so
the continuation has the same distribution with or without it. -/
theorem rom_drop {β γ : Type} [MeasurableSpace γ]
    (ob : OracleComp (unifSpec + H) β) (oc : OracleComp (unifSpec + H) γ) (cache : H.QueryCache) :
    𝒟[(simulateQ H.romImpl (ob >>= fun _ => oc)).run' cache] =
      𝒟[(simulateQ H.romImpl oc).run' cache] := by
  have h := sim_run_swap ob oc cache fun _ c _ => (pure c : ProbComp γ)
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  simp only [map_eq_bind_pure_comp, Function.comp_def] 
  rw [h]
  exact evalDist_bind_congr_of_support _ _ _ fun v _ => OracleComp.evalDist_bind_const _ _

/-- Continuations with the same distribution from every cache give the same
distribution after a common prefix. -/
theorem rom_bind_congr {α γ : Type} [MeasurableSpace γ] (oa : OracleComp (unifSpec + H) α)
    (f g : α → OracleComp (unifSpec + H) γ)
    (h : ∀ a cache, 𝒟[(simulateQ H.romImpl (f a)).run' cache] =
      𝒟[(simulateQ H.romImpl (g a)).run' cache]) (cache : H.QueryCache) :
    𝒟[(simulateQ H.romImpl (oa >>= f)).run' cache] =
      𝒟[(simulateQ H.romImpl (oa >>= g)).run' cache] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact evalDist_bind_congr_of_support _ _ _ fun z _ => by
    simpa only [StateT.run'_eq] using h z.1 z.2

/-- **Resampling one key (random oracle model).** Drawing `N` key pairs of
any scheme in the random oracle model gives the same distribution, from every
cache, as drawing one key pair first, then `N`, and putting the first at index
`i`. The proof moves the first draw to position `i` by `rom_swap` and drops
the draw it replaces by `rom_drop`. No property of the scheme is used: its key
generation may query the random oracle, as SHRINCS's does. -/
theorem sampleAll_resample (X : SignatureAlg (OracleComp (unifSpec + H)) M PK SK S) :
    ∀ (N : ℕ) (i : Fin N) {γ : Type} [MeasurableSpace γ]
      (f : (Fin N → PK × SK) → OracleComp (unifSpec + H) γ) (cache : H.QueryCache),
      𝒟[(simulateQ H.romImpl (sampleAll X N >>= f)).run' cache] =
        𝒟[(simulateQ H.romImpl (X.keygen >>= fun k => sampleAll X N >>= fun ks =>
          f (Function.update ks i k))).run' cache]
  | 0, i, _, _, _, _ => i.elim0
  | N + 1, i, γ, _, f, cache => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [sampleAll, bind_assoc, pure_bind, Fin.update_cons_zero]
      refine rom_bind_congr _ _ _ (fun k c => ?_) cache
      exact (rom_drop _ _ c).symm
    · simp only [sampleAll, bind_assoc, pure_bind, ← Fin.cons_update]
      calc _ = 𝒟[(simulateQ H.romImpl (X.keygen >>= fun k0 => X.keygen >>= fun k =>
              sampleAll X N >>= fun ks => f (Fin.cons k0 (Function.update ks j k)))).run' cache] :=
            rom_bind_congr _ _ _ (fun k0 c => sampleAll_resample X N j _ c) cache
        _ = _ := rom_swap _ _ _ cache

end Rom

open scoped Classical in
/-- The entries of a product log at index `i` hold `m` exactly when the
product log holds `(i, m)`. -/
theorem wasQueried_proj (i : Fin N) (log : QueryLog ((Fin N × M) →ₒ S)) (m : M) :
    (proj i log).wasQueried m = log.wasQueried (i, m) := by
  simp only [QueryLog.wasQueried_eq_decide_mem_map_fst, proj, decide_eq_decide]
  constructor
  · intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, ha, hae⟩ := List.mem_filterMap.mp he
    by_cases hi : a.1.1 = i
    · simp only [hi, ite_true, Option.some.injEq] at hae
      subst hae
      exact List.mem_map.mpr ⟨a, ha, by rw [← hi]⟩
    · simp [hi] at hae
  · intro hm
    obtain ⟨a, ha, hae⟩ := List.mem_map.mp hm
    refine List.mem_map.mpr ⟨⟨m, a.2⟩, List.mem_filterMap.mpr ⟨a, ha, ?_⟩, rfl⟩
    rcases a with ⟨⟨j, m'⟩, s⟩
    simp only [Prod.mk.injEq] at hae
    obtain ⟨rfl, rfl⟩ := hae
    simp

/-- **The key hypothesis.** The `i`-th key of the product is distributed as a
fresh key drawn first, independent of the others: drawing all `N` keys gives
the same winning probability as drawing one key, then all `N`, and putting the
first at index `i`. -/
def Resample (runtime : ProbCompRuntime (OracleComp spec)) (X : SignatureAlg (OracleComp spec) M PK SK S)
    (N : ℕ) : Prop :=
  ∀ (i : Fin N) (f : (Fin N → PK × SK) → OracleComp spec Bool),
    runtime.evalDist (sampleAll X N >>= f) {true} =
      runtime.evalDist (X.keygen >>= fun k => sampleAll X N >>= fun ks =>
        f (Function.update ks i k)) {true}

section Main

variable {κ : Type} {H : OracleSpec κ} [DecidableEq κ] [∀ t : H.Domain, SampleableType (H.Range t)]
  (X : SignatureAlg (OracleComp (unifSpec + H)) M PK SK S) {N : ℕ}

/-- **`Resample` holds for every scheme in the random oracle model**, from
`sampleAll_resample` at the empty cache. In particular it holds for libp521's
P-521 Schnorr (`PqVcv.Channel.EccScheme`, whose runtime
`FiatShamir.runtime` is `ProbCompRuntime.rom` from the empty cache) and for
the stateless path of SHRINCS (`PqVcv.Channel.PqScheme`), whose key
generation queries the random oracle. -/
theorem resample_rom : Resample (ProbCompRuntime.rom H) X N := fun i f => by
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  rw [sampleAll_resample X N i f ∅]

/-- The public keys of a list of key pairs. -/
def pksOf (ks : Fin N → PK × SK) : Fin N → PK := fun j => (ks j).1

/-- The secret keys of a list of key pairs. -/
def sksOf (ks : Fin N → PK × SK) : Fin N → SK := fun j => (ks j).2

/-- The product adversary's run with the product's signing oracle. -/
def runAll (adv : UnforgeableAdversary (power X N)) (ks : Fin N → PK × SK) :
    OracleComp (unifSpec + H) (((Fin N × M) × S) × QueryLog ((Fin N × M) →ₒ S)) :=
  (power X N).runWithSigningOracle (pksOf ks) (sksOf ks) (adv.main (pksOf ks))

omit [DecidableEq κ] [∀ t : H.Domain, SampleableType (H.Range t)] in
theorem embedImpl_update_sk (i : Fin N) (pks : Fin N → PK) (sks : Fin N → SK) (sk : SK) :
    embedImpl X i pks (Function.update sks i sk) = embedImpl X i pks sks := by
  ext t
  rcases t with t | ⟨j, m⟩
  · rfl
  · by_cases hj : j = i
    · simp [embedImpl, hj]
    · simp [embedImpl, hj]

omit [DecidableEq κ] [∀ t : H.Domain, SampleableType (H.Range t)] in
theorem pksOf_update (ks : Fin N → PK × SK) (i : Fin N) (k : PK × SK) :
    pksOf (Function.update ks i k) = Function.update (pksOf ks) i k.1 := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [pksOf]
  · simp [pksOf, hj]

omit [DecidableEq κ] [∀ t : H.Domain, SampleableType (H.Range t)] in
theorem sksOf_update (ks : Fin N → PK × SK) (i : Fin N) (k : PK × SK) :
    sksOf (Function.update ks i k) = Function.update (sksOf ks) i k.2 := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [sksOf]
  · simp [sksOf, hj]

omit [DecidableEq κ] [∀ t : H.Domain, SampleableType (H.Range t)] in
open scoped Classical in
/-- The EUF-CMA experiment of the forger at index `i`, unfolded: draw the
received key and the others, run the product adversary on the keys with the
received one at index `i`, and verify under the received key on the entries
of the log at index `i`. -/
theorem experiment_embed (i : Fin N) (adv : UnforgeableAdversary (power X N)) :
    unforgeableExperiment (embed X i adv) =
      X.keygen >>= fun k => sampleAll X N >>= fun ks =>
        runAll X adv (Function.update ks i k) >>= fun z =>
          X.verify k.1 z.1.1.2 z.1.2 >>= fun v =>
            pure (!(proj i z.2).wasQueried z.1.1.2 && v) := by
  have hlift : ∀ (pk : PK) (sk : SK) {α β : Type} (c : OracleComp (unifSpec + H) α)
      (f : α → OracleComp ((unifSpec + H) + (M →ₒ S)) β),
      X.runWithSigningOracle pk sk ((liftM c : OracleComp ((unifSpec + H) + (M →ₒ S)) α) >>= f) =
        c >>= fun a => X.runWithSigningOracle pk sk (f a) := by
    intros
    simp [runWithSigningOracle, Commute.writerT_run_liftM]
  have hmap : ∀ (pk : PK) (sk : SK) {α β : Type} (oa : OracleComp ((unifSpec + H) + (M →ₒ S)) α)
      (f : α → β), X.runWithSigningOracle pk sk (oa >>= fun a => pure (f a)) =
        (fun z => (f z.1, z.2)) <$> X.runWithSigningOracle pk sk oa := by
    intros
    simp [runWithSigningOracle]
  simp only [unforgeableExperiment, embed, hlift, hmap]
  congr 1
  funext k
  rcases k with ⟨pk, sk⟩
  simp only [bind_assoc]
  congr 1
  funext ks
  rw [show (fun j => (ks j).2) = sksOf ks from rfl, show (fun j => (ks j).1) = pksOf ks from rfl,
    ← embedImpl_update_sk X i _ (sksOf ks) sk]
  have hrun := run_embed X i (Function.update (pksOf ks) i pk) (Function.update (sksOf ks) i sk)
    (adv.main (Function.update (pksOf ks) i pk))
  simp only [Function.update_self] at hrun
  rw [hrun]
  simp [runAll, pksOf_update, sksOf_update]

open scoped Classical in
/-- **Several independent keys (random oracle model).** An adversary against
the product of `N` independent keys of `X` forges with probability at most the
sum over the `N` indices of the EUF-CMA advantages of the named forgers
`embed X i adv`. The step from the product to each forger is
`Resample`, which `resample_rom` proves. -/
theorem unforgeableAdvantage_power_le (adv : UnforgeableAdversary (power X N)) :
    unforgeableAdvantage (ProbCompRuntime.rom H) adv ≤
      ∑ i, unforgeableAdvantage (ProbCompRuntime.rom H) (embed X i adv) := by
  let T := (Fin N → PK × SK) × (((Fin N × M) × S) × QueryLog ((Fin N × M) →ₒ S)) × Bool
  let : MeasurableSpace T := ⊤
  let J : OracleComp (unifSpec + H) T := do
    let ks ← sampleAll X N
    let z ← runAll X adv ks
    let v ← X.verify (pksOf ks z.1.1.1) z.1.1.2 z.1.2
    pure (ks, z, v)
  let win : T → Bool := fun t => !t.2.1.2.wasQueried t.2.1.1.1 && t.2.2
  let ev : Fin N → T → Bool := fun i t => decide (t.2.1.1.1.1 = i) && win t
  have hA : unforgeableAdvantage (ProbCompRuntime.rom H) adv =
      (ProbCompRuntime.rom H).evalDist J (win ⁻¹' {true}) := by
    rw [unforgeableAdvantage, ← Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton true), ← ProbCompRuntime.evalDist_map _ _ Measurable.of_discrete]
    congr 1
    simp [unforgeableExperiment, power, runAll, J, win, pksOf]
    congr!
  have hB : ∀ i, (ProbCompRuntime.rom H).evalDist J (ev i ⁻¹' {true}) ≤
      unforgeableAdvantage (ProbCompRuntime.rom H) (embed X i adv) := by
    intro i
    rw [← Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
      ← ProbCompRuntime.evalDist_map _ _ Measurable.of_discrete]
    have hJ : ev i <$> J = sampleAll X N >>= fun ks => runAll X adv ks >>= fun z =>
        X.verify (pksOf ks z.1.1.1) z.1.1.2 z.1.2 >>= fun v => pure (ev i (ks, z, v)) := by
      simp [J, map_bind]
    rw [hJ, resample_rom X i, unforgeableAdvantage, experiment_embed]
    refine le_of_eq_of_le rfl ?_
    rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
    refine sim_bind_mono _ _ _ (fun k c₁ => ?_) _
    refine sim_bind_mono _ _ _ (fun ks c₂ => ?_) _
    refine sim_bind_mono _ _ _ (fun z c₃ => ?_) _
    by_cases hz : z.1.1.1 = i
    · rw [hz, pksOf_update, Function.update_self]
      refine sim_map_mono _ _ _ (fun v hv => ?_) _
      simp only [ev, win, hz, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hv
      simp [wasQueried_proj, ← hz, hv]
    · rw [sim_map_false _ _ (fun v => by simp [ev, hz])]
      exact zero_le
  rw [hA]
  calc (ProbCompRuntime.rom H).evalDist J (win ⁻¹' {true})
      ≤ (ProbCompRuntime.rom H).evalDist J (⋃ i ∈ (Finset.univ : Finset (Fin N)), ev i ⁻¹' {true}) := by
        refine measure_mono fun t ht => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
          exists_true_left] at ht ⊢
        exact ⟨t.2.1.1.1.1, by simp [ev, ht]⟩
    _ ≤ ∑ i, (ProbCompRuntime.rom H).evalDist J (ev i ⁻¹' {true}) :=
        measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hB i

open scoped Classical in
/-- **The channel with several independent holder keys (random oracle
model).** For a rule over the product of `N` independent keys of `X`, the
channel adversary's advantage is at most the sum over the `N` indices of the
EUF-CMA advantages of the named forgers `embed X i (reduction r adv)`, plus
the probability that `collisionFinder r adv` outputs a SHA-256 collision.
No hypothesis on `X` is needed: `Resample` holds in the random oracle model
for every scheme (`resample_rom`). -/
theorem channel_power {Ctx : Type} (r : Rule (Fin N × M) (Fin N → PK) S Ctx)
    (adv : Adversary (power X N) Ctx) :
    channelAdvantage r (ProbCompRuntime.rom H) adv ≤
      ∑ i, unforgeableAdvantage (ProbCompRuntime.rom H) (embed X i (reduction r adv)) +
        collisionAdvantage (ProbCompRuntime.rom H) (collisionFinder r adv) :=
  (channel_reduction r _ adv).trans
    (by gcongr; exact unforgeableAdvantage_power_le X (reduction r adv))

end Main

end PqVcv.Channel.Keys
