import PqVcv.Channel.Commute
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# A synchronized scheme in the standard model, played in the random oracle model

The stateful path's reduction (`PqVcv.Shrincs.fxmss_bound`) is a
standard-model statement: its adversary makes uniform queries and signing
queries, and nothing else. In the two-path channel game the stateful forger
also runs the stateless signer, which queries random oracles. This module
removes those oracles from the forger: `romSim adv` answers them itself by
lazy sampling, and `strongUnforgeableAdvantage_romSim` says that the
stateful game of the lifted scheme, run in the random oracle model against
`adv`, wins exactly as often as the standard-model game against `romSim adv`.

The step is the same commutation as `PqVcv.Channel.Commute.run_comm`, with
the random oracle's cache in place of the signing log: the stateful signer
makes no hash query, so answering the hash queries inside or outside its
oracle changes nothing (`rom_run_comm`).
-/

namespace PqVcv.Channel.RomSync

open OracleSpec OracleComp PqVcv.Channel.Commute
open scoped ENNReal

variable {ι κ : Type} {H : OracleSpec ι} [DecidableEq ι] [∀ t : H.Domain, SampleableType (H.Range t)]
  {M PK SK S E : Type} [DecidableEq E]

/-- A synchronized scheme over uniform sampling, with its algorithms lifted to
an interface that adds the hash oracles `H`, which they do not query. -/
def liftSync (H : OracleSpec ι) (Y : SyncSignatureAlg ProbComp M PK SK S E) :
    SyncSignatureAlg (OracleComp (unifSpec + H)) M PK SK S E where
  keygen := liftM Y.keygen
  sign sk e m := liftM (Y.sign sk e m)
  verify := Y.verify

/-- The random oracle's handler with its sampling lifted to an interface that
adds `C`. -/
def romLift (C : OracleSpec κ) :
    QueryImpl (unifSpec + H) (StateT H.QueryCache (OracleComp (unifSpec + C))) where
  toFun t := StateT.mk fun s => liftM ((H.romImpl t).run s)

/-- Pass a signing query through, leaving the cache as it is. -/
def sigPass (H : OracleSpec ι) (E M S : Type) :
    QueryImpl (SyncSignatureAlg.signingSpec E M S)
      (StateT H.QueryCache (OracleComp (unifSpec + SyncSignatureAlg.signingSpec E M S))) where
  toFun q := (monadLift (query (spec := unifSpec + SyncSignatureAlg.signingSpec E M S) (.inr q) :
    OracleComp (unifSpec + SyncSignatureAlg.signingSpec E M S) (Option S)) :
      StateT H.QueryCache (OracleComp (unifSpec + SyncSignatureAlg.signingSpec E M S)) (Option S))

/-- The handler that answers the hash queries by lazy sampling and passes the
uniform and signing queries through. -/
def simImpl (H : OracleSpec ι) [∀ t : H.Domain, SampleableType (H.Range t)] (E M S : Type) :
    QueryImpl ((unifSpec + H) + SyncSignatureAlg.signingSpec E M S)
      (StateT H.QueryCache (OracleComp (unifSpec + SyncSignatureAlg.signingSpec E M S))) :=
  romLift (H := H) (SyncSignatureAlg.signingSpec E M S) + sigPass H E M S

/-- **The adversary with its random oracles simulated.** A standard-model
adversary against the synchronized scheme: run `adv` and answer its hash
queries by lazy sampling from an empty cache. -/
def romSim (adv : SyncSignatureAlg.UnforgeableAdversary (unifSpec + H) PK E M S) :
    SyncSignatureAlg.UnforgeableAdversary unifSpec PK E M S where
  forge pk := (simulateQ (simImpl H E M S) (adv.forge pk)).run' ∅

/-- `pure` in `StateT`, applied to a state. -/
theorem stateT_pure_apply {σ α : Type} {m : Type → Type} [Monad m] (x : α) (s : σ) :
    (pure x : StateT σ m α) s = pure (x, s) := rfl

/-- `map` in `StateT`, applied to a state. -/
theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s := StateT.run_map f x s

/-- A lifted sampler, run in the random oracle model from a cache, applied form. -/
theorem romImpl_liftM_apply {α : Type} (oa : ProbComp α) (c : H.QueryCache) :
    simulateQ H.romImpl (liftM oa) c = (·, c) <$> oa :=
  OracleSpec.simulateQ_romImpl_liftM_run oa c

theorem rom_run_comm (kernel : E → M → ProbComp (Option S)) {α : Type}
    (oa : OracleComp ((unifSpec + H) + SyncSignatureAlg.signingSpec E M S) α)
    (h : SyncSignatureAlg.History E M S) (c : H.QueryCache) :
    (simulateQ H.romImpl
        (SyncSignatureAlg.runWithSigningKernel (fun e m => liftM (kernel e m)) oa h)).run c =
      (fun z => ((z.1.1, z.2), z.1.2)) <$>
        SyncSignatureAlg.runWithSigningKernel kernel ((simulateQ (simImpl H E M S) oa).run c) h := by
  induction oa using OracleComp.inductionOn generalizing h c with
  | pure a => simp [SyncSignatureAlg.runWithSigningKernel]
  | query_bind t k ih =>
    rcases t with (n | t) | q
    · simp [SyncSignatureAlg.runWithSigningKernel, simImpl, romLift] at ih ⊢
      simp [stateT_run_liftM, ih]
    · simp [SyncSignatureAlg.runWithSigningKernel, simImpl, romLift] at ih ⊢
      simp [stateT_run_liftM, ih]
    · rcases q with ⟨e, m⟩
      simp [SyncSignatureAlg.runWithSigningKernel, simImpl, sigPass] at ih ⊢
      cases he : h e with
      | some entry =>
        simp only [StateT.run, SyncSignatureAlg.signingKernelOracle_used _ h e m entry.1 entry.2
          (by rw [he])] at ih ⊢
        simp [ih, stateT_pure_apply]
      | none =>
        simp only [StateT.run, SyncSignatureAlg.signingKernelOracle_unused _ h e m he] at ih ⊢
        simp [stateT_map_apply, romImpl_liftM_apply, ih]

/-- Mapping a client's output maps the synchronized run's output. -/
theorem runWithSigningKernel_map {κ' : Type} {spec : OracleSpec κ'} {α β : Type}
    (kernel : E → M → OracleComp spec (Option S)) (f : α → β)
    (oa : OracleComp (spec + SyncSignatureAlg.signingSpec E M S) α)
    (h : SyncSignatureAlg.History E M S) :
    SyncSignatureAlg.runWithSigningKernel kernel (f <$> oa) h =
      (fun z => (f z.1, z.2)) <$> SyncSignatureAlg.runWithSigningKernel kernel oa h := by
  simp [SyncSignatureAlg.runWithSigningKernel]

/-- The strong unforgeability experiment of the lifted scheme against `adv`,
run in the random oracle model from an empty cache, is the standard-model
experiment against `romSim adv`. -/
theorem strongUnforgeableExperiment_romSim [DecidableEq M] [DecidableEq S]
    (Y : SyncSignatureAlg ProbComp M PK SK S E)
    (adv : SyncSignatureAlg.UnforgeableAdversary (unifSpec + H) PK E M S) :
    (simulateQ H.romImpl ((liftSync H Y).strongUnforgeableExperiment adv)).run' ∅ =
      Y.strongUnforgeableExperiment (romSim adv) := by
  simp only [SyncSignatureAlg.strongUnforgeableExperiment, SyncSignatureAlg.interaction, liftSync,
    romSim, SyncSignatureAlg.runWithSigningOracle]
  simp [map_bind, StateT.run'_eq, OracleSpec.simulateQ_romImpl_liftM_run, rom_run_comm,
    SyncSignatureAlg.strongValid]
  simp [runWithSigningKernel_map]

/-- **Removing the random oracles from the stateful game.** The strong
unforgeability advantage of the lifted scheme against `adv` in the random
oracle model equals the standard-model advantage against `romSim adv`. -/
theorem strongUnforgeableAdvantage_romSim [DecidableEq M] [DecidableEq S]
    (Y : SyncSignatureAlg ProbComp M PK SK S E)
    (adv : SyncSignatureAlg.UnforgeableAdversary (unifSpec + H) PK E M S) :
    (liftSync H Y).strongUnforgeableAdvantage (ProbCompRuntime.rom H) adv =
      Y.strongUnforgeableAdvantage ProbCompRuntime.probComp (romSim adv) := by
  rw [SyncSignatureAlg.strongUnforgeableAdvantage, SyncSignatureAlg.strongUnforgeableAdvantage,
    ProbCompRuntime.rom_evalDist, ProbCompRuntime.probComp_evalDist,
    ← strongUnforgeableExperiment_romSim]

omit [DecidableEq E] in
/-- `romSim adv` makes as many signing queries as `adv`. -/
theorem signingQueryBound_romSim {qs : ℕ}
    {adv : SyncSignatureAlg.UnforgeableAdversary (unifSpec + H) PK E M S}
    (h : SyncSignatureAlg.SigningQueryBound qs adv) :
    SyncSignatureAlg.SigningQueryBound qs (romSim adv) := by
  intro pk
  simp only [romSim, StateT.run'_eq]
  rw [isQueryBoundP_map_iff]
  refine (h pk).simulateQ_run_of_step ?_ ?_ ∅
  · rintro ((n | t) | q) hp s
    · simp at hp
    · simp at hp
    · simp [simImpl, sigPass]
  · rintro ((n | t) | q) hp s
    · simpa [simImpl, romLift] using OracleComp.isQueryBoundP_liftM_isRight _
    · simpa [simImpl, romLift] using OracleComp.isQueryBoundP_liftM_isRight _
    · simp at hp

end PqVcv.Channel.RomSync
