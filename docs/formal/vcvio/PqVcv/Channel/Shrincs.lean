import PqVcv.Channel.TwoPath
import PqVcv.Channel.RomSync
import PqVcv.Channel.Budget
import PqVcv.Shrincs.Stateless
import PqVcv.Shrincs.Stateful

/-!
# The channel game at SHRINCS with both paths

`PqVcv.Channel.channel_pq` stands for a rule whose SHRINCS check accepts
only the stateless path. SHRINCS's verifier accepts the stateful path too, so
this module instantiates the two-path game of `PqVcv.Channel.TwoPath` with
both:

* the stateless path is `romScheme`, the SLH-DSA core of
  `PqVcv.Shrincs.Stateless` in the random oracle model, with an ordinary
  signing oracle and its public seed drawn uniformly;
* the stateful path is `PqVcv.Shrincs.scheme d K`, generalized XMSS with
  WOTS+C leaves and a balanced FXMSS tree of depth `d`, lifted to the same
  interface by `PqVcv.Channel.RomSync.liftSync`. Its signing oracle is
  VCVio's synchronized oracle, which answers only the first request at each
  leaf; that history is rule LF1, no leaf signed twice.

The two paths share one `pk_seed`, as in SHRINCS. The game draws the
stateless key, then the stateful key under the stateless key's seed
(`kyShared`): fresh chain starts, and the tree hashed under that seed. The
stateful forger gets the stateful public key and draws the stateless key
under its seed (`kxShared`). `keygenCouple_shared` proves that the two ways
of drawing the pair agree in the random oracle model, which is the
hypothesis `KeygenCouple` of `channel_reduction_two`.

`channel_shrincs` bounds the channel adversary's advantage by three terms:
`securityBound` of the SHRINCS stateless parameters applied to the stateless
forger `reductionX`, `fxmssTerm` (the six-term standard-model bound of
`PqVcv.Shrincs.fxmss_bound`) applied to the stateful forger `reductionY`
with its random oracles simulated, and the collision finder's probability.

## What the game does not model

* **One hash for both paths.** The stateless path's hashes are random
  oracles; the stateful path's tweakable hash is a concrete function whose
  properties (SM-DT-TCR, SM-DT-PRE, SM-DT-UD and the encoding's
  target-collision resistance) the six reductions are against. In SHRINCS
  both are SHA-256 under disjoint address types. The game treats them as
  unrelated functions.
* Everything `PqVcv.Shrincs.Stateful` lists as a gap of `scheme d K` against
  the stateful path btclean transcribes.
-/

namespace PqVcv.Channel.Shrincs

open OracleComp OracleSpec SignatureAlg
open PqVcv.Channel.TwoPath PqVcv.Channel.Commute PqVcv.Channel.RomSync PqVcv.Channel.Budget
open IncomparableEncoding TweakableHash GXMSS.Unforgeability GXMSS.Interval.Reductions.Chain
  GXMSS.IntervalMerkle GXMSS.Interval.Unforgeability GXMSS.Interval.Reductions
open scoped ENNReal

section Swap

variable {ι : Type} {H : OracleSpec ι} [DecidableEq ι] [∀ t : H.Domain, SampleableType (H.Range t)]

/-- **The key order does not matter in the random oracle model** when one of
the two keys is drawn without the oracle: the stateful key is sampled with no
hash query, so drawing it before or after the stateless key gives the same
distribution. It discharges `KeygenSwap` for independently drawn SHRINCS keys;
`channel_shrincs` uses the shared-seed form `keygenCouple_shared` instead. -/
theorem keygenSwap_rom {A B : Type} (kx : OracleComp (unifSpec + H) A) (ky : ProbComp B) :
    KeygenSwap (ProbCompRuntime.rom H) kx (liftM ky) := by
  intro f
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  congr 1
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, map_bind, bind_map_left]
  exact evalDist_bind_bind_swap_of_uniform _ _ _

end Swap

section Both

open SLHDSA SLHDSA.Security SLHDSA.Concrete PqVcv.Shrincs.Stateless

variable (e : core.SkSeed ≃ core.Y) (optRand : PublicKeyCore core → ProbComp core.Y)
  (d K : ℕ)

/-- A 16-byte node as the stateless path's public seed. The two types are the
same; this names the identity so that terms stay well typed under reducible
unfolding. -/
def toPk (s : PqVcv.Shrincs.Node) : core.PkSeed := s

/-- The stateless path's public seed as a 16-byte node. -/
def fromPk (s : core.PkSeed) : PqVcv.Shrincs.Node := s

@[simp] theorem fromPk_toPk (s : PqVcv.Shrincs.Node) : fromPk (toPk s) = s := rfl

/-- The stateless path: the SLH-DSA core of SHRINCS in the random oracle model,
with its public seed drawn as the stateful path draws its seed, uniformly. -/
abbrev StatelessX := romScheme core e optRand (toPk <$> PqVcv.Shrincs.thf.seedGen)

/-- The stateful path, lifted to the interface of the stateless path's
oracles, which it does not query. -/
abbrev StatefulY :=
  liftSync (hashSpec core) (PqVcv.Shrincs.scheme d K)

/-- The stateful key under a given public seed: chain starts drawn uniformly
and the FXMSS tree hashed under that seed, as `GXMSS.keygen` does after it
draws the seed. -/
def statefulKeysAt (s : PqVcv.Shrincs.Node) :
    ProbComp (GXMSS.PublicKey PqVcv.Shrincs.Node PqVcv.Shrincs.Node ×
      GXMSS.SecretKey PqVcv.Shrincs.Node PqVcv.Shrincs.Node d PqVcv.Shrincs.chains) := do
  let starts ← GXMSS.sampleStarts PqVcv.Shrincs.Node d PqVcv.Shrincs.chains
  pure (GXMSS.keys (PqVcv.Shrincs.hashInstance d) s starts)

/-- **The game's stateful key**: drawn under the stateless public key's
`pk_seed`, so that both paths share it. -/
def kyShared (pkX : PublicKeyCore core) :
    OracleComp (unifSpec + hashSpec core)
      (GXMSS.PublicKey PqVcv.Shrincs.Node PqVcv.Shrincs.Node ×
        GXMSS.SecretKey PqVcv.Shrincs.Node PqVcv.Shrincs.Node d PqVcv.Shrincs.chains) :=
  liftM (statefulKeysAt d (fromPk pkX.pkSeed))

/-- **The stateful forger's stateless key**: drawn under the stateful public
key's seed, by FIPS 205's key generation at a given public seed. -/
def kxShared (pkY : GXMSS.PublicKey PqVcv.Shrincs.Node PqVcv.Shrincs.Node) :
    OracleComp (unifSpec + hashSpec core) (PublicKeyCore core × SecretKeyCore core) :=
  romKeygenAt core e (toPk pkY.seed)

/-- **The shared seed in the random oracle model.** Drawing the stateless key
and then the stateful key under its seed, or the stateful key and then the
stateless key under its seed, gives the same distribution of the pair: both
draw one uniform seed, and the stateful chain starts are drawn without the
oracle, so they commute with the stateless key generation. This is the
hypothesis `KeygenCouple` of `channel_reduction_two` for the shared seed. -/
theorem keygenCouple_shared :
    KeygenCouple (ProbCompRuntime.rom (hashSpec core)) (StatelessX e optRand).keygen
      (kyShared d) (StatefulY d K).keygen (kxShared e) := by
  intro f
  have hL : ((StatelessX e optRand).keygen >>= fun a => kyShared d a.1 >>= fun b => f a b) =
      (liftM PqVcv.Shrincs.thf.seedGen : OracleComp (unifSpec + hashSpec core) _) >>= fun s =>
        romKeygenAt core e (toPk s) >>= fun a =>
          (liftM (GXMSS.sampleStarts PqVcv.Shrincs.Node d PqVcv.Shrincs.chains) :
            OracleComp (unifSpec + hashSpec core) _) >>= fun st =>
            f a (GXMSS.keys (PqVcv.Shrincs.hashInstance d) s st) := by
    simp only [romScheme, bind_assoc, liftM_map, bind_map_left]
    refine bind_congr fun s => ?_
    simp only [romKeygenAt, kyShared, statefulKeysAt, bind_assoc, pure_bind, liftM_bind,
      liftM_pure, fromPk_toPk]
  have hR : ((StatefulY d K).keygen >>= fun b => kxShared e b.1 >>= fun a => f a b) =
      (liftM PqVcv.Shrincs.thf.seedGen : OracleComp (unifSpec + hashSpec core) _) >>= fun s =>
        (liftM (GXMSS.sampleStarts PqVcv.Shrincs.Node d PqVcv.Shrincs.chains) :
            OracleComp (unifSpec + hashSpec core) _) >>= fun st =>
          romKeygenAt core e (toPk s) >>= fun a =>
            f a (GXMSS.keys (PqVcv.Shrincs.hashInstance d) s st) := by
    simp only [liftSync, PqVcv.Shrincs.scheme, GXMSS.scheme, GXMSS.keygen, kxShared, bind_assoc,
      pure_bind, liftM_bind, liftM_pure]
    rfl
  rw [hL, hR, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  refine congrArg (fun μ : MeasureTheory.Measure Bool => μ {true}) ?_
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, map_bind, bind_map_left]
  refine evalDist_bind_congr_of_support _ _ _ fun s _ => ?_
  exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- A rule over both paths of SHRINCS at depth `d`. -/
abbrev BothRule (Ctx : Type) :=
  TwoPath.Rule (List UInt8) (PublicKeyCore core) (GeneralScheme.SignatureCore params core)
    PqVcv.Shrincs.Msg (GXMSS.PublicKey PqVcv.Shrincs.Node PqVcv.Shrincs.Node)
    (GXMSS.Signature PqVcv.Shrincs.Rand PqVcv.Shrincs.Node d PqVcv.Shrincs.chains)
    (Fin (2 ^ d)) Ctx

/-- A channel adversary against both paths: it sees both public keys and
queries the random oracles, the stateless signing oracle and the stateful
signing oracle. -/
abbrev BothAdversary (Ctx : Type) :=
  TwoPath.Adversary (unifSpec + hashSpec core) (PublicKeyCore core)
    (GXMSS.PublicKey PqVcv.Shrincs.Node PqVcv.Shrincs.Node) (List UInt8)
    (GeneralScheme.SignatureCore params core) (Fin (2 ^ d)) PqVcv.Shrincs.Msg
    (GXMSS.Signature PqVcv.Shrincs.Rand PqVcv.Shrincs.Node d PqVcv.Shrincs.chains) Ctx

/-- **The stateful term.** The six-term bound of `PqVcv.Shrincs.fxmss_bound`
for an adversary `adv` against the stateful path with at most `qs` signing
requests: `reductionBound` of the advantages of the six named reductions
built from `adv`. -/
noncomputable def fxmssTerm (qs : ℕ) (adv : PqVcv.Shrincs.Adversary d) : ℝ≥0∞ :=
  reductionBound d PqVcv.Shrincs.digitBits PqVcv.Shrincs.chains
    (SM_DT_TCR_Advantage (merkleTargetCollisionAdversaryAtCapacity
      (PqVcv.Shrincs.hashInstance d) (PqVcv.Shrincs.encoding d) K (Interval.full d) adv
      (2 * 2 ^ d * PqVcv.Shrincs.chains * 2 ^ PqVcv.Shrincs.digitBits)))
    (TargetCollisionResistance.advantage (encodingTargetCollisionReduction
      (PqVcv.Shrincs.hashInstance d) (PqVcv.Shrincs.encoding d) qs K (Interval.full d) adv))
    (SM_DT_TCR_Advantage (sameMessageRandomizerChainTargetCollisionReduction
      (PqVcv.Shrincs.hashInstance d) (PqVcv.Shrincs.encoding d) K (Interval.full d) adv))
    (SM_DT_TCR_Advantage (chainCutTargetCollisionReduction
      (PqVcv.Shrincs.hashInstance d) (PqVcv.Shrincs.encoding d) K (Interval.full d) adv))
    (SM_DT_UD_Advantage (chainUndetectabilityReduction
      (PqVcv.Shrincs.hashInstance d) (PqVcv.Shrincs.encoding d) K (Interval.full d)
      PqVcv.Shrincs.chains_pos PqVcv.Shrincs.digitBits_pos adv))
    (SM_DT_PRE_Advantage (chainPreimageReduction
      (PqVcv.Shrincs.hashInstance d) (PqVcv.Shrincs.encoding d) K (Interval.full d)
      PqVcv.Shrincs.chains_pos PqVcv.Shrincs.digitBits_pos adv))

/-- `PqVcv.Shrincs.fxmss_bound` with its right-hand side named `fxmssTerm`. -/
theorem fxmss_le (qs : ℕ) (adv : PqVcv.Shrincs.Adversary d)
    (h : SyncSignatureAlg.SigningQueryBound qs adv) :
    (PqVcv.Shrincs.scheme d K).strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      fxmssTerm d K qs adv :=
  PqVcv.Shrincs.fxmss_bound d K qs adv h

/-- The channel adversary's query budget: at most `qh` hash queries and `qs`
stateless signing queries, counted as `PqVcv.Channel.channel_pq` counts them,
and at most `qf` stateful signing queries. -/
def BothQueryBound {Ctx : Type} (adv : BothAdversary d Ctx) (qh qs qf : ℕ) : Prop :=
  ∀ pk, IsQueryBoundP (adv.main pk) (onLeft (IsHashQuery (hs := hashSpec core) (M := List UInt8)
      (S := GeneralScheme.SignatureCore params core))) qh ∧
    IsQueryBoundP (adv.main pk) (onLeft (IsSignQuery (hs := hashSpec core) (M := List UInt8)
      (S := GeneralScheme.SignatureCore params core))) qs ∧
    IsQueryBoundP (adv.main pk) (fun t => t.isRight) qf

/-- A budget through a computation that makes no counted query, then `oa`,
then a continuation that makes none. -/
theorem isQueryBoundP_around {ι' : Type} {spec : OracleSpec ι'} {p : ι' → Prop} [DecidablePred p]
    {α β γ : Type} {pre : OracleComp spec α} {oa : α → OracleComp spec β}
    {post : β → OracleComp spec γ} {n : ℕ} (hpre : IsQueryBoundP pre p 0)
    (hoa : ∀ a, IsQueryBoundP (oa a) p n) (hpost : ∀ b, IsQueryBoundP (post b) p 0) :
    IsQueryBoundP (pre >>= fun a => oa a >>= post) p n := by
  simpa using isQueryBoundP_bind hpre fun a _ => isQueryBoundP_bind (hoa a) fun b _ => hpost b

/-- The stateless forger makes the adversary's hash and stateless signing
queries and no others that the stateless bound counts. -/
theorem romQueryBound_reductionX {Ctx : Type} (r : BothRule d Ctx) (adv : BothAdversary d Ctx)
    {qh qs qf : ℕ} (hadv : BothQueryBound d adv qh qs qf) :
    (⟨(reductionX (StatelessX e optRand) (StatefulY d K) r adv (kyShared d)).main⟩ :
      StrongUnforgeableAdversary (StatelessX e optRand)).RomQueryBound qh qs := by
  intro pk
  refine ⟨?_, ?_⟩
  · simp only [reductionX]
    refine isQueryBoundP_around ?_ (fun a => ?_) (fun b => ?_)
    · exact isQueryBoundP_liftM_liftM (fun n h => h) _
    · exact isQueryBoundP_runWithSigningKernel _
        (fun _ _ => isQueryBoundP_liftM_liftM (fun n h => h) _) (hadv _).1 _
    · trivial
  · simp only [reductionX]
    refine isQueryBoundP_around ?_ (fun a => ?_) (fun b => ?_)
    · exact isQueryBoundP_liftM_liftM (fun n h => h) _
    · exact isQueryBoundP_runWithSigningKernel _
        (fun _ _ => isQueryBoundP_liftM_liftM (fun n h => h) _) (hadv _).2.1 _
    · trivial

/-- The stateful forger makes the adversary's stateful signing queries and no
other signing query. -/
theorem signingQueryBound_reductionY {Ctx : Type} (r : BothRule d Ctx) (adv : BothAdversary d Ctx)
    {qh qs qf : ℕ} (hadv : BothQueryBound d adv qh qs qf) :
    SyncSignatureAlg.SigningQueryBound qf
      (reductionY (StatelessX e optRand) r adv (kxShared e)) := by
  intro pk
  simp only [reductionY]
  rw [show qf = 0 + (qf + 0) by simp]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_add _) fun a _ =>
    isQueryBoundP_bind ?_ fun b _ => ?_
  · exact isQueryBoundP_runWithSigningOracle_swap _ _ _ (hadv _).2.2
  · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_add _) fun _ => trivial

/-- **The channel with both SHRINCS paths (random oracle model for the
stateless path, standard model for the stateful path).** Let the channel
adversary make, for every pair of public keys, at most `qh` hash queries, `qs`
stateless signing queries and `qf` stateful signing queries, where the
stateful signing oracle answers only the first request at each leaf (rule
LF1). Then its advantage is at most

* `securityBound` of the SHRINCS stateless parameters at `qh` and `qs`, the
  bound of `PqVcv.Shrincs.Stateless.stateless_bound` applied to the named
  stateless forger `reductionX`;
* `fxmssTerm d K qf` of the named stateful forger `reductionY` with its random
  oracles simulated by `romSim`, the bound of `PqVcv.Shrincs.fxmss_bound`;
* the probability that the named finder `collisionFinder` outputs a SHA-256
  collision. -/
theorem channel_shrincs {Ctx : Type} (r : BothRule d Ctx) (adv : BothAdversary d Ctx)
    {qh qs qf : ℕ} (hadv : BothQueryBound d adv qh qs qf) :
    TwoPath.channelAdvantage (StatelessX e optRand) (StatefulY d K) r adv (kyShared d)
        (ProbCompRuntime.rom (hashSpec core)) ≤
      securityBound params.params (256 ^ 16) 2 1 qh qs +
        fxmssTerm d K qf (romSim (reductionY (StatelessX e optRand) r adv (kxShared e))) +
          collisionAdvantage (ProbCompRuntime.rom (hashSpec core))
            (TwoPath.collisionFinder (StatelessX e optRand) (StatefulY d K) r adv
              (kyShared d)) := by
  let X := StatelessX e optRand
  let suf : StrongUnforgeableAdversary X :=
    ⟨(reductionX X (StatefulY d K) r adv (kyShared d)).main⟩
  have heuf : unforgeableAdvantage (ProbCompRuntime.rom (hashSpec core))
      (reductionX X (StatefulY d K) r adv (kyShared d)) ≤
      strongUnforgeableAdvantage (ProbCompRuntime.rom (hashSpec core)) suf := by
    rw [strongUnforgeableAdvantage_eq_euf_add_sameMessage]
    exact le_self_add
  have hY : (StatefulY d K).unforgeableAdvantage (ProbCompRuntime.rom (hashSpec core))
      (reductionY X r adv (kxShared e)) ≤
        fxmssTerm d K qf (romSim (reductionY X r adv (kxShared e))) := by
    refine (SyncSignatureAlg.unforgeableAdvantage_le_strongUnforgeableAdvantage _ _ _).trans ?_
    rw [strongUnforgeableAdvantage_romSim]
    exact fxmss_le d K qf _ (signingQueryBound_romSim
      (signingQueryBound_reductionY e optRand d r adv hadv))
  calc TwoPath.channelAdvantage X (StatefulY d K) r adv (kyShared d)
        (ProbCompRuntime.rom (hashSpec core))
      ≤ _ := channel_reduction_two X (StatefulY d K) r adv (kyShared d) (kxShared e) _
        (keygenCouple_shared e optRand d K)
    _ ≤ _ := by
      gcongr
      exact heuf.trans (stateless_bound e optRand (toPk <$> PqVcv.Shrincs.thf.seedGen) suf
        (romQueryBound_reductionX e optRand d K r adv hadv))

end Both

end PqVcv.Channel.Shrincs
