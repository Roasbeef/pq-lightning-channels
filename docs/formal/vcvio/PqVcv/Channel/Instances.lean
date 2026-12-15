import PqVcv.Channel.Game
import PqVcv.P521
import PqVcv.Shrincs.Stateless

/-!
# The channel game at P-521 and at SHRINCS

`PqVcv.Channel.channel_reduction` bounds the channel game for any scheme the
holder's key comes from. Every leaf of the channel that belongs to the
holder needs a P-521 signature from it: an ECC leaf needs only that, and a
hybrid leaf needs it and then a SHRINCS signature. This module instantiates
the game twice.

* `channel_ecc`: the holder's scheme is libp521's P-521 Schnorr in the
  random oracle model (the hash `H(m, R)` is a random oracle). A channel
  adversary's advantage is at most the EUF-CMA advantage of the forger
  `reduction r adv` against P-521 plus the collision finder's probability,
  and libp521's reduction turns the forger into a discrete-logarithm solver
  with the success probability of `PqVcv.P521.channel_euf_cma`.
* `channel_pq`: the holder's scheme is the stateless path of SHRINCS in the
  random oracle model of `PqVcv.Shrincs.Stateless`. This is the statement for
  the rule with ECC leaves disabled, where every accepted leaf of the holder
  is a hybrid leaf and needs a SHRINCS signature. The bound is
  `securityBound` of the SHRINCS parameters plus the collision finder's
  probability. No P-521 term and no discrete-logarithm assumption appear in
  it: the holder's P-521 key plays no part in the game, and a rule that also
  checks the P-521 half of a hybrid leaf only accepts fewer spends.
  `channel_pq` stands for a rule whose SHRINCS check accepts only the
  stateless path. SHRINCS's verifier also accepts the stateful path
  (`PqVcv.Shrincs.Binding.verify`), so a forgery on the stateful path is a
  spend that rule accepts and this game does not count; it is bounded by
  `PqVcv.Shrincs.fxmss_bound` in its own game, not here.
  `PqVcv.Channel.Shrincs.channel_shrincs` is the statement for a rule that
  accepts both paths.

In both, the game's verification of the holder's signature uses the
scheme's random-oracle model, while the base layer uses SHA-256; and the
collision term is about SHA-256 itself, with no oracle. The holder's stateful
SHRINCS signatures are not in either instance: the channel game here takes a
scheme with an ordinary signing oracle. `PqVcv.Channel.TwoPath` gives the
game a second, synchronized scheme, and `PqVcv.Channel.Shrincs` instantiates
it with both SHRINCS paths.
-/

namespace PqVcv.Channel

open OracleComp OracleSpec SignatureAlg DiffieHellman P521.Spec.SchnorrCurve
open scoped ENNReal

section Ecc

noncomputable section

set_option maxRecDepth 6000

local instance : Fintype Point := Fintype.ofFinite _
local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : SampleableType Point := SampleableType.ofFintype _

/-- The holder's P-521 scheme: libp521's Schnorr signatures over P-521 in
the random oracle model. -/
abbrev EccScheme := FiatShamir.inROM rSigma keyGen P521.Bytes

/-- The forger makes exactly the queries of the channel adversary: it maps the
adversary's output and asks nothing more. -/
theorem signHashQueryBound_reduction {Ctx : Type}
    (r : Rule P521.Bytes Point (Option XOnly × Scalar) Ctx) (adv : Adversary EccScheme Ctx)
    {qS qH : ℕ} (pk : Point)
    (h : FiatShamir.signHashQueryBound (M := P521.Bytes) (Commit := Option XOnly)
      (Chal := Scalar) (S' := Option XOnly × Scalar) (oa := adv.main pk) qS qH) :
    FiatShamir.signHashQueryBound (M := P521.Bytes) (Commit := Option XOnly)
      (Chal := Scalar) (S' := Option XOnly × Scalar) (oa := (reduction r adv).main pk) qS qH := by
  obtain ⟨hs, hh⟩ := h
  exact ⟨(isQueryBoundP_map_iff _ _ _).mpr hs, (isQueryBoundP_map_iff _ _ _).mpr hh⟩

/-- **The channel with ECC leaves (random oracle model, discrete logarithm).**
Let the channel adversary make, for every public key, at most
`qS = updates * perUpdate + extra` signing queries and `qH` hash queries.
Then its advantage is at most the EUF-CMA advantage `ε₀` of the named forger
`reduction r adv` against P-521 plus the probability that the named finder
`collisionFinder r adv` outputs a SHA-256 collision; and with
`ε = ε₀ - qS (qS + qH) 2 / n`, libp521's reduction
`FiatShamir.cmaReduction ... (reduction r adv) qH` solves the discrete
logarithm on P-521 with probability at least `ε (ε / (qH + 1) - 1 / n)`. -/
theorem channel_ecc {Ctx : Type} (r : Rule P521.Bytes Point (Option XOnly × Scalar) Ctx)
    (adv : Adversary EccScheme Ctx) (updates perUpdate extra qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := P521.Bytes) (Commit := Option XOnly)
      (Chal := Scalar) (S' := Option XOnly × Scalar) (oa := adv.main pk)
      (PqVcv.P521.channelSigns updates perUpdate extra) qH) :
    channelAdvantage r (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        adv ≤
      unforgeableAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
          P521.Bytes) (reduction r adv) +
        collisionAdvantage (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar)
          P521.Bytes) (collisionFinder r adv) ∧
    let qS := PqVcv.P521.channelSigns updates perUpdate extra
    let eps := unforgeableAdvantage
      (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes)
        (reduction r adv) - ((qS : ℝ≥0∞) * (qS + qH) * (2 * (P521.Spec.n : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Scalar) ≤
      Pr{let x ← (dlogExperiment P521.Spec.generator (unnormalize (FiatShamir.cmaReduction rSigma
        keyGen P521.Bytes (P521.NormalizedSchnorr.simulator Scalar P521.Spec.generator codec)
          (reduction r adv) qH)))}[x = true] :=
  ⟨channel_reduction r _ adv,
    PqVcv.P521.channel_euf_cma (reduction r adv) updates perUpdate extra qH
      fun pk => signHashQueryBound_reduction r adv pk (hQ pk)⟩

end

end Ecc

section Pq

open SLHDSA SLHDSA.Security SLHDSA.Concrete PqVcv.Shrincs.Stateless

variable (e : core.SkSeed ≃ core.Y) (optRand : PublicKeyCore core → ProbComp core.Y)
  (pkSeedDist : ProbComp core.PkSeed)

/-- The holder's SHRINCS scheme: the stateless path in the random oracle
model of `PqVcv.Shrincs.Stateless`. -/
abbrev PqScheme := romScheme core e optRand pkSeedDist

/-- **The channel with ECC leaves disabled (random oracle model, no discrete
logarithm).** Let the channel adversary make, for every public key, at most
`qh` hash queries and `qs` signing queries. Then its advantage is at most
`securityBound` of the SHRINCS stateless parameters at `qh` and `qs`, plus
the probability that the named finder `collisionFinder r adv` outputs a
SHA-256 collision. The first term is the bound of
`PqVcv.Shrincs.Stateless.stateless_bound` applied to the named forger
`reduction r adv`. -/
theorem channel_pq {Ctx : Type}
    (r : Rule (List UInt8) (PublicKeyCore core) (GeneralScheme.SignatureCore params core) Ctx)
    (adv : Adversary (PqScheme e optRand pkSeedDist) Ctx) {qh qs : ℕ}
    (hadv : ∀ pk, IsQueryBoundP (adv.main pk) (IsHashQuery (hs := hashSpec core) (M := List UInt8)
        (S := GeneralScheme.SignatureCore params core)) qh ∧
      IsQueryBoundP (adv.main pk) (IsSignQuery (hs := hashSpec core) (M := List UInt8)
        (S := GeneralScheme.SignatureCore params core)) qs) :
    channelAdvantage r (ProbCompRuntime.rom (hashSpec core)) adv ≤
      securityBound params.params (256 ^ 16) 2 1 qh qs +
        collisionAdvantage (ProbCompRuntime.rom (hashSpec core)) (collisionFinder r adv) := by
  let suf : StrongUnforgeableAdversary (PqScheme e optRand pkSeedDist) := ⟨(reduction r adv).main⟩
  have hq : suf.RomQueryBound qh qs := fun pk =>
    ⟨(isQueryBoundP_map_iff _ _ _).mpr (hadv pk).1, (isQueryBoundP_map_iff _ _ _).mpr (hadv pk).2⟩
  have heuf : unforgeableAdvantage (ProbCompRuntime.rom (hashSpec core)) (reduction r adv) ≤
      strongUnforgeableAdvantage (ProbCompRuntime.rom (hashSpec core)) suf := by
    rw [strongUnforgeableAdvantage_eq_euf_add_sameMessage]
    exact le_self_add
  calc channelAdvantage r (ProbCompRuntime.rom (hashSpec core)) adv
      ≤ _ := channel_reduction r _ adv
    _ ≤ _ := by
      gcongr
      exact heuf.trans (stateless_bound e optRand pkSeedDist suf hq)

end Pq

end PqVcv.Channel
