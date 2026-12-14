import P521Schnorr

/-!
# P-521 Schnorr as the channel uses it

The channel's ECC leaves and the first check of every hybrid leaf are P-521
Schnorr signatures. libp521's `lean-vcv` workspace reduces EUF-CMA of the
scheme to discrete logarithms on P-521 in the random-oracle model
(`P521.Spec.SchnorrCurve.p521_euf_cma`). This module imports that theorem
and states it with the number of signing queries a channel exposes under
one key. Nothing in libp521's proof is copied.

The bound is libp521's, in the inverse form that VCVio's Fiat-Shamir
reduction gives. With `qS` signing and `qH` hash queries, let

`ε = Adv - qS (qS + qH) 2 / n`,

where `n` is the order of the P-521 group. The reduction, VCVio's signing
simulator followed by the replay fork, solves discrete log with probability
at least `ε (ε / (qH + 1) - 1 / n)`.

Why this boundary: the channel's own numbers (how many signatures one key
makes over a channel's life) are a fact about the protocol, and the
reduction is a fact about the scheme. Keeping the two apart lets the
channel game (`PqVcv.Channel`) charge each key with its own count.

How the counts are chosen. Every update sends one `commitment_signed`.
It carries one commitment signature under the funding key's ECC half and
one signature per HTLC under the HTLC key; appendix A of the spec shows
that at most 70 HTLC signatures fit in one message. So over `U` updates the
funding key signs at most `U` commitments and the HTLC key at most `70 U`
HTLC transactions, and the closing flow and the sweeps add a fixed number
`extra`. `channelSigns` is that count for one key. Key derivation is not
modelled (see `docs/formal/README.md`), so each key is charged as an
independent key with its full count.

What is not covered: the message here is libp521's typed message and the
hash oracle is libp521's typed challenge oracle, not a shared byte-level
SHA-256. libp521's README lists the bridges it has from the byte verifier
to this game and the ones it lacks.
-/

namespace PqVcv.P521

open OracleComp OracleSpec DiffieHellman P521.Spec.SchnorrCurve
open scoped ENNReal

noncomputable section

set_option maxRecDepth 6000
set_option exponentiation.threshold 600

-- The same local instances under which libp521 states `p521_euf_cma`.
local instance : Fintype Point := Fintype.ofFinite _
local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : SampleableType Point := SampleableType.ofFintype _

/-- The number of signatures one P-521 key makes over a channel's life:
`perUpdate` signatures in each of `updates` updates, and `extra` more for
closing and sweeping. -/
def channelSigns (updates perUpdate extra : ℕ) : ℕ := updates * perUpdate + extra

/-- The most HTLC signatures one `commitment_signed` carries, from appendix A
of the spec (`htlc_capacity` in `docs/formal/chain`). -/
def htlcPerUpdate : ℕ := 70

/-- **The channel's P-521 bound (random-oracle model, reduction to discrete
log).** An EUF-CMA adversary against P-521 Schnorr that makes at most
`channelSigns updates perUpdate extra` signing queries and `qH` hash
queries gives libp521's discrete-log solver
`unnormalize (cmaReduction ... adv qH)` with success probability at least
`ε (ε / (qH + 1) - 1 / n)`, where `ε` is the adversary's advantage minus
`qS (qS + qH) 2 / n`. -/
theorem channel_euf_cma
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM rSigma keyGen P521.Bytes))
    (updates perUpdate extra qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := P521.Bytes) (Commit := Option XOnly)
      (Chal := Scalar) (S' := Option XOnly × Scalar) (oa := adv.main pk)
      (channelSigns updates perUpdate extra) qH) :
    let qS := channelSigns updates perUpdate extra
    let eps := SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) P521.Bytes) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (2 * (P521.Spec.n : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Scalar) ≤
      Pr{let x ← (dlogExperiment P521.Spec.generator (unnormalize (FiatShamir.cmaReduction rSigma
        keyGen P521.Bytes (P521.NormalizedSchnorr.simulator Scalar P521.Spec.generator codec) adv qH)))}[
        x = true] :=
  p521_euf_cma adv _ qH hQ

/-- The order of the P-521 group exceeds `2 ^ 520`. -/
theorem two_pow_520_le_n : 2 ^ 520 ≤ P521.Spec.n := by
  unfold P521.Spec.n
  decide

/-- **The simulation loss is negligible at the channel's counts.** With at
most `2 ^ 64` signing queries and `2 ^ 64` hash queries, the term
`qS (qS + qH) 2 / n` that `channel_euf_cma` subtracts is at most
`2 ^ 130 / 2 ^ 520`, which is `2 ^ -390`. A channel's signing count is far
below `2 ^ 64`: at one update per millisecond for a century, about `3.2 * 10 ^ 12`
updates, it is below `2 ^ 48` per key with `perUpdate = htlcPerUpdate`. -/
theorem loss_le (qS qH : ℕ) (hS : qS ≤ 2 ^ 64) (hH : qH ≤ 2 ^ 64) :
    (qS : ℝ≥0∞) * (qS + qH) * (2 * (P521.Spec.n : ℝ≥0∞)⁻¹) ≤
      (2 : ℝ≥0∞) ^ 130 * ((2 : ℝ≥0∞) ^ 520)⁻¹ := by
  have hS' : (qS : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast hS
  have hH' : (qH : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast hH
  calc (qS : ℝ≥0∞) * (qS + qH) * (2 * (P521.Spec.n : ℝ≥0∞)⁻¹)
      ≤ 2 ^ 64 * (2 ^ 64 + 2 ^ 64) * (2 * ((2 : ℝ≥0∞) ^ 520)⁻¹) := by
        gcongr
        exact_mod_cast two_pow_520_le_n
    _ = (2 : ℝ≥0∞) ^ 130 * ((2 : ℝ≥0∞) ^ 520)⁻¹ := by
        rw [← two_mul, ← mul_assoc, ← mul_assoc]
        congr 1
        norm_num

end

end PqVcv.P521
