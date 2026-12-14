import PqVcv.Shrincs.Hash
import HashSig.GXMSS.Security.Unforgeability
import VCVio.CryptoFoundations.IncomparableEncoding.TargetSum

/-!
# The stateful path of SHRINCS as generalized XMSS

The stateful path of SHRINCS signs with WOTS+C one-time keys at the leaves
of an FXMSS tree. In the balanced shape of depth `d` the tree is a complete
binary tree with `2 ^ d` leaves at height `255 - d`. That is generalized
XMSS (Construction 3 of Drake, Khovratovich, Kudinov and Wagner, ePrint
2025/055), which VCVio formalizes as `GXMSS.scheme` with a standard-model
reduction of its synchronized strong unforgeability to properties of the
tweakable hash. This module instantiates it:

* `hashInstance d` is the GXMSS hash instance: the SHRINCS tweakable hash
  `thf`, chain steps under `WotsCHash` addresses, leaves under `WotsCPk` and
  inner nodes under `FxmssTree`, at the heights of a balanced tree of depth
  `d`.
* `encoding d` is WOTS+C as a target-sum encoding (DKKW25 Construction 6):
  the 32 four-bit digits of `H_grind` over the message digest
  `H_msg_sf`, accepted when they sum to 240.
* `scheme d K` is `GXMSS.scheme (hashInstance d) (encoding d) K`.

The epoch of a signature is its leaf index, and the synchronized game's
signing oracle answers only the first request at each epoch. That is the
rule that no leaf signs twice. The channel enforces it in its ledger: the
Lean model of the ledger proves `ledger_no_leaf_reuse` (in
`docs/formal/lean`, `PqChannels.Ledger.Properties`), that no node sends two
`commitment_signed` messages with one commitment number and different
digests, and the commitment number is the leaf. `PqVcv.Shrincs.Ledger`
states the step from that property to the game's oracle.

## Where the model differs from SHRINCS

The reductions are about `scheme d K`. These are the ways it differs from
the stateful path that btclean transcribes. Each is a gap the reduction
does not cover.

* **The signer's randomness.** GXMSS draws chain starts uniformly and draws
  each retry's randomizer `(R, counter)` uniformly, up to `K` attempts.
  SHRINCS derives chain starts as `PRF(pk_seed, sk_seed, ADRS)`, derives
  `R` as `PRF_msg_sf(sk_prf, ...)` and scans the counters `0, 1, ...` for
  the first that grinds. VCVio's `GXMSS.PRFDerived` covers PRF-derived
  starts at the cost of one PRF advantage, but its retry law needs
  independent randomizers, which a counter scan over one `R` does not give.
* **The shape.** Only the balanced shape is covered. The unbalanced shape
  is a different tree.
* **Other leaf heights.** The SHRINCS verifier reads the leaf height from
  the signature. A forgery that claims a leaf height other than `255 - d`
  under a key of depth `d` is not a forgery in this game.
* **The verifier's byte checks.** The verifier here takes a decoded
  signature. `PqVcv.Shrincs.Vectors` decodes the reference's byte
  signatures for the vector checks.
-/

namespace PqVcv.Shrincs

open IncomparableEncoding OracleComp OracleSpec TweakableHash SyncSignatureAlg
open GXMSS.Unforgeability GXMSS.Interval.Reductions.Chain GXMSS.IntervalMerkle
open GXMSS.Interval.Unforgeability GXMSS.Interval.Reductions
open scoped ENNReal

/-- The number of WOTS+C chains. -/
abbrev chains : ℕ := 32

/-- The bits per WOTS+C digit, so a chain has `2 ^ 4 = 16` positions. -/
abbrev digitBits : ℕ := 4

/-- The WOTS+C digit sum, `WOTS_C_CONSTANT_SUM` of the reference. -/
abbrev targetSum : ℕ := 240

/-- The height of the leaves of a balanced FXMSS tree of depth `d`. -/
def leafHeight (d : ℕ) : ℕ := 255 - d

/-- The tree tweak of GXMSS level `z` and index `t`: the leaf's `WotsCPk` address
at level 0, and an `FxmssTree` address above it. -/
def treeAdrs (d : ℕ) (z t : ℕ) : Adrs :=
  if z = 0 then .wotsCPk (leafHeight d) t else .fxmssTree (leafHeight d + z) t

theorem one_injective : Function.Injective Input.one := fun _ _ h => by cases h; rfl

theorem two_injective : Function.Injective (fun p : Node × Node => Input.two p.1 p.2) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  cases h
  rfl

theorem many_injective :
    Function.Injective (fun xs : Fin chains → Node => Input.many (Vector.ofFn xs)) := by
  intro a b h
  have h' : Vector.ofFn a = Vector.ofFn b := Input.many.inj h
  funext i
  have := congrArg (fun v : Vector Node chains => v[i]) h'
  simpa using this

theorem chainTweak_injective (d : ℕ) :
    Function.Injective (fun c : Fin (2 ^ d) × Fin chains × Fin (2 ^ digitBits - 1) =>
      Adrs.wotsCHash (leafHeight d) c.1 c.2.1 c.2.2) := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  obtain ⟨-, h1, h2, h3⟩ := Adrs.wotsCHash.inj h
  simp only [Prod.mk.injEq]
  exact ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3⟩

theorem treeTweak_injective (d : ℕ) :
    Function.Injective (fun t : Fin (d + 1) × Fin (2 ^ d) => treeAdrs d t.1 t.2) := by
  rintro ⟨⟨a1, ha1⟩, a2⟩ ⟨⟨b1, hb1⟩, b2⟩ h
  simp only [treeAdrs] at h
  by_cases h₁ : a1 = 0 <;> by_cases h₂ : b1 = 0 <;> simp only [h₁, h₂, ite_true, ite_false] at h
  · obtain ⟨-, h⟩ := Adrs.wotsCPk.inj h
    subst h₁ h₂
    simp only [Prod.mk.injEq, true_and]
    exact Fin.ext h
  · cases h
  · cases h
  · obtain ⟨hz, ht⟩ := Adrs.fxmssTree.inj h
    simp only [Prod.mk.injEq]
    exact ⟨Fin.ext (by simp only; omega), Fin.ext ht⟩

theorem chain_ne_tree (d : ℕ) (c : Fin (2 ^ d) × Fin chains × Fin (2 ^ digitBits - 1))
    (t : Fin (d + 1) × Fin (2 ^ d)) :
    Adrs.wotsCHash (leafHeight d) c.1 c.2.1 c.2.2 ≠ treeAdrs d t.1 t.2 := by
  unfold treeAdrs
  split_ifs <;> simp

/-- The GXMSS hash instance of a balanced FXMSS tree of depth `d` with WOTS+C
leaves: SHRINCS's tweakable hash under its stateful addresses. -/
def hashInstance (d : ℕ) : GXMSS.HashInstance Node Adrs Input Node d digitBits chains where
  thf := thf
  digestInput := ⟨Input.one, one_injective⟩
  pairInput := ⟨fun p => Input.two p.1 p.2, two_injective⟩
  vectorInput := ⟨fun xs => Input.many (Vector.ofFn xs), many_injective⟩
  chainTweak := ⟨fun c => .wotsCHash (leafHeight d) c.1 c.2.1 c.2.2, chainTweak_injective d⟩
  treeTweak := ⟨fun t => treeAdrs d t.1 t.2, treeTweak_injective d⟩
  chain_ne_tree := chain_ne_tree d

/-- The message the stateful path signs: the FXMSS root `sf_root`, which the
message hash binds, and the bound message `0x00 ‖ len(ctx) ‖ ctx ‖ sl_root ‖ M`.
The bound message carries the other path's root. -/
abbrev Msg := Node × List UInt8

/-- A WOTS+C randomizer: `R` and the grinding counter. -/
abbrev Rand := Node × Fin (2 ^ 16)

/-- The 32 four-bit digits of a 16-byte hash, high nibble first.
btclean: `base2b x 4 32`. -/
def digits (x : Node) : Codeword chains (2 ^ digitBits) := fun i =>
  ⟨((x.get ⟨i.val / 2, by have := i.isLt; unfold chains at this; omega⟩).toNat >>> (4 * (1 - i.val % 2))) % 2 ^ digitBits,
    Nat.mod_lt _ (by norm_num)⟩

/-- The WOTS+C message hash as a tweakable hash keyed by the public seed and
tweaked by the leaf `(height, index)`: the digits of
`H_grind(pk_seed, leaf, H_msg_sf(R, pk_seed, sf_root, leaf, M), counter)`. -/
def msgHash : TweakableHash Node (ℕ × ℕ) (Msg × Rand) (Codeword chains (2 ^ digitBits)) where
  seedGen := $ᵗ Node
  eval pkSeed leaf mr :=
    digits (hGrind pkSeed leaf.1 leaf.2
      (hMsgSf mr.2.1 pkSeed mr.1.1 leaf.1 leaf.2 mr.1.2) mr.2.2.val)

/-- The target-sum parameters of WOTS+C at depth `d`: the message hash, and the
leaf `(255 - d, index)` as the tweak of an epoch. -/
def encParams (d : ℕ) :
    TargetSum.Parameters Node Msg Rand (Fin (2 ^ d)) (ℕ × ℕ) chains digitBits targetSum where
  thf := msgHash
  epochToTweak e := (leafHeight d, e.val)

/-- WOTS+C as an incomparable encoding: the digits when they sum to 240, and
failure otherwise. btclean: `wotsCMapDigest`. -/
def encoding (d : ℕ) : IncomparableEncoding Node Msg Rand (Fin (2 ^ d)) chains (2 ^ digitBits) :=
  TargetSum.encoding (encParams d)

/-- WOTS+C never encodes to a word whose every digit is 15, since 240 is not
`32 * 15`. -/
theorem encoding_noMaximumOutput (d : ℕ) : (encoding d).NoMaximumOutput :=
  TargetSum.noMaximumOutput_of_target_ne_max (encParams d) (by norm_num)

/-- The leaf of an epoch determines the epoch, so the encoding's tweak map is
injective. -/
theorem epochToTweak_injective (d : ℕ) : Function.Injective (encParams d).epochToTweak := by
  intro a b h
  simp only [encParams, Prod.mk.injEq, true_and] at h
  exact Fin.ext h

/-- **The stateful path of SHRINCS** with a balanced FXMSS tree of depth `d`
and a retry budget of `K`, as a synchronized signature scheme whose epochs are
the leaves. -/
def scheme (d K : ℕ) :
    SyncSignatureAlg ProbComp Msg (GXMSS.PublicKey Node Node) (GXMSS.SecretKey Node Node d chains)
      (GXMSS.Signature Rand Node d chains) (Fin (2 ^ d)) :=
  GXMSS.scheme (hashInstance d) (encoding d) K

/-- An adversary against the stateful path: given the public key, it asks for
signatures on messages at leaves of its choice and outputs a forgery. -/
abbrev Adversary (d : ℕ) :=
  SyncSignatureAlg.UnforgeableAdversary unifSpec (GXMSS.PublicKey Node Node) (Fin (2 ^ d)) Msg
    (GXMSS.Signature Rand Node d chains)

/-- WOTS+C has a positive number of chains. -/
theorem chains_pos : 0 < chains := by decide

/-- WOTS+C has a positive digit width. -/
theorem digitBits_pos : 0 < digitBits := by decide

/-- **The FXMSS tree reduction (standard model).** An adversary against the
synchronized strong unforgeability of the stateful path, with a balanced
FXMSS tree of depth `d`, retry budget `K` and at most `qs` signing requests,
forges with probability at most the sum of the advantages of six named
reductions, each built from the adversary by VCVio's GXMSS proof:

* SM-DT-TCR of the tweakable hash on the Merkle tree, at the paper's
  allowance of `2 * 2 ^ d * 32 * 16` targets
  (`merkleTargetCollisionAdversaryAtCapacity`);
* target-collision resistance of WOTS+C as an encoding, at `qs` records and
  `K` retries (`encodingTargetCollisionReduction`);
* SM-DT-TCR of the chain hash, twice (`sameMessageRandomizerChain...` and
  `chainCut...`);
* `2 ^ d * 32 * 15` times SM-DT-PRE of the chain hash
  (`chainPreimageReduction`);
* `2 ^ d * 32 * 15 ^ 2` times SM-DT-UD of the chain hash
  (`chainUndetectabilityReduction`).

`StrongUnforgeabilityReductionBound` is VCVio's statement that, when the
adversary makes at most `qs` signing requests, its advantage is at most
`reductionBound` of those six advantages. The game's signing oracle answers
only the first request at each leaf. -/
theorem fxmss_bound (d K qs : ℕ)
    (adv : Adversary d) :
    StrongUnforgeabilityReductionBound (hashInstance d) (encoding d) K qs adv
      (merkleTargetCollisionAdversaryAtCapacity (hashInstance d) (encoding d) K
        (Interval.full d) adv (2 * 2 ^ d * chains * 2 ^ digitBits))
      (encodingTargetCollisionReduction (hashInstance d) (encoding d) qs K
        (Interval.full d) adv)
      (sameMessageRandomizerChainTargetCollisionReduction (hashInstance d) (encoding d) K
        (Interval.full d) adv)
      (chainCutTargetCollisionReduction (hashInstance d) (encoding d) K
        (Interval.full d) adv)
      (chainUndetectabilityReduction (hashInstance d) (encoding d) K (Interval.full d)
        chains_pos digitBits_pos adv)
      (chainPreimageReduction (hashInstance d) (encoding d) K (Interval.full d)
        chains_pos digitBits_pos adv) :=
  strong_unforgeability_reduction_bound_paper_cap (hashInstance d) (encoding d) K qs
    chains_pos digitBits_pos (encoding_noMaximumOutput d) adv

/-- **The WOTS+C one-time reduction (standard model).** WOTS+C as a one-time
signature is the instance at depth 0: one leaf, whose public key is the
compression of its 32 chain tops, and no tree above it. An adversary that
asks for at most one signature (the oracle answers only the first request
at the one leaf) and outputs a strong forgery succeeds with probability at
most the same six advantages, with `32 * 15 = 480` times the chain
preimage advantage and `32 * 15 ^ 2 = 7200` times the chain undetectability
advantage. -/
theorem wotsC_bound (K qs : ℕ)
    (adv : Adversary 0) :
    StrongUnforgeabilityReductionBound (hashInstance 0) (encoding 0) K qs adv
      (merkleTargetCollisionAdversaryAtCapacity (hashInstance 0) (encoding 0) K
        (Interval.full 0) adv (2 * 2 ^ 0 * chains * 2 ^ digitBits))
      (encodingTargetCollisionReduction (hashInstance 0) (encoding 0) qs K
        (Interval.full 0) adv)
      (sameMessageRandomizerChainTargetCollisionReduction (hashInstance 0) (encoding 0) K
        (Interval.full 0) adv)
      (chainCutTargetCollisionReduction (hashInstance 0) (encoding 0) K
        (Interval.full 0) adv)
      (chainUndetectabilityReduction (hashInstance 0) (encoding 0) K (Interval.full 0)
        chains_pos digitBits_pos adv)
      (chainPreimageReduction (hashInstance 0) (encoding 0) K (Interval.full 0)
        chains_pos digitBits_pos adv) :=
  fxmss_bound 0 K qs adv

/-- The coefficients of the chain terms at depth 0: `480` preimage and `7200`
undetectability games. -/
theorem wotsC_coefficients :
    (2 ^ 0) * chains * (2 ^ digitBits - 1) = 480 ∧
      (2 ^ 0) * chains * (2 ^ digitBits - 1) ^ 2 = 7200 := by
  decide

end PqVcv.Shrincs
