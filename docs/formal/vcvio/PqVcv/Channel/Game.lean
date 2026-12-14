import PqVcv.Channel.TapTree
import VCVio.CryptoFoundations.SignatureAlg.Wire

/-!
# The channel game

The channel's outputs are trees of leaves (`PqVcv.Channel.Tree`). A leaf that
belongs to the holder of a key requires a signature under that key on the
spend's signature hash. The game asks whether an adversary can spend such an
output without the holder's signature.

## The game

The holder's key comes from a signature scheme `X`, with its ambient oracles
`spec` (random oracles in the instances). The adversary receives the
holder's public key and a signing oracle that signs any message under the
holder's key; this covers every signature an honest holder releases, since
it signs only some messages. The adversary also has the ambient oracles,
and picks everything else itself: the counterparty's keys, the output
trees, the spending transaction. It outputs a `Spend`: an output tree, a
spend context, a leaf, a path and stack items.

It wins (`wins`) when

* the spend is accepted (`accepted`): the climb from the leaf along the path
  reaches the tree's root, the leaf's other conditions hold (`Rule.other`),
  and if the leaf needs the holder's key (`Rule.needs`), its stack carries a
  signature (`Rule.sigOf`) that `X.verify` accepts under the holder's key
  on the spend's signature hash (`Rule.sighash`);
* the spent leaf is not a leaf of the tree that the holder's key is not
  needed for, so spending such a leaf as the tree allows is no win; and
* the holder's signing oracle was never asked to sign that signature hash.

`Rule` keeps the base-layer rule abstract. A rule that checks more than the
game checks (the other half of a hybrid leaf, for instance) accepts fewer
spends, so the game's bound holds for it as well. The chain package proves
what the real rule's checks are (`LeanScript.Pq.Output.leafEnv_sigOk_iff`:
a leaf's signature check is the scheme's verification on the signature
hash); the game restates that shape and does not import it. In the chain
package the signature hash also depends on the hash-type byte carried in
the signature item, which `Rule.sighash` does not read: a rule embeds it by
putting the hash type in the context and having `Rule.other` check that the
item's byte matches. That embedding is by hand.

## The reduction

`channel_reduction` proves, for every runtime of the ambient oracles,

  `channelAdvantage ≤ unforgeableAdvantage (reduction adv) + collisionAdvantage (collisionFinder adv)`.

`reduction adv` is an EUF-CMA adversary against `X`: it runs `adv` against
its own signing oracle and outputs the spend's signature hash with the
signature from the spend's stack. `collisionFinder adv` runs the same
game and outputs `extract` of the spend: a SHA-256 collision whenever the
spent leaf is not a leaf of the tree. The two are named programs built from
`adv`; neither is assumed to exist.

Each run of the game in which the adversary wins is a run in which one of
them wins: if the spent leaf is a leaf of the tree, the holder's key is
needed, so the stack carries a valid signature on a hash the oracle never
signed; otherwise `extract` finds a collision
(`PqVcv.Channel.mem_paths_of_extract_eq_none`,
`PqVcv.Channel.collision_of_extract_eq_some`).
-/

namespace PqVcv.Channel

open OracleSpec OracleComp SignatureAlg MeasureTheory
open scoped ENNReal

/-- The stack items of a spend. -/
abbrev Stack := List (List UInt8)

/-- The base-layer rule as the game sees it. -/
structure Rule (M PK S Ctx : Type) where
  /-- Whether spending the leaf needs the holder of `pk`. -/
  needs : PK → Leaf → Bool
  /-- The signature under the holder's key that the stack items carry, if any. -/
  sigOf : Leaf → Stack → Option S
  /-- The signature hash of a spend of the leaf in the context. -/
  sighash : Ctx → Leaf → M
  /-- Every other condition of the leaf on the stack items, in the context. -/
  other : PK → Ctx → Leaf → Stack → Bool
  /-- A placeholder for the signature of a spend that carries none. -/
  noSig : S

/-- What the adversary outputs: an output tree, and a spend of it. -/
structure Spend (Ctx : Type) where
  /-- The output's tree. -/
  tree : Tree
  /-- The spending transaction and everything else the signature hash covers. -/
  ctx : Ctx
  /-- The revealed leaf. -/
  leaf : Leaf
  /-- The revealed path, siblings from the root down. -/
  path : List Hash32
  /-- The stack items. -/
  stack : Stack

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S Ctx : Type}

/-- An adversary in the channel game against the holder's scheme `X`. -/
structure Adversary (X : SignatureAlg (OracleComp spec) M PK SK S) (Ctx : Type) where
  /-- Given the holder's public key, with the ambient oracles and the holder's
  signing oracle, output a spend. -/
  main : PK → OracleComp (spec + (M →ₒ S)) (Spend Ctx)

open scoped Classical

namespace Rule

variable (r : Rule M PK S Ctx)

/-- The signature hash a spend's holder signature must sign. -/
def message (sp : Spend Ctx) : M := r.sighash sp.ctx sp.leaf

/-- The holder signature a spend carries, or the placeholder when it carries none. -/
def signature (sp : Spend Ctx) : S := (r.sigOf sp.leaf sp.stack).getD r.noSig

/-- Whether the rule accepts the spend, given the verdict `v` of the holder
scheme's verification of `signature` on `message`. -/
def accepted (pk : PK) (sp : Spend Ctx) (v : Bool) : Bool :=
  decide (climb sp.leaf sp.path = sp.tree.root) && r.other pk sp.ctx sp.leaf sp.stack &&
    (!r.needs pk sp.leaf || ((r.sigOf sp.leaf sp.stack).isSome && v))

/-- Whether a spend wins: accepted, not a spend of a leaf of the tree that does
not need the holder, and on a signature hash the holder never signed. -/
noncomputable def wins (pk : PK) (sp : Spend Ctx) (log : QueryLog (M →ₒ S)) (v : Bool) :
    Bool :=
  r.accepted pk sp v && (!decide (sp.leaf ∈ sp.tree.leaves) || r.needs pk sp.leaf) &&
    !log.wasQueried (r.message sp)

end Rule


/-- The channel game: key generation for the holder, the adversary's run
with the holder's signing oracle, and the verification of the holder
signature that the spend carries. -/
noncomputable def channelExperiment {X : SignatureAlg (OracleComp spec) M PK SK S} (r : Rule M PK S Ctx)
    (adv : Adversary X Ctx) : OracleComp spec Bool := do
  let (pk, sk) ← X.keygen
  let (sp, log) ← X.runWithSigningOracle pk sk (adv.main pk)
  let v ← X.verify pk (r.message sp) (r.signature sp)
  return r.wins pk sp log v

/-- The adversary's probability of winning the channel game, with the ambient
oracles answered as `runtime` specifies. -/
noncomputable def channelAdvantage {X : SignatureAlg (OracleComp spec) M PK SK S}
    (r : Rule M PK S Ctx) (runtime : ProbCompRuntime (OracleComp spec))
    (adv : Adversary X Ctx) : ℝ≥0∞ :=
  runtime.evalDist (channelExperiment r adv) {true}

/-- **The forger.** An EUF-CMA adversary against `X`: run the channel
adversary with the signing oracle of the EUF-CMA game and output the
spend's signature hash and holder signature. -/
def reduction {X : SignatureAlg (OracleComp spec) M PK SK S} (r : Rule M PK S Ctx)
    (adv : Adversary X Ctx) : UnforgeableAdversary X where
  main pk := (fun sp => (r.message sp, r.signature sp)) <$> adv.main pk

/-- **The collision finder.** Run the channel game and output what `extract`
finds on the spend. -/
def collisionFinder {X : SignatureAlg (OracleComp spec) M PK SK S} (r : Rule M PK S Ctx)
    (adv : Adversary X Ctx) : OracleComp spec (Option (List UInt8 × List UInt8)) := do
  let (pk, sk) ← X.keygen
  let (sp, _) ← X.runWithSigningOracle pk sk (adv.main pk)
  let _ ← X.verify pk (r.message sp) (r.signature sp)
  return extract sp.tree sp.leaf sp.path

/-- Whether an output is a SHA-256 collision. -/
def isCollision : Option (List UInt8 × List UInt8) → Bool
  | none => false
  | some p => decide (IsCollision p)

/-- The probability that a program outputs a SHA-256 collision, with the
ambient oracles answered as `runtime` specifies. -/
noncomputable def collisionAdvantage (runtime : ProbCompRuntime (OracleComp spec))
    (finder : OracleComp spec (Option (List UInt8 × List UInt8))) : ℝ≥0∞ :=
  runtime.evalDist (do let o ← finder; return isCollision o) {true}

/-- Every win of the channel game is a win of the forger or of the collision
finder on the same run. -/
theorem wins_imp {r : Rule M PK S Ctx} {pk : PK} {sp : Spend Ctx} {log : QueryLog (M →ₒ S)}
    {v : Bool} (h : r.wins pk sp log v = true) :
    (!log.wasQueried (r.message sp) && v) = true ∨
      isCollision (extract sp.tree sp.leaf sp.path) = true := by
  simp only [Rule.wins, Rule.accepted, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨hclimb, _⟩, hsig⟩, hmem⟩, hfresh⟩ := h
  cases he : extract sp.tree sp.leaf sp.path with
  | some p =>
    right
    simp [isCollision, collision_of_extract_eq_some sp.tree sp.leaf sp.path hclimb he]
  | none =>
    left
    have hl : sp.leaf ∈ sp.tree.leaves :=
      List.mem_map.mpr ⟨_, mem_paths_of_extract_eq_none sp.tree sp.leaf sp.path he, rfl⟩
    have hneeds : r.needs pk sp.leaf = true := by
      rcases hmem with h | h
      · exact absurd hl h
      · exact h
    rcases hsig with h | h
    · simp [hneeds] at h
    · simp [hfresh, h.2]

/-- **The channel reduction.** For every runtime of the ambient oracles, the
channel adversary's advantage is at most the EUF-CMA advantage of
`reduction r adv` against the holder's scheme plus the probability that
`collisionFinder r adv` outputs a SHA-256 collision. -/
theorem channel_reduction {X : SignatureAlg (OracleComp spec) M PK SK S}
    (r : Rule M PK S Ctx) (runtime : ProbCompRuntime (OracleComp spec))
    (adv : Adversary X Ctx) :
    channelAdvantage r runtime adv ≤
      unforgeableAdvantage runtime (reduction r adv) +
        collisionAdvantage runtime (collisionFinder r adv) := by
  let : MeasurableSpace (PK × Spend Ctx × QueryLog (M →ₒ S) × Bool) := ⊤
  let joint : OracleComp spec (PK × Spend Ctx × QueryLog (M →ₒ S) × Bool) := do
    let (pk, sk) ← X.keygen
    let (sp, log) ← X.runWithSigningOracle pk sk (adv.main pk)
    let v ← X.verify pk (r.message sp) (r.signature sp)
    pure (pk, sp, log, v)
  let win : PK × Spend Ctx × QueryLog (M →ₒ S) × Bool → Bool := fun t =>
    r.wins t.1 t.2.1 t.2.2.1 t.2.2.2
  let euf : PK × Spend Ctx × QueryLog (M →ₒ S) × Bool → Bool := fun t =>
    !t.2.2.1.wasQueried (r.message t.2.1) && t.2.2.2
  let coll : PK × Spend Ctx × QueryLog (M →ₒ S) × Bool → Bool := fun t =>
    isCollision (extract t.2.1.tree t.2.1.leaf t.2.1.path)
  have hwin : Measurable win := Measurable.of_discrete
  have heuf : Measurable euf := Measurable.of_discrete
  have hcoll : Measurable coll := Measurable.of_discrete
  have hWin : runtime.evalDist (channelExperiment r adv) = (runtime.evalDist joint).map win := by
    rw [← runtime.evalDist_bind_pure joint win hwin]
    congr 1
    simp only [channelExperiment, win, joint, monad_norm]
  have hEuf : runtime.evalDist (unforgeableExperiment (reduction r adv)) =
      (runtime.evalDist joint).map euf := by
    rw [← runtime.evalDist_bind_pure joint euf heuf]
    congr 1
    simp only [unforgeableExperiment, reduction, Wire.runWithSigningOracle_map]
    simp only [euf, joint, monad_norm]
    simp only [Function.comp_apply, pure_bind, Prod.map_fst, Prod.map_snd, id_eq]
  have hColl : runtime.evalDist (do let o ← collisionFinder r adv; return isCollision o) =
      (runtime.evalDist joint).map coll := by
    rw [← runtime.evalDist_bind_pure joint coll hcoll]
    congr 1
    simp only [collisionFinder, coll, joint, monad_norm]
  rw [channelAdvantage, unforgeableAdvantage, collisionAdvantage, hWin, hEuf, hColl,
    Measure.map_apply hwin (measurableSet_singleton true),
    Measure.map_apply heuf (measurableSet_singleton true),
    Measure.map_apply hcoll (measurableSet_singleton true)]
  calc _ ≤ (runtime.evalDist joint) (euf ⁻¹' {true} ∪ coll ⁻¹' {true}) := by
        apply measure_mono
        intro t ht
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union] at ht ⊢
        exact wins_imp ht
    _ ≤ _ := measure_union_le _ _

end PqVcv.Channel
