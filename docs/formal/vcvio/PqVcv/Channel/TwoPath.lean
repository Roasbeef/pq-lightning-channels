import PqVcv.Channel.Game
import PqVcv.Channel.Commute

/-!
# The channel game with both SHRINCS paths

`PqVcv.Channel.channel_reduction` takes one holder scheme with an ordinary
signing oracle. SHRINCS has two paths under one public key: a stateless one,
which signs any message any number of times, and a stateful one, which signs
one message per leaf. Its verifier accepts a signature on either path. This
module states the channel game for a holder that has both, and reduces it to
the two schemes' own games and a SHA-256 collision.

The two keys need not be independent. The game draws `X`'s key and then
`Y`'s key from `ky` applied to `X`'s public key, so the second key may share
a public value with the first, as SHRINCS's two paths share `pk_seed`. The
independent game is the case `ky _ = Y.keygen`.

## The game

The holder has two keys: one of a scheme `X` with an ordinary signing oracle
(the stateless path) and one of a synchronized scheme `Y` (the stateful path)
whose signing oracle answers only the first request at each epoch, as
VCVio's `SyncSignatureAlg` defines it. The epoch is the leaf. The oracle's
history is the leaf discipline of rule LF1: no leaf signs two messages.
`PqVcv.Shrincs.Ledger.history_of_noReuse` is the step from the ledger's
`ledger_no_leaf_reuse` to this oracle: every signature a node releases is the
oracle's answer at its leaf.

The adversary gets both public keys, both signing oracles and the ambient
oracles. It outputs a spend, as in the one-scheme game. The rule's
`sigOf` reads the holder signature from the stack and says which path it is
on (`Sum.inl` for `X`, `Sum.inr` with its epoch for `Y`). A spend wins
(`Rule.wins`) when the climb reaches the root, the leaf's other conditions
hold, the leaf needs the holder and the signature verifies on its path, the
spent leaf is not a leaf of the tree that does not need the holder, and the
signature is fresh on its path: for `X`, the oracle never signed the
message; for `Y`, the message differs from the first one requested at the
signature's leaf (`SyncSignatureAlg.fresh`).

## The reduction

`channel_reduction_two` proves

  `channelAdvantage ≤ Adv^EUF-CMA_X(reductionX) + Adv^SY-UF-CMA_Y(reductionY) + Pr[collisionFinder finds a SHA-256 collision]`.

`reductionX` draws `Y`'s key itself and answers the stateful signing queries
with `Y`'s signer under the epoch discipline. `reductionY` draws `X`'s key
itself and answers the stateless signing queries with `X`'s signer. Running
the two oracles in either order gives the same run
(`PqVcv.Channel.Commute.run_comm`). `reductionY` gets `Y`'s public key
first and draws `X`'s key from `kx` applied to it. The two experiments
therefore draw the keys in opposite orders; the theorem takes as a
hypothesis (`KeygenCouple`) that the runtime does not distinguish the two
ways of drawing the pair. For independent keys this is `KeygenSwap`
(`keygenCouple_of_swap`). For SHRINCS's two paths under one `pk_seed`, in
the random oracle model, it is proved in `PqVcv.Channel.Shrincs`
(`keygenCouple_shared`).
-/

namespace PqVcv.Channel.TwoPath

open OracleSpec OracleComp SignatureAlg MeasureTheory PqVcv.Channel PqVcv.Channel.Commute
open scoped ENNReal

variable {ι : Type} {spec : OracleSpec ι} {Mx PKx SKx Sx My PKy SKy Sy E Ctx : Type}
  [DecidableEq E] [DecidableEq My]

/-- The base-layer rule as the two-path game sees it. -/
structure Rule (Mx PKx Sx My PKy Sy E Ctx : Type) where
  /-- Whether spending the leaf needs the holder of the keys. -/
  needs : PKx × PKy → Leaf → Bool
  /-- The holder signature that the stack items carry, if any, and its path:
  `Sum.inl` for the stateless path, `Sum.inr` with its leaf for the stateful one. -/
  sigOf : Leaf → Stack → Option (Sx ⊕ (E × Sy))
  /-- The message the stateless path signs for a spend of the leaf in the context. -/
  msgX : Ctx → Leaf → Mx
  /-- The message the stateful path signs for a spend of the leaf in the context. -/
  msgY : Ctx → Leaf → My
  /-- Every other condition of the leaf on the stack items, in the context. -/
  other : PKx × PKy → Ctx → Leaf → Stack → Bool
  /-- A placeholder stateless signature, for a spend that carries none. -/
  noSigX : Sx
  /-- A placeholder stateful leaf and signature, for a spend that carries none. -/
  noSigY : E × Sy

namespace Rule

variable (r : Rule Mx PKx Sx My PKy Sy E Ctx)

/-- The holder signature a spend carries. -/
def sig (sp : Spend Ctx) : Option (Sx ⊕ (E × Sy)) := r.sigOf sp.leaf sp.stack

/-- The stateless message of a spend. -/
def xMsg (sp : Spend Ctx) : Mx := r.msgX sp.ctx sp.leaf

/-- The stateful message of a spend. -/
def yMsg (sp : Spend Ctx) : My := r.msgY sp.ctx sp.leaf

/-- The stateless signature a spend carries, or the placeholder. -/
def xSig (sp : Spend Ctx) : Sx :=
  match r.sig sp with
  | some (.inl s) => s
  | _ => r.noSigX

/-- The stateful leaf and signature a spend carries, or the placeholder. -/
def ySig (sp : Spend Ctx) : E × Sy :=
  match r.sig sp with
  | some (.inr p) => p
  | _ => r.noSigY

/-- The stateful forgery a spend amounts to: its leaf, message and signature. -/
def yForgery (sp : Spend Ctx) : SyncSignatureAlg.Forgery E My Sy :=
  ((r.ySig sp).1, r.yMsg sp, (r.ySig sp).2)

/-- Whether the holder signature verifies on its path, given the verdict `vx`
of the stateless verification of `xSig` on `xMsg`. -/
def verdict (Y : SyncSignatureAlg (OracleComp spec) My PKy SKy Sy E) (pkY : PKy)
    (sp : Spend Ctx) (vx : Bool) : Bool :=
  match r.sig sp with
  | some (.inl _) => vx
  | some (.inr (e, s)) => Y.verify pkY e (r.yMsg sp) s
  | none => false

open scoped Classical in
/-- Whether the holder signature is fresh on its path. -/
noncomputable def fresh (sp : Spend Ctx) (log : QueryLog (Mx →ₒ Sx))
    (hist : SyncSignatureAlg.History E My Sy) : Bool :=
  match r.sig sp with
  | some (.inl _) => !log.wasQueried (r.xMsg sp)
  | some (.inr (e, s)) => SyncSignatureAlg.fresh hist (e, r.yMsg sp, s)
  | none => true

open scoped Classical in
/-- Whether a spend wins: accepted with a holder signature on either path,
not a spend of a leaf of the tree that does not need the holder, and fresh
on its path. -/
noncomputable def wins (Y : SyncSignatureAlg (OracleComp spec) My PKy SKy Sy E)
    (pk : PKx × PKy) (sp : Spend Ctx) (log : QueryLog (Mx →ₒ Sx))
    (hist : SyncSignatureAlg.History E My Sy) (vx : Bool) : Bool :=
  decide (climb sp.leaf sp.path = sp.tree.root) && r.other pk sp.ctx sp.leaf sp.stack &&
    (!r.needs pk sp.leaf || ((r.sig sp).isSome && r.verdict Y pk.2 sp vx)) &&
    (!decide (sp.leaf ∈ sp.tree.leaves) || r.needs pk sp.leaf) &&
    r.fresh sp log hist

end Rule

/-- An adversary in the two-path channel game. -/
structure Adversary (spec : OracleSpec ι) (PKx PKy Mx Sx E My Sy Ctx : Type) where
  /-- Given both public keys, with the ambient oracles and both signing
  oracles, output a spend. -/
  main : PKx × PKy → OracleComp (Both spec Mx Sx E My Sy) (Spend Ctx)

variable (X : SignatureAlg (OracleComp spec) Mx PKx SKx Sx)
  (Y : SyncSignatureAlg (OracleComp spec) My PKy SKy Sy E)
  (r : Rule Mx PKx Sx My PKy Sy E Ctx) (adv : Adversary spec PKx PKy Mx Sx E My Sy Ctx)
  (ky : PKx → OracleComp spec (PKy × SKy)) (kx : PKy → OracleComp spec (PKx × SKx))

/-- What one run of the game produces: the public keys, the spend, the
stateless log, the stateful history and the stateless verdict. -/
abbrev Run (PKx PKy Mx Sx E My Sy Ctx : Type) :=
  (PKx × PKy) × Spend Ctx × QueryLog (Mx →ₒ Sx) × SyncSignatureAlg.History E My Sy × Bool

/-- One run of the game: `X`'s key, then `Y`'s key from `ky` at `X`'s public
key, the adversary with both signing oracles, and the stateless verification
of the spend's stateless signature. -/
def joint : OracleComp spec (Run PKx PKy Mx Sx E My Sy Ctx) := do
  let (pkX, skX) ← X.keygen
  let (pkY, skY) ← ky pkX
  let ((sp, hist), log) ←
    runXY X pkX skX (Y.sign skY) (adv.main (pkX, pkY)) SyncSignatureAlg.emptyHistory
  let vx ← X.verify pkX (r.xMsg sp) (r.xSig sp)
  return ((pkX, pkY), sp, log, hist, vx)

/-- The two-path channel game. -/
noncomputable def channelExperiment : OracleComp spec Bool :=
  (fun t => r.wins Y t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) <$> joint X Y r adv ky

/-- The adversary's probability of winning the two-path game. -/
noncomputable def channelAdvantage (runtime : ProbCompRuntime (OracleComp spec)) : ℝ≥0∞ :=
  runtime.evalDist (channelExperiment X Y r adv ky) {true}

/-- **The stateless forger.** An EUF-CMA adversary against `X`: draw `Y`'s
key from `ky` at the given public key, run the channel adversary with
`X`'s signing oracle and `Y`'s signer under the epoch discipline, and output the spend's stateless message and
signature. -/
def reductionX : UnforgeableAdversary X where
  main pkX := do
    let (pkY, skY) ← (liftM (ky pkX) : OracleComp (spec + (Mx →ₒ Sx)) _)
    let (sp, _) ← SyncSignatureAlg.runWithSigningKernel
      (liftKernel (Mx := Mx) (Sx := Sx) (Y.sign skY)) (adv.main (pkX, pkY))
      SyncSignatureAlg.emptyHistory
    return (r.xMsg sp, r.xSig sp)

/-- **The stateful forger.** An adversary in `Y`'s synchronized game: draw
`X`'s key from `kx` at the given public key, run the channel adversary
with `Y`'s signing oracle and `X`'s signer, run the stateless verification as the game does, and output the
spend's stateful leaf, message and signature. -/
def reductionY : SyncSignatureAlg.UnforgeableAdversary spec PKy E My Sy where
  forge pkY := do
    let (pkX, skX) ← (liftM (kx pkY) :
      OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy) _)
    let (sp, _) ← (liftX (E := E) (My := My) (Sy := Sy) X).runWithSigningOracle pkX skX
      (swap (adv.main (pkX, pkY)))
    let _ ← (liftM (X.verify pkX (r.xMsg sp) (r.xSig sp)) :
      OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy) _)
    return r.yForgery sp

/-- **The collision finder.** Run the game and output what `extract` finds
on the spend. -/
def collisionFinder : OracleComp spec (Option (List UInt8 × List UInt8)) :=
  (fun t => extract t.2.1.tree t.2.1.leaf t.2.1.path) <$> joint X Y r adv ky

/-- The runtime does not distinguish drawing two keys in either order. -/
def KeygenSwap (runtime : ProbCompRuntime (OracleComp spec)) {A B : Type}
    (kx : OracleComp spec A) (ky : OracleComp spec B) : Prop :=
  ∀ f : A → B → OracleComp spec Bool,
    runtime.evalDist (kx >>= fun a => ky >>= fun b => f a b) {true} =
      runtime.evalDist (ky >>= fun b => kx >>= fun a => f a b) {true}

/-- The runtime does not distinguish two ways of drawing a pair of key pairs:
the first key pair from `gx` and then the second from `ky` at the first
public key, or the second from `gy` and then the first from `kx` at the
second public key. -/
def KeygenCouple (runtime : ProbCompRuntime (OracleComp spec)) {PA A PB B : Type}
    (gx : OracleComp spec (PA × A)) (ky : PA → OracleComp spec (PB × B))
    (gy : OracleComp spec (PB × B)) (kx : PB → OracleComp spec (PA × A)) : Prop :=
  ∀ f : PA × A → PB × B → OracleComp spec Bool,
    runtime.evalDist (gx >>= fun a => ky a.1 >>= fun b => f a b) {true} =
      runtime.evalDist (gy >>= fun b => kx b.1 >>= fun a => f a b) {true}

/-- Independent keys: if the runtime does not distinguish the order of two key
generations, it does not distinguish the two ways of drawing the pair when
each key ignores the other's public key. -/
theorem keygenCouple_of_swap (runtime : ProbCompRuntime (OracleComp spec)) {PA A PB B : Type}
    {gx : OracleComp spec (PA × A)} {gy : OracleComp spec (PB × B)}
    (h : KeygenSwap runtime gx gy) :
    KeygenCouple runtime gx (fun _ => gy) gy (fun _ => gx) :=
  fun f => h f


/-! ## Moving key generation out of a run -/

/-- A lifted prefix runs before the stateless signing oracle starts logging. -/
theorem runWithSigningOracle_liftM_bind {α β : Type} (pk : PKx) (sk : SKx)
    (c : OracleComp spec α) (f : α → OracleComp (spec + (Mx →ₒ Sx)) β) :
    X.runWithSigningOracle pk sk ((liftM c : OracleComp (spec + (Mx →ₒ Sx)) α) >>= f) =
      c >>= fun a => X.runWithSigningOracle pk sk (f a) := by
  simp [SignatureAlg.runWithSigningOracle, writerT_run_liftM]

/-- A lifted prefix runs before the synchronized signing oracle starts. -/
theorem runWithSigningKernel_liftM_bind {α β : Type}
    (kernel : E → My → OracleComp spec (Option Sy)) (c : OracleComp spec α)
    (f : α → OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy) β)
    (h : SyncSignatureAlg.History E My Sy) :
    SyncSignatureAlg.runWithSigningKernel kernel
        ((liftM c : OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy) α) >>= f) h =
      c >>= fun a => SyncSignatureAlg.runWithSigningKernel kernel (f a) h := by
  simp [SyncSignatureAlg.runWithSigningKernel, stateT_run_liftM]

/-- The synchronized run of a sequence is the run of its first part, then of
the rest from the history the first part leaves. -/
theorem runWithSigningKernel_bind {α β : Type}
    (kernel : E → My → OracleComp spec (Option Sy))
    (oa : OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy) α)
    (f : α → OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy) β)
    (h : SyncSignatureAlg.History E My Sy) :
    SyncSignatureAlg.runWithSigningKernel kernel (oa >>= f) h =
      SyncSignatureAlg.runWithSigningKernel kernel oa h >>= fun z =>
        SyncSignatureAlg.runWithSigningKernel kernel (f z.1) z.2 := by
  simp [SyncSignatureAlg.runWithSigningKernel]

/-- A lifted computation runs unchanged past the synchronized oracle. -/
theorem runWithSigningKernel_liftM {α : Type}
    (kernel : E → My → OracleComp spec (Option Sy)) (c : OracleComp spec α)
    (h : SyncSignatureAlg.History E My Sy) :
    SyncSignatureAlg.runWithSigningKernel kernel
      (liftM c : OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy) α) h =
        (fun a => (a, h)) <$> c := by
  simp [SyncSignatureAlg.runWithSigningKernel, stateT_run_liftM]

/-- The synchronized run of a value returns it with the history unchanged. -/
theorem runWithSigningKernel_pure {α : Type}
    (kernel : E → My → OracleComp spec (Option Sy)) (a : α)
    (h : SyncSignatureAlg.History E My Sy) :
    SyncSignatureAlg.runWithSigningKernel kernel
      (pure a : OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy) α) h = pure (a, h) := by
  simp [SyncSignatureAlg.runWithSigningKernel]

/-! ## The events -/

open scoped Classical in
/-- The stateless forger's winning event on a run. -/
noncomputable def eufX (t : Run PKx PKy Mx Sx E My Sy Ctx) : Bool :=
  !t.2.2.1.wasQueried (r.xMsg t.2.1) && t.2.2.2.2

/-- The stateful forger's winning event on a run. -/
noncomputable def eufY (t : Run PKx PKy Mx Sx E My Sy Ctx) : Bool :=
  Y.valid (t.1.2, r.yForgery t.2.1, t.2.2.2.1)

/-- The collision finder's winning event on a run. -/
def coll (t : Run PKx PKy Mx Sx E My Sy Ctx) : Bool :=
  isCollision (extract t.2.1.tree t.2.1.leaf t.2.1.path)

/-- Every win of the two-path game is a win of one of the two forgers or of
the collision finder on the same run. -/
theorem wins_imp (t : Run PKx PKy Mx Sx E My Sy Ctx)
    (h : r.wins Y t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) :
    eufX r t = true ∨ eufY Y r t = true ∨ coll t = true := by
  obtain ⟨pk, sp, log, hist, vx⟩ := t
  simp only [Rule.wins, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨hclimb, _⟩, hsig⟩, hmem⟩, hfresh⟩ := h
  cases he : extract sp.tree sp.leaf sp.path with
  | some p =>
    right; right
    simp [coll, isCollision, he, collision_of_extract_eq_some sp.tree sp.leaf sp.path hclimb he]
  | none =>
    have hl : sp.leaf ∈ sp.tree.leaves :=
      List.mem_map.mpr ⟨_, mem_paths_of_extract_eq_none sp.tree sp.leaf sp.path he, rfl⟩
    have hneeds : r.needs pk sp.leaf = true := by
      rcases hmem with h | h
      · exact absurd hl h
      · exact h
    rcases hsig with h | h
    · simp [hneeds] at h
    · obtain ⟨_, hv⟩ := h
      cases hs : r.sig sp with
      | none => simp [Rule.verdict, hs] at hv
      | some s =>
        rcases s with s | ⟨e, s⟩
        · left
          simp only [Rule.verdict, hs] at hv
          simp only [Rule.fresh, hs] at hfresh
          simp [eufX, hv, hfresh]
        · right; left
          simp only [Rule.verdict, hs] at hv
          simp only [Rule.fresh, hs] at hfresh
          simp [eufY, SyncSignatureAlg.valid, Rule.yForgery, Rule.ySig, hs, hv, hfresh]


/-! ## The experiments as runs of the game -/

/-- The stateless forger's experiment is the game's run, read through `eufX`. -/
theorem experimentX_eq :
    unforgeableExperiment (reductionX X Y r adv ky) = eufX r <$> joint X Y r adv ky := by
  simp only [unforgeableExperiment, reductionX, joint, runXY]
  simp only [runWithSigningOracle_liftM_bind, bind_assoc, map_bind]
  simp only [bind_pure_comp, Wire.runWithSigningOracle_map, bind_map_left, map_pure,
    Prod.map_fst, Prod.map_snd, id_eq]
  rfl


/-- The stateful-signer-outside run is the stateless-signer-outside run with
the log and history exchanged. -/
theorem runYX_eq {α : Type} (pk : PKx) (sk : SKx) (kernel : E → My → OracleComp spec (Option Sy))
    (oa : OracleComp (Both spec Mx Sx E My Sy) α) (h : SyncSignatureAlg.History E My Sy) :
    runYX X pk sk kernel oa h = (fun z => ((z.1.1, z.2), z.1.2)) <$> runXY X pk sk kernel oa h := by
  rw [run_comm, Functor.map_map]
  simp [reshape]

/-- The rest of a run after both keys, read through `eufY`. -/
noncomputable def restY (a : PKx × SKx) (b : PKy × SKy) : OracleComp spec Bool := do
  let ((sp, hist), _) ← runXY X a.1 a.2 (Y.sign b.2) (adv.main (a.1, b.1))
    SyncSignatureAlg.emptyHistory
  let _ ← X.verify a.1 (r.xMsg sp) (r.xSig sp)
  return Y.valid (b.1, r.yForgery sp, hist)

theorem jointY_eq :
    eufY Y r <$> joint X Y r adv ky =
      X.keygen >>= fun a => ky a.1 >>= fun b => restY X Y r adv a b := by
  simp [joint, restY, eufY, map_bind]

/-- The stateful forger's experiment draws the keys in the other order and
then runs the game. -/
theorem experimentY_eq :
    Y.unforgeableExperiment (reductionY X r adv kx) =
      Y.keygen >>= fun b => kx b.1 >>= fun a => restY X Y r adv a b := by
  simp only [SyncSignatureAlg.unforgeableExperiment, SyncSignatureAlg.interaction, reductionY,
    SyncSignatureAlg.runWithSigningOracle, runWithSigningKernel_liftM_bind, map_bind, bind_assoc]
  simp only [runWithSigningKernel_bind, runWithSigningKernel_liftM_bind, runWithSigningKernel_pure]
  refine bind_congr fun b => bind_congr fun a => ?_
  have hyx := runYX_eq X a.1 a.2 (Y.sign b.2) (adv.main (a.1, b.1)) SyncSignatureAlg.emptyHistory
  simp only [runYX] at hyx
  rw [hyx]
  simp [restY, runWithSigningKernel_liftM]


/-- **The two-path channel reduction.** If the runtime does not distinguish
the two ways of drawing the key pairs (`KeygenCouple`), the two-path channel
advantage is at most
the EUF-CMA advantage of the stateless forger `reductionX` against `X`, plus
the synchronized EUF-CMA advantage of the stateful forger `reductionY`
against `Y`, plus the probability that `collisionFinder` outputs a SHA-256
collision. -/
theorem channel_reduction_two (runtime : ProbCompRuntime (OracleComp spec))
    (hswap : KeygenCouple runtime X.keygen ky Y.keygen kx) :
    channelAdvantage X Y r adv ky runtime ≤
      unforgeableAdvantage runtime (reductionX X Y r adv ky) +
        Y.unforgeableAdvantage runtime (reductionY X r adv kx) +
          collisionAdvantage runtime (collisionFinder X Y r adv ky) := by
  let : MeasurableSpace (Run PKx PKy Mx Sx E My Sy Ctx) := ⊤
  let win : Run PKx PKy Mx Sx E My Sy Ctx → Bool := fun t =>
    r.wins Y t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  have hm : ∀ f : Run PKx PKy Mx Sx E My Sy Ctx → Bool, Measurable f :=
    fun _ => Measurable.of_discrete
  have hev : ∀ f : Run PKx PKy Mx Sx E My Sy Ctx → Bool,
      runtime.evalDist (f <$> joint X Y r adv ky) {true} =
        runtime.evalDist (joint X Y r adv ky) (f ⁻¹' {true}) := fun f => by
    rw [runtime.evalDist_map _ (hm f), Measure.map_apply (hm f) (measurableSet_singleton true)]
  have hX : unforgeableAdvantage runtime (reductionX X Y r adv ky) =
      runtime.evalDist (joint X Y r adv ky) (eufX r ⁻¹' {true}) := by
    rw [unforgeableAdvantage, experimentX_eq, hev]
  have hY : Y.unforgeableAdvantage runtime (reductionY X r adv kx) =
      runtime.evalDist (joint X Y r adv ky) (eufY Y r ⁻¹' {true}) := by
    rw [SyncSignatureAlg.unforgeableAdvantage, experimentY_eq, ← hswap, ← jointY_eq, hev]
  have hC : collisionAdvantage runtime (collisionFinder X Y r adv ky) =
      runtime.evalDist (joint X Y r adv ky) (coll ⁻¹' {true}) := by
    rw [collisionAdvantage, collisionFinder]
    simp only [bind_pure_comp, Functor.map_map]
    exact hev coll
  rw [channelAdvantage, channelExperiment, hev win, hX, hY, hC]
  calc _ ≤ runtime.evalDist (joint X Y r adv ky)
        ((eufX r ⁻¹' {true} ∪ eufY Y r ⁻¹' {true}) ∪ coll ⁻¹' {true}) := by
        apply measure_mono
        intro t ht
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union] at ht ⊢
        rcases wins_imp Y r t ht with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    _ ≤ _ := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)

end PqVcv.Channel.TwoPath
