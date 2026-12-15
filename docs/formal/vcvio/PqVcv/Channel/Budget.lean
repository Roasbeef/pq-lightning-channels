import PqVcv.Channel.Commute

/-!
# Query budgets through the two-path reductions

The reductions of `PqVcv.Channel.TwoPath` answer one of the channel
adversary's two signing oracles themselves and pass every other query
through. These lemmas carry a query budget of the adversary to the reduction:
a query the reduction passes through is counted as the adversary's, and the
signer the reduction runs in place of an oracle makes no counted query.
-/

namespace PqVcv.Channel.Budget

open OracleSpec OracleComp PqVcv.Channel.Commute

variable {ι κ : Type} {spec : OracleSpec ι} {Mx PKx SKx Sx E My Sy : Type}

/-- A computation lifted into an interface with an added summand makes no
query to that summand. -/
theorem isQueryBoundP_liftM_add {C : OracleSpec κ} {α : Type} (oa : OracleComp spec α) :
    IsQueryBoundP (liftM oa : OracleComp (spec + C) α) (fun t => t.isRight) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := spec + C) _ (.inl n) 0).2 fun h => by simp at h) ih

/-- A uniform sampler lifted twice, into `unifSpec + H` and then into an
interface that adds `C`, makes no query that `p` counts, when `p` counts no
uniform query. -/
theorem isQueryBoundP_liftM_liftM {H : OracleSpec ι} {C : OracleSpec κ} {α : Type}
    {p : ((unifSpec + H) + C).Domain → Prop} [DecidablePred p]
    (hp : ∀ n, ¬ p (.inl (.inl n))) (oa : ProbComp α) :
    IsQueryBoundP (liftM (liftM oa : OracleComp (unifSpec + H) α) :
      OracleComp ((unifSpec + H) + C) α) p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := (unifSpec + H) + C) _ (.inl (.inl n)) 0).2
        fun h => (hp n h).elim) ih

/-- A predicate on the left summand of an interface, false on the right. -/
def onLeft {ι₁ ι₂ : Type} (p : ι₁ → Prop) : ι₁ ⊕ ι₂ → Prop
  | .inl t => p t
  | .inr _ => False

instance {ι₁ ι₂ : Type} (p : ι₁ → Prop) [DecidablePred p] : DecidablePred (onLeft (ι₂ := ι₂) p)
  | .inl t => inferInstanceAs (Decidable (p t))
  | .inr _ => inferInstanceAs (Decidable False)

variable [DecidableEq E]

/-- **The stateless forger's budget.** Running the channel adversary with its
stateful signing queries answered by a lifted signer that makes no counted
query makes, of the queries `p` counts, at most as many as the adversary makes
on the stateless side. -/
theorem isQueryBoundP_runWithSigningKernel {α : Type} {p : (spec + (Mx →ₒ Sx)).Domain → Prop}
    [DecidablePred p] (kernel : E → My → OracleComp spec (Option Sy))
    (hk : ∀ e m, IsQueryBoundP (liftKernel (Mx := Mx) (Sx := Sx) kernel e m) p 0)
    {oa : OracleComp (Both spec Mx Sx E My Sy) α} {n : ℕ}
    (h : IsQueryBoundP oa (onLeft p) n)
    (hist : SyncSignatureAlg.History E My Sy) :
    IsQueryBoundP (SyncSignatureAlg.runWithSigningKernel (liftKernel kernel) oa hist) p n := by
  unfold SyncSignatureAlg.runWithSigningKernel
  refine h.simulateQ_run_of_step ?_ ?_ hist
  · rintro (t | q) hp s
    · simp only [onLeft] at hp
      simp [hp]
    · simp [onLeft] at hp
  · rintro (t | q) hp s
    · simp only [onLeft] at hp
      simp [hp]
    · rcases q with ⟨e, m⟩
      cases he : s e with
      | some entry =>
        show IsQueryBoundP (SyncSignatureAlg.signingKernelOracle (liftKernel kernel) (e, m) s) p 0
        rw [SyncSignatureAlg.signingKernelOracle_used _ s e m entry.1 entry.2 (by rw [he])]
        trivial
      | none =>
        show IsQueryBoundP (SyncSignatureAlg.signingKernelOracle (liftKernel kernel) (e, m) s) p 0
        rw [SyncSignatureAlg.signingKernelOracle_unused _ s e m he]
        exact isQueryBoundP_bind_zero _ _ (hk e m) fun _ => trivial

omit [DecidableEq E] in
/-- The swap moves the stateful signing queries from the right summand to the
right of the left summand, one for one. -/
theorem isQueryBoundP_swap {α : Type} {oa : OracleComp (Both spec Mx Sx E My Sy) α} {n : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight) n) :
    IsQueryBoundP (swap oa) (onLeft fun t => t.isRight) n := by
  refine h.simulateQ_of_step ?_ ?_
  · rintro ((t | m) | q) hp
    · simp at hp
    · simp at hp
    · simp [swapImpl, onLeft]
  · rintro ((t | m) | q) hp
    · simp [swapImpl, onLeft]
    · simp [swapImpl, onLeft]
    · simp at hp

omit [DecidableEq E] in
/-- **The stateful forger's budget.** Running the swapped channel adversary
with its stateless signing queries answered by the lifted stateless signer
makes as many stateful signing queries as the adversary. -/
theorem isQueryBoundP_runWithSigningOracle_swap (X : SignatureAlg (OracleComp spec) Mx PKx SKx Sx)
    (pk : PKx) (sk : SKx) {α : Type} {oa : OracleComp (Both spec Mx Sx E My Sy) α} {n : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight) n) :
    IsQueryBoundP ((liftX (E := E) (My := My) (Sy := Sy) X).runWithSigningOracle pk sk (swap oa))
      (fun t => t.isRight) n := by
  rw [SignatureAlg.runWithSigningOracle_def]
  refine (isQueryBoundP_swap h).simulateQ_run_writerT_of_step ?_ ?_
  · rintro (t | m) hp
    · simp only [onLeft] at hp
      simp [hp]
    · simp [onLeft] at hp
  · rintro (t | m) hp
    · simp only [onLeft] at hp
      simp [hp]
    · simp [SignatureAlg.signingOracle, liftX]
      exact isQueryBoundP_liftM_add _

end PqVcv.Channel.Budget
