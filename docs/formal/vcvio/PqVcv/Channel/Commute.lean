import VCVio.CryptoFoundations.SignatureAlg
import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability

/-!
# Two signing oracles commute

A holder with two signing oracles, an ordinary one that logs every answer
(`SignatureAlg.runWithSigningOracle`) and a synchronized one that answers
only the first request at each epoch (`SyncSignatureAlg.runWithSigningKernel`),
can be run in either order: the ordinary oracle outside and the synchronized
one inside, or the other way round. Both runs make the same ambient queries
in the same order and return the same output, log and history
(`run_comm`).

This is the step that lets one channel game be read as the game of either
scheme: a reduction against one scheme answers the other scheme's queries
itself, and `run_comm` says that doing so changes nothing.
-/

namespace PqVcv.Channel.Commute

open OracleSpec OracleComp SignatureAlg

variable {ι κ : Type} {spec : OracleSpec ι} {Mx PKx SKx Sx E My Sy : Type} [DecidableEq E]

/-- The client's interface: the ambient oracles, the ordinary signing oracle
and the synchronized signing oracle. -/
abbrev Both (spec : OracleSpec ι) (Mx Sx E My Sy : Type) :=
  (spec + (Mx →ₒ Sx)) + SyncSignatureAlg.signingSpec E My Sy

/-- The same interface with the two signing oracles in the other order. -/
abbrev Swapped (spec : OracleSpec ι) (Mx Sx E My Sy : Type) :=
  (spec + SyncSignatureAlg.signingSpec E My Sy) + (Mx →ₒ Sx)

/-- Send each query of `Both` to the same query of `Swapped`. -/
def swapImpl : QueryImpl (Both spec Mx Sx E My Sy) (OracleComp (Swapped spec Mx Sx E My Sy)) where
  toFun
  | .inl (.inl t) => query (spec := Swapped spec Mx Sx E My Sy) (.inl (.inl t))
  | .inl (.inr m) => query (spec := Swapped spec Mx Sx E My Sy) (.inr m)
  | .inr q => query (spec := Swapped spec Mx Sx E My Sy) (.inl (.inr q))

/-- A client of `Both` as a client of `Swapped`. -/
def swap {α : Type} (oa : OracleComp (Both spec Mx Sx E My Sy) α) :
    OracleComp (Swapped spec Mx Sx E My Sy) α :=
  simulateQ swapImpl oa

/-- The ordinary scheme with its algorithms lifted to an interface that adds
the synchronized signing oracle, which they do not query. -/
def liftX (X : SignatureAlg (OracleComp spec) Mx PKx SKx Sx) :
    SignatureAlg (OracleComp (spec + SyncSignatureAlg.signingSpec E My Sy)) Mx PKx SKx Sx where
  keygen := liftM X.keygen
  sign pk sk m := liftM (X.sign pk sk m)
  verify pk m s := liftM (X.verify pk m s)

/-- The synchronized signer lifted to an interface that adds the ordinary
signing oracle, which it does not query. -/
def liftKernel (kernel : E → My → OracleComp spec (Option Sy)) :
    E → My → OracleComp (spec + (Mx →ₒ Sx)) (Option Sy) :=
  fun e m => liftM (kernel e m)

/-- The ordinary oracle outside, the synchronized oracle inside. -/
def runXY (X : SignatureAlg (OracleComp spec) Mx PKx SKx Sx) (pk : PKx) (sk : SKx)
    (kernel : E → My → OracleComp spec (Option Sy)) {α : Type}
    (oa : OracleComp (Both spec Mx Sx E My Sy) α) (h : SyncSignatureAlg.History E My Sy) :
    OracleComp spec ((α × SyncSignatureAlg.History E My Sy) × QueryLog (Mx →ₒ Sx)) :=
  X.runWithSigningOracle pk sk
    (SyncSignatureAlg.runWithSigningKernel (liftKernel (Mx := Mx) (Sx := Sx) kernel) oa h)

/-- The synchronized oracle outside, the ordinary oracle inside. -/
def runYX (X : SignatureAlg (OracleComp spec) Mx PKx SKx Sx) (pk : PKx) (sk : SKx)
    (kernel : E → My → OracleComp spec (Option Sy)) {α : Type}
    (oa : OracleComp (Both spec Mx Sx E My Sy) α) (h : SyncSignatureAlg.History E My Sy) :
    OracleComp spec ((α × QueryLog (Mx →ₒ Sx)) × SyncSignatureAlg.History E My Sy) :=
  SyncSignatureAlg.runWithSigningKernel kernel
    ((liftX (E := E) (My := My) (Sy := Sy) X).runWithSigningOracle pk sk (swap oa)) h

/-- Exchange the log and the history. -/
def reshape {α L H : Type} : (α × L) × H → (α × H) × L := fun z => ((z.1.1, z.2), z.1.2)

/-- A computation of the ambient oracles, lifted past the synchronized
oracle, runs unchanged and leaves the history as it was. -/
theorem stateT_run_liftM {H : Type} {C : OracleSpec κ} (hC : QueryImpl C (StateT H (OracleComp spec)))
    {β : Type} (c : OracleComp spec β) (h : H) :
    (simulateQ (QueryImpl.liftTarget (StateT H (OracleComp spec)) (QueryImpl.id' spec) + hC)
      (liftM c : OracleComp (spec + C) β)).run h = (fun b => (b, h)) <$> c := by
  rw [QueryImpl.simulateQ_add_liftM_left]
  induction c using OracleComp.inductionOn generalizing h with
  | pure a => simp
  | query_bind t k ih => simp

/-- A computation of the ambient oracles, lifted past the ordinary signing
oracle, runs unchanged and logs nothing. -/
theorem writerT_run_liftM {C : OracleSpec κ}
    (hC : QueryImpl C (WriterT (QueryLog C) (OracleComp spec)))
    {β : Type} (c : OracleComp spec β) :
    (simulateQ (QueryImpl.liftTarget (WriterT (QueryLog C) (OracleComp spec)) (QueryImpl.id' spec) + hC)
      (liftM c : OracleComp (spec + C) β)).run = (fun b => (b, (∅ : QueryLog C))) <$> c := by
  rw [QueryImpl.simulateQ_add_liftM_left]
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih => simp [ih]

theorem run_comm (X : SignatureAlg (OracleComp spec) Mx PKx SKx Sx) (pk : PKx) (sk : SKx)
    (kernel : E → My → OracleComp spec (Option Sy)) {α : Type}
    (oa : OracleComp (Both spec Mx Sx E My Sy) α) (h : SyncSignatureAlg.History E My Sy) :
    runXY X pk sk kernel oa h = reshape <$> runYX X pk sk kernel oa h := by
  induction oa using OracleComp.inductionOn generalizing h with
  | pure a =>
    simp [runXY, runYX, reshape, swap, SyncSignatureAlg.runWithSigningKernel,
      SignatureAlg.runWithSigningOracle]
  | query_bind t k ih =>
    rcases t with (t | m) | q
    · simp [runXY, runYX, swap, swapImpl, SyncSignatureAlg.runWithSigningKernel,
        SignatureAlg.runWithSigningOracle] at ih ⊢
      simp [ih]
    · simp [runXY, runYX, swap, swapImpl, SyncSignatureAlg.runWithSigningKernel,
        SignatureAlg.runWithSigningOracle, liftX, SignatureAlg.signingOracle] at ih ⊢
      simp [stateT_run_liftM, ih, reshape]
    · rcases q with ⟨e, m⟩
      simp [runXY, runYX, swap, swapImpl, SyncSignatureAlg.runWithSigningKernel,
        SignatureAlg.runWithSigningOracle] at ih ⊢
      cases he : h e with
      | some entry =>
        simp only [StateT.run, SyncSignatureAlg.signingKernelOracle_used _ h e m entry.1 entry.2
          (by rw [he])] at ih ⊢
        simp [ih]
      | none =>
        simp only [StateT.run, SyncSignatureAlg.signingKernelOracle_unused _ h e m he] at ih ⊢
        simp [liftKernel, writerT_run_liftM, ih, reshape]
        rfl

end PqVcv.Channel.Commute
