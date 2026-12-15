import PqGoose.Ledger.Offer

/-!
  # How a whole Go `Ledger` stands for a Lean `Ledger`

  `Abs.lean` relates one Go table to one Lean table. This file lifts that
  to the whole value: the two commitments, the turn with its updates, the
  limits and the opening balances. `LedgerRel enc lim f gl l` says the Go
  ledger `gl` is the Lean ledger `l` under the limits `lim` and the amounts
  `f`, with `enc` the encoding of a Lean digest as the Go digest string. It
  is persistent: every slice and map it names is read and never written
  again, since each step of the Go ledger builds new slices and clones maps
  before it writes them.

  The digest is a parameter because no step proved here computes one. Go's
  `Commitment.digest` formats a string with `fmt.Sprintf`, which is not
  proved; `enc` is the function that would say what that string is. Go's
  string also holds each entry's amount and the owner's name, which the
  Lean `Digest` does not, so such an `enc` would depend on `f` and the
  ledger's `lesser` too. Every theorem holds for any `enc`.
-/

namespace Perennial
namespace PqGoose

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels
open _root_.PqChannels.Ledger

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [ledger.Assumptions] [maps.Assumptions]

variable (GF) in
/-- The Go commitment `gc` is the Lean commitment `c`: the same height,
which fits in a uint64, and a table related by `TableRel`. -/
noncomputable def CommitRel (f : Funding) (gc : ledger.Commitment) (c : Commitment) : IProp GF :=
  iprop(⌜gc.Height' = BitVec.ofNat 64 c.height ∧ c.height < 2 ^ 64⌝ ∗
    ∃ gm, ownTable GF gc.Table' gm ∗ ⌜TableRel f gm c.table⌝)

instance CommitRel_persistent (f : Funding) (gc : ledger.Commitment) (c : Commitment) :
    Persistent (CommitRel GF f gc c) := by
  unfold CommitRel; infer_instance

variable (GF) in
/-- The Go slice `sl` holds the updates `us`, each sent by party `p`, with
read access. -/
noncomputable def UpdsRel (f : Funding) (p : Party) (sl : GoSlice) (us : List Update) : IProp GF :=
  iprop(∃ gus : List ledger.Update, sl ↦*□ gus ∗ ⌜List.Forall₂ (UpdRel f p) gus us⌝)

instance UpdsRel_persistent (f : Funding) (p : Party) (sl : GoSlice) (us : List Update) :
    Persistent (UpdsRel GF f p sl us) := by
  unfold UpdsRel; infer_instance

variable (GF) in
/-- The Go in-flight record `gp` is the Lean one `p`: its commitment is
related and its digest is `enc` of the Lean digest. -/
noncomputable def InFlightRel (enc : Digest → ledger.Digest) (f : Funding) (gp : ledger.InFlight)
    (p : InFlight) : IProp GF :=
  iprop(CommitRel GF f gp.Commitment' p.commitment ∗ ⌜gp.Digest' = enc p.digest⌝)

instance InFlightRel_persistent (enc : Digest → ledger.Digest) (f : Funding) (gp : ledger.InFlight)
    (p : InFlight) : Persistent (InFlightRel GF enc f gp p) := by
  unfold InFlightRel; infer_instance

variable (GF) in
/-- The Go turn `gt`, a value of the interface `Turn`, is the Lean turn:
its dynamic type is the Go type of the Lean phase, and its fields are the
phase's data. A holder's updates are sent by `Local`, a follower's by
`Remote`. -/
noncomputable def TurnRel (enc : Digest → ledger.Digest) (f : Funding) (gt : ledger.Turn) :
    Turn → IProp GF
  | .holdIdle => iprop(⌜gt = interface.mkOk ledger.HoldIdle.ty #(ledger.HoldIdle.mk)⌝)
  | .building us => iprop(∃ sl, ⌜gt = interface.mkOk ledger.Building.ty #(ledger.Building.mk sl)⌝ ∗
      UpdsRel GF f .local sl us)
  | .signed us p => iprop(∃ sl gp,
      ⌜gt = interface.mkOk ledger.Signed.ty #(ledger.Signed.mk sl gp)⌝ ∗
      UpdsRel GF f .local sl us ∗ InFlightRel GF enc f gp p)
  | .revoked us => iprop(∃ sl, ⌜gt = interface.mkOk ledger.Revoked.ty #(ledger.Revoked.mk sl)⌝ ∗
      UpdsRel GF f .local sl us)
  | .waitIdle b => iprop(⌜gt = interface.mkOk ledger.WaitIdle.ty #(ledger.WaitIdle.mk b)⌝)
  | .following us => iprop(∃ sl,
      ⌜gt = interface.mkOk ledger.Following.ty #(ledger.Following.mk sl)⌝ ∗
      UpdsRel GF f .remote sl us)
  | .answered p => iprop(∃ gp, ⌜gt = interface.mkOk ledger.Answered.ty #(ledger.Answered.mk gp)⌝ ∗
      InFlightRel GF enc f gp p)

instance TurnRel_persistent (enc : Digest → ledger.Digest) (f : Funding) (gt : ledger.Turn)
    (t : Turn) : Persistent (TurnRel GF enc f gt t) := by
  cases t <;> unfold TurnRel <;> infer_instance

variable (GF) in
/-- **The ledger abstraction.** The Go ledger `gl` is the Lean ledger `l`,
with the limits `lim`, the amounts and opening balances `f`, and the
digest encoding `enc`. -/
noncomputable def LedgerRel (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (gl : ledger.Ledger) (l : Ledger) : IProp GF :=
  iprop(⌜gl.lesser' = l.lesser ∧ LimRel lim gl.limits' ∧ FundRel f gl.funding'⌝ ∗
    CommitRel GF f gl.local' l.loc ∗ CommitRel GF f gl.remote' l.rem ∗
    TurnRel GF enc f gl.turn' l.turn)

instance LedgerRel_persistent (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (gl : ledger.Ledger) (l : Ledger) : Persistent (LedgerRel GF enc lim f gl l) := by
  unfold LedgerRel; infer_instance

/-! ## Steps -/

variable (GF) in
/-- The Go persisted phase `gt`, a value of the interface `Persisted`, is
the Lean one. -/
noncomputable def PersistedRel (enc : Digest → ledger.Digest) (f : Funding) (gt : ledger.Persisted) :
    Persisted → IProp GF
  | .atRest => iprop(⌜gt = interface.mkOk ledger.AtRest.ty #(ledger.AtRest.mk)⌝)
  | .holderSigned us p => iprop(∃ sl gp,
      ⌜gt = interface.mkOk ledger.HolderSigned.ty #(ledger.HolderSigned.mk sl gp)⌝ ∗
      UpdsRel GF f .local sl us ∗ InFlightRel GF enc f gp p)
  | .holderRevoked us => iprop(∃ sl,
      ⌜gt = interface.mkOk ledger.HolderRevoked.ty #(ledger.HolderRevoked.mk sl)⌝ ∗
      UpdsRel GF f .local sl us)
  | .responderAnswered p => iprop(∃ gp,
      ⌜gt = interface.mkOk ledger.ResponderAnswered.ty #(ledger.ResponderAnswered.mk gp)⌝ ∗
      InFlightRel GF enc f gp p)

instance PersistedRel_persistent (enc : Digest → ledger.Digest) (f : Funding)
    (gt : ledger.Persisted) (t : Persisted) : Persistent (PersistedRel GF enc f gt t) := by
  cases t <;> unfold PersistedRel <;> infer_instance

variable (GF) in
/-- The Go persisted state `gr` is the Lean one `r`, with the channel's
limits and opening balances, which the Go value also holds. -/
noncomputable def RestoredRel (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (gr : ledger.Restored) (r : Restored) : IProp GF :=
  iprop(⌜gr.lesser' = r.lesser ∧ LimRel lim gr.limits' ∧ FundRel f gr.funding'⌝ ∗
    CommitRel GF f gr.local' r.loc ∗ CommitRel GF f gr.remote' r.rem ∗
    PersistedRel GF enc f gr.turn' r.turn)

instance RestoredRel_persistent (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (gr : ledger.Restored) (r : Restored) : Persistent (RestoredRel GF enc lim f gr r) := by
  unfold RestoredRel; infer_instance

/-- The Go message `gm`, a value of the interface `Message` that the node
sends, is the Lean message. An update is sent by `Local`. -/
def MsgRel (enc : Digest → ledger.Digest) (f : Funding) (gm : ledger.Message) : Msg → Prop
  | .update u => ∃ gu, gm = interface.mkOk ledger.UpdateMsg.ty #(ledger.UpdateMsg.mk gu) ∧
      UpdRel f .local gu u
  | .commitSig m => m.height < 2 ^ 64 ∧
      gm = interface.mkOk ledger.CommitmentSigned.ty
        #(ledger.CommitmentSigned.mk (BitVec.ofNat 64 m.height) (enc m.digest) m.verified)
  | .revokeAndAck h => h < 2 ^ 64 ∧
      gm = interface.mkOk ledger.RevokeAndAck.ty #(ledger.RevokeAndAck.mk (BitVec.ofNat 64 h))
  | .noop => gm = interface.mkOk ledger.UpdateNoop.ty #(ledger.UpdateNoop.mk)
  | .yield => gm = interface.mkOk ledger.Yield.ty #(ledger.Yield.mk)
  | .reestablish r => r.nextCommitmentNumber < 2 ^ 64 ∧ r.nextRevocationNumber < 2 ^ 64 ∧
      gm = interface.mkOk ledger.ChannelReestablish.ty
        #(ledger.ChannelReestablish.mk (BitVec.ofNat 64 r.nextCommitmentNumber)
          (BitVec.ofNat 64 r.nextRevocationNumber) r.turnUnfinished)

variable (GF) in
/-- The Go step `gs` is the Lean step `s`: nothing to persist is a nil
pointer, a state to persist is a pointer to a related `Restored`, and the
messages to send are related one for one, in order. -/
noncomputable def StepRel (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (gs : ledger.Step) (s : Step) : IProp GF :=
  iprop((match s.persist with
      | none => ⌜gs.Persist' = Loc.null⌝
      | some r => ∃ gr, gs.Persist' ↦□ gr ∗ RestoredRel GF enc lim f gr r) ∗
    ∃ gms : List ledger.Message, gs.Send' ↦*□ gms ∗ ⌜List.Forall₂ (MsgRel enc f) gms s.send⌝)

instance StepRel_persistent (enc : Digest → ledger.Digest) (lim : Limits) (f : Funding)
    (gs : ledger.Step) (s : Step) : Persistent (StepRel GF enc lim f gs s) := by
  unfold StepRel; cases s.persist <;> infer_instance

/-! ## Errors -/

/-- The name of the Go package variable that holds each reason. -/
noncomputable def reasonVar : Reason → GoString
  | .notHolder => ledger.ErrNotHolder
  | .alreadySigned => ledger.ErrAlreadySigned
  | .nothingToSign => ledger.ErrNothingToSign
  | .holder => ledger.ErrHolder
  | .turnInProgress => ledger.ErrTurnInProgress
  | .requestOutstanding => ledger.ErrRequestOutstanding
  | .outOfTurn => ledger.ErrOutOfTurn
  | .emptyTurn => ledger.ErrEmptyTurn
  | .badHtlcId => ledger.ErrBadHtlcID
  | .notRemovable => ledger.ErrNotRemovable
  | .alreadyRemoved => ledger.ErrAlreadyRemoved
  | .wrongHeight => ledger.ErrWrongHeight
  | .wrongDigest => ledger.ErrWrongDigest
  | .badSignature => ledger.ErrBadSignature
  | .unexpectedRevocation => ledger.ErrUnexpectedRevocation
  | .wrongRevocation => ledger.ErrWrongRevocation
  | .unexpectedYield => ledger.ErrUnexpectedYield
  | .unexpectedReestablish => ledger.ErrUnexpectedReestablish
  | .cannotSync => ledger.ErrCannotSync

variable (GF) in
/-- The package's error variables hold the values `ev r`, one per reason,
and `ea` for `ErrCannotAfford`, none of them nil. Which values they hold is
not stated: the package's initialisation, where each is set by
`errors.New`, is not proved, so these facts stand for it, as the error
variables of `pqwire` do for that package. -/
noncomputable def ErrVars (ev : Reason → GoInterface) (ea : GoInterface) : IProp GF :=
  iprop(⌜(∀ r, ev r ≠ interface.nil) ∧ ea ≠ interface.nil⌝ ∗
    (∀ r, globalAddr (reasonVar r) ↦□ ev r) ∗ globalAddr ledger.ErrCannotAfford ↦□ ea)

instance ErrVars_persistent (ev : Reason → GoInterface) (ea : GoInterface) :
    Persistent (ErrVars GF ev ea) := by
  unfold ErrVars; infer_instance

/-- The value of the Go reason of a Lean error of the ledger with the bound. -/
def errOf (ev : Reason → GoInterface) (ea : GoInterface) : AmtErr → GoInterface
  | .ledger (.refuse r) => ev r
  | .ledger (.violate r) => ev r
  | .cannotAfford => ea

variable (GF) in
/-- The Go error `ge` is a fresh `*Refusal` of the command `cmd` with the
reason `e`, as Go's `refuse` returns. -/
noncomputable def Refused (ge : GoInterface) (cmd : GoString) (e : GoInterface) : IProp GF :=
  iprop(∃ loc : Loc, ⌜ge = interface.mkOk (go.PointerType ledger.Refusal.ty) #loc⌝ ∗
    loc ↦ (ledger.Refusal.mk cmd e))

variable (GF) in
/-- The Go error `ge` is a fresh `*Violation` of the message `msg` with the
reason `e`, as Go's `violate` returns. -/
noncomputable def Violated (ge : GoInterface) (msg : GoInterface) (e : GoInterface) : IProp GF :=
  iprop(∃ loc : Loc, ⌜ge = interface.mkOk (go.PointerType ledger.Violation.ty) #loc⌝ ∗
    loc ↦ (ledger.Violation.mk msg e))

end

end PqGoose
end Perennial
