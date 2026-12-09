import PqChannels.Ledger.Trans

/-!
# Invariants of every reachable ledger

`WF` is the invariant: what relates a node's two commitments, its in-flight
commitment and its turn's updates in each phase. `wf_reachable` proves it for
every state a node reaches from a new channel under any sequence of local
commands, peer messages and restarts. The peer is not assumed honest: its
messages are arbitrary values, and the ledger's own checks are what keep the
invariant.
-/

namespace PqChannels.Ledger

/-- The invariant of one node's ledger, phase by phase. -/
def WF (l : Ledger) : Prop :=
  l.loc.table.Clean ∧
  match l.turn with
  | .holdIdle => l.rem = l.loc
  | .waitIdle _ => l.rem = l.loc
  | .building us => l.rem = l.loc ∧ Valid .local l.loc.table us
  | .following us => l.rem = l.loc ∧ Valid .remote l.loc.table us
  | .signed us p =>
    l.rem = l.loc ∧ Valid .local l.loc.table us ∧
    p.commitment = ⟨l.rem.height + 1, l.rem.table.apply .local us⟩ ∧
    p.digest = p.commitment.digest .remote l.lesser
  | .revoked us =>
    Valid .local l.loc.table us ∧
    l.rem = ⟨l.loc.height + 1, l.loc.table.apply .local us⟩
  | .answered p =>
    l.loc.height = l.rem.height + 1 ∧ l.rem.table.Clean ∧
    (∀ k, Status.Le (l.rem.table.status k) (l.loc.table.status k)) ∧
    p.commitment = ⟨l.rem.height + 1, l.loc.table⟩ ∧
    p.digest = p.commitment.digest .remote l.lesser

theorem wf_new (lesser : Bool) : WF (Ledger.new lesser) := by
  refine ⟨Table.Clean.empty, ?_⟩
  cases lesser <;> rfl


theorem wf_trans {l l' : Ledger} {op : Op} {s : Step} (hw : WF l)
    (ht : Trans l op l' s) : WF l' := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  cases ht with
  | propose _ us u hop htn hu =>
    dsimp only at htn hu
    rcases htn with ⟨rfl, rfl⟩ | rfl
    · exact And.intro hw.1 (And.intro hw.2 (Valid.snoc .nil hu))
    · exact And.intro hw.1 (And.intro hw.2.1 (hw.2.2.snoc hu))
  | sign us htn =>
    dsimp only at htn
    subst htn
    exact And.intro hw.1 (And.intro hw.2.1 (And.intro hw.2.2 ⟨rfl, rfl⟩))
  | request htn => dsimp only at htn; subst htn; exact hw
  | yieldTurn htn => dsimp only at htn; subst htn; exact hw
  | ignore => exact hw
  | takeTurn htn => dsimp only at htn; subst htn; exact hw
  | follow us u htn hu =>
    dsimp only at htn hu
    rcases htn with ⟨⟨b, rfl⟩, rfl⟩ | rfl
    · exact And.intro hw.1 (And.intro hw.2 (Valid.snoc .nil hu))
    · exact And.intro hw.1 (And.intro hw.2.1 (hw.2.2.snoc hu))
  | answer us m htn hm =>
    dsimp only at htn
    subst htn
    obtain ⟨hc, hrl, hv⟩ := hw
    dsimp only at hrl hv hc
    subst hrl
    have sh := shape_of_valid hc hv
    exact And.intro (sh.clean hc) ⟨rfl, hc, sh.le, rfl, rfl⟩
  | finish us m htn hm =>
    dsimp only at htn
    subst htn
    obtain ⟨hc, hv, hrl⟩ := hw
    dsimp only at hrl hv hc
    exact And.intro ((shape_of_valid hc hv).clean hc) hrl
  | revokedBy us p htn =>
    dsimp only at htn
    subst htn
    obtain ⟨hc, hrl, hv, hpc, _⟩ := hw
    dsimp only at hrl hv hc hpc
    subst hrl
    exact And.intro hc ⟨hv, hpc⟩
  | handed p htn =>
    dsimp only at htn
    subst htn
    obtain ⟨hc, hh, _, _, hpc, _⟩ := hw
    dsimp only at hh hc hpc
    refine And.intro hc ?_
    show p.commitment = loc
    rw [hpc, ← hh]
  | restart peer t msgs htn =>
    cases turn <;> dsimp only at htn
    case signed => rw [htn.1]; exact hw
    case revoked => rw [htn.1]; exact hw
    case answered => rw [htn.1]; exact hw
    all_goals
      rcases htn.1 with rfl | rfl
      · first | exact And.intro hw.1 hw.2 | exact And.intro hw.1 hw.2.1
      · first | exact And.intro hw.1 hw.2 | exact And.intro hw.1 hw.2.1

/-- **The invariant holds in every reachable state.** -/
theorem wf_reachable {l : Ledger} (h : Reachable l) : WF l := by
  induction h with
  | new lesser => exact wf_new lesser
  | step op _ he ih => exact wf_trans ih (exec_trans he)

/-- **One commitment in flight (P1, for one node).** The node's in-flight
commitment, if it has one, is the peer's next commitment, and the two current
heights differ by at most one in the way the phase says. -/
theorem heights {l : Ledger} (h : Reachable l) :
    match l.turn with
    | .signed _ p =>
      l.rem.height = l.loc.height ∧ p.commitment.height = l.rem.height + 1
    | .revoked _ => l.rem.height = l.loc.height + 1
    | .answered p =>
      l.loc.height = l.rem.height + 1 ∧
        p.commitment.height = l.rem.height + 1
    | _ => l.rem.height = l.loc.height := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  have hw := wf_reachable h
  cases turn <;> dsimp only
  case holdIdle => exact congrArg Commitment.height hw.2
  case waitIdle => exact congrArg Commitment.height hw.2
  case building => exact congrArg Commitment.height hw.2.1
  case following => exact congrArg Commitment.height hw.2.1
  case signed =>
    exact ⟨congrArg Commitment.height hw.2.1,
      congrArg Commitment.height hw.2.2.2.1⟩
  case revoked => exact congrArg Commitment.height hw.2.2
  case answered =>
    exact ⟨hw.2.1, congrArg Commitment.height hw.2.2.2.2.1⟩

/-- **Agreement of a node's two views (the one-node part of P2).** Outside the
three phases between a signature and the end of the turn, the node's own
commitment and its record of the peer's are the same commitment. -/
theorem views_agree {l : Ledger} (h : Reachable l) :
    match l.turn with
    | .signed _ _ => l.rem = l.loc
    | .revoked _ => True
    | .answered _ => True
    | _ => l.rem = l.loc := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  have hw := wf_reachable h
  cases turn <;> dsimp only
  case holdIdle => exact hw.2
  case waitIdle => exact hw.2
  case building => exact hw.2.1
  case following => exact hw.2.1
  case signed => exact hw.2.1

/-- In every reachable state the peer's commitment is at or ahead of the
node's own in every HTLC, or the other way round. -/
theorem views_ordered {l : Ledger} (h : Reachable l) :
    (∀ k, Status.Le (l.loc.table.status k) (l.rem.table.status k)) ∨
    (∀ k, Status.Le (l.rem.table.status k) (l.loc.table.status k)) := by
  obtain ⟨lesser, loc, rem, turn⟩ := l
  have hw := wf_reachable h
  have eq : rem = loc →
      ∀ k, Status.Le (loc.table.status k) (rem.table.status k) := by
    intro e k; rw [e]; exact .refl _
  cases turn
  case holdIdle => exact Or.inl (eq hw.2)
  case waitIdle => exact Or.inl (eq hw.2)
  case building => exact Or.inl (eq hw.2.1)
  case following => exact Or.inl (eq hw.2.1)
  case signed => exact Or.inl (eq hw.2.1)
  case revoked =>
    left
    intro k
    have hrl : rem = _ := hw.2.2
    rw [hrl]
    exact (shape_of_valid hw.1 hw.2.1).le k
  case answered => exact Or.inr hw.2.2.2.1

/-- **No HTLC is both settled and failed.** In no reachable state is an HTLC
fulfilled in one of the node's two commitments and failed in the other. -/
theorem no_settle_and_fail {l : Ledger} (h : Reachable l) (k : HtlcKey) :
    ¬ (l.loc.table.status k = .fulfilled ∧ l.rem.table.status k = .failed) ∧
    ¬ (l.loc.table.status k = .failed ∧ l.rem.table.status k = .fulfilled) := by
  rcases views_ordered h with ho | ho
  · have := ho k
    constructor <;> rintro ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at this
    · exact Status.not_le_fulfilled_failed this
    · exact Status.not_le_failed_fulfilled this
  · have := ho k
    constructor <;> rintro ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at this
    · exact Status.not_le_failed_fulfilled this
    · exact Status.not_le_fulfilled_failed this

end PqChannels.Ledger
