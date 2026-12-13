import PqChain.Flow.Sound

/-!
  # A run of the channel: acceptance, value and lineage

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain/Flow/Sound.lean` proves what one step satisfies. This module
  carries it along a run, a sequence of steps from `unfunded`. Its header
  says what the theorems do not show.

  | Theorem | Statement |
  |---|---|
  | `Run.sound` | Every step of a run from a state that satisfies the channel's invariant is `Sound`. |
  | `Run.accepted` | **Acceptance, and the outputs line up.** For a channel output a step of a run spends at input `i`: an earlier step's transaction has that output, with its script and amount, at the outpoint input `i` names, and the rule accepts the witness of input `i` against it. |
  | `Run.value` | **Value along a run.** What the unspent outputs held and what wallets added is what the unspent outputs hold, what was paid out and what was left as fee. |
  | `Run.whole` | **A whole life creates no value.** From `unfunded` to a closed or resolved channel, what wallets put in is what was paid out and what was left as fee. |
  | `Run.lineage` | **Lineage.** Each unspent output of a state a run reaches is an output of a transaction of the run. |
-/

namespace PqChain.Flow

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChain.Props

variable {rule : Rule}

/-- Every step from a state that satisfies the channel's invariant is
sound. -/
theorem fire_sound {s : State} {a : Action} {m : Move} (hwf : s.Wf)
    (h : fire rule s a = some m) : Sound rule s m :=
  (fire_sound_wf hwf h).1

/-- Every step keeps the channel's invariant. -/
theorem fire_wf {s : State} {a : Action} {m : Move} (hwf : s.Wf)
    (h : fire rule s a = some m) : m.next.Wf :=
  (fire_sound_wf hwf h).2

/-- **The value of one step.** What the channel's unspent outputs held and
what wallets added is what the unspent outputs hold after the step, what
its transaction paid out of the channel and what it left as fee. -/
theorem Sound.value {s : State} {m : Move} (h : Sound rule s m) :
    s.value + m.walletIn = m.next.value + m.paid + m.fee := by
  have h1 := h.kept
  have h2 := h.covered
  have h3 := h.created_le
  simp only [Move.fee, Move.paid, Move.inValue] at *
  omega

/-- A run keeps the channel's invariant. -/
theorem Run.wf {s s' : State} {ms : List Move} (h : Run rule s ms s') (hwf : s.Wf) : s'.Wf := by
  induction h with
  | nil s => exact hwf
  | cons hf _ ih => exact ih (fire_wf hwf hf)

/-- **Every step of a run is sound.** -/
theorem Run.sound {s s' : State} {ms : List Move} (h : Run rule s ms s') (hwf : s.Wf) :
    ∀ m ∈ ms, ∃ s₀, Sound rule s₀ m := by
  induction h with
  | nil s => simp
  | cons hf _ ih =>
    intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨_, fire_sound hwf hf⟩
    · exact ih (fire_wf hwf hf) m hm

/-- **Value along a run.** What the channel's unspent outputs held at the
start and what wallets added along the way is what the unspent outputs
hold at the end, what the run's transactions paid out of the channel and
what they left as fee.

Hypothesis: the first state satisfies the channel's invariant, which
`unfunded` does. -/
theorem Run.value {s s' : State} {ms : List Move} (h : Run rule s ms s') (hwf : s.Wf) :
    s.value + (ms.map Move.walletIn).sum =
      s'.value + (ms.map Move.paid).sum + (ms.map Move.fee).sum := by
  induction h with
  | nil s => simp
  | cons hf _ ih =>
    have h1 := (fire_sound hwf hf).value
    have h2 := ih (fire_wf hwf hf)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **A whole life creates no value.** In a run from `unfunded` to a
cooperatively closed channel or to a resolved one, what wallets put into
the run's transactions is what those transactions paid out of the channel
and what they left as fee. -/
theorem Run.whole {s : State} {ms : List Move} (h : Run rule .unfunded ms s)
    (hend : s = .closed ∨ s.Resolved) :
    (ms.map Move.walletIn).sum = (ms.map Move.paid).sum + (ms.map Move.fee).sum := by
  have hv := h.value (by trivial)
  have hs : s.value = 0 := by
    rcases hend with rfl | rfl <;> rfl
  have h0 : State.unfunded.value = 0 := rfl
  omega

/-! ## Lineage -/

/-- A channel output is an output of the transaction of one of these
moves: at the index its outpoint names, that transaction pays the output's
amount to the output's tree. -/
def Backed (rule : Rule) (ms : List Move) (slot : Slot) : Prop :=
  ∃ m ∈ ms, ∃ t, m.tx = some t ∧ ∃ i,
    slot.outpoint = ⟨t.txid, UInt32.ofNat i⟩ ∧
      t.body.outputs.val[i]? = some (slot.kind.txOut rule)

/-- Along a run that starts with every unspent output backed by an earlier
history, every unspent output stays backed, and each channel output a step
spends is backed by the history and the steps before it. -/
theorem Run.backed {s s' : State} {ms : List Move} (h : Run rule s ms s') (hwf : s.Wf)
    {hist : List Move} (hb : ∀ slot ∈ s.slots, Backed rule hist slot) :
    (∀ slot ∈ s'.slots, Backed rule (hist ++ ms) slot) ∧
      ∀ pre m post, ms = pre ++ m :: post → ∀ slot ∈ m.spends, Backed rule (hist ++ pre) slot := by
  induction h generalizing hist with
  | nil s =>
    refine ⟨by simpa using hb, ?_⟩
    intro pre m post h
    simp at h
  | @cons s s' a m ms hf _ ih =>
    obtain ⟨hs, hwf'⟩ := fire_sound_wf hwf hf
    have hb' : ∀ slot ∈ m.next.slots, Backed rule (hist ++ [m]) slot := by
      intro slot hslot
      rcases hs.next_mem slot hslot with h | h
      · obtain ⟨m', hm', rest⟩ := hb slot h
        exact ⟨m', by simp [hm'], rest⟩
      · cases htx : m.tx with
        | none =>
          rw [(hs.offchain htx).2.2] at h
          cases h
        | some t => exact ⟨m, by simp, t, htx, hs.creates t htx slot h⟩
    obtain ⟨h1, h2⟩ := ih hwf' hb'
    refine ⟨by simpa using h1, ?_⟩
    intro pre m' post heq slot hslot
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simpa using hb slot (hs.spends_mem slot hslot)
    | cons x pre =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simpa using h2 pre m' post rfl slot hslot

/-- **Lineage.** In every state a run from `unfunded` reaches, each unspent
output of the channel is an output of a transaction of the run: at the
index its outpoint names, that transaction pays the output's amount to the
output's tree. What any accepted spend of such an output contains is
`Kind.paths`. -/
theorem Run.lineage {s : State} {ms : List Move} (h : Run rule .unfunded ms s) :
    ∀ slot ∈ s.slots, Backed rule ms slot := by
  have := (h.backed (hist := []) (by trivial) (by simp [State.slots])).1
  simpa using this

/-- The entry of a mapped list followed by another list, at an index of
the first. -/
theorem getElem?_map_append {α β : Type} {l : List α} {r : List β} {f : α → β} {i : Nat} {x : α}
    (h : l[i]? = some x) : (l.map f ++ r)[i]? = some (f x) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

/-- **Acceptance, and the outputs line up.** Take a run from `unfunded`, a
step of it with transaction `t`, and a channel output `slot` that the step
spends at input `i`. Then some earlier step of the run has a transaction
`t'` and an index `j` such that:

* input `i` of `t` names the outpoint `(t'.txid, j)`,
* output `j` of `t'` pays the output's amount to the output's tree, and
  that is the output the rule is run against at input `i`,
* and, when the output has a tree, the base-layer rule accepts the witness
  of input `i` for the tree's root, in the spend of input `i` by `t` with
  the outputs the step spends.

Hypotheses of the last part: `Active`, and that the trees of the wallet
coins the step spends are within the proof depth, which matters only for
`bump`. The acceptance is of the witness the builder made. -/
theorem Run.accepted {s : State} {ms pre post : List Move} {m : Move} {t : Tx}
    (h : Run rule .unfunded ms s) (hms : ms = pre ++ m :: post) (ht : m.tx = some t) {i : Nat}
    {slot : Slot} (hi : m.spends[i]? = some slot) :
    ∃ m' ∈ pre, ∃ t', m'.tx = some t' ∧ ∃ j,
      t.body.inputs.val[i]?.map (·.prevout) = some ⟨t'.txid, UInt32.ofNat j⟩ ∧
      t'.body.outputs.val[j]? = some (slot.kind.txOut rule) ∧
      (m.prevouts rule)[i]? = some (slot.kind.txOut rule) ∧
      ∀ flags d, Active rule flags → (∀ c ∈ m.wallet, c.tree.tree.depth ≤ 128) →
        slot.kind.tree = some d →
        verifyOutput rule flags ⟨m.prevouts rule, i, t⟩ (t.inputWitness i) (d.root rule) =
          .ok () := by
  obtain ⟨s₀, hs⟩ := h.sound (by trivial) m (by simp [hms])
  have hback := (h.backed (hist := []) (by trivial) (by simp [State.slots])).2 pre m post hms slot
    (List.mem_of_getElem? hi)
  obtain ⟨m', hm', t', ht', j, hout, hj⟩ := hback
  refine ⟨m', by simpa using hm', t', ht', j, ?_, hj, getElem?_map_append hi, ?_⟩
  · have hin := hs.inputs t ht
    rw [← List.getElem?_map, hin, Move.outpoints, getElem?_map_append hi, hout]
  · intro flags d hact hdepth hd
    exact hs.accepted t ht flags hact hdepth i d (by
      rw [Move.trees, getElem?_map_append hi, hd])

end PqChain.Flow
