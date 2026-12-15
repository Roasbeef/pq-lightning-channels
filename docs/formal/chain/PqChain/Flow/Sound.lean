import PqChain.Flow.Commit
import PqChain.Props.Disabled

/-!
  # Every step of the channel, checked against the base-layer rule

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain/Flow/Machine.lean` gives each step of the channel a
  transaction. This module proves, for every step and then for every run,
  the three things that make the steps one life of one channel and not
  thirteen separate transactions.

  **1. Acceptance, and the outputs line up.** `Sound.accepted`: in the
  transaction of a step, the base-layer rule accepts the witness of every
  input that spends a tree, against the outputs the step says it spends.
  `Run.accepted` adds what a single transaction cannot say: in a run from
  `unfunded`, the output a step spends is one that the transaction of an
  earlier step of the same run created, at the outpoint the input names,
  with the script and the amount the rule was run against. Each
  acceptance is `PqChain.Tx.assemble_accepted`, the theorem behind every
  `_accepted` theorem of `PqChain/Tx/Channel.lean`. The new content is
  the second half.

  **2. Value.** `Sound.covered`: the outputs of a step's transaction do
  not exceed the outputs it spends. `Run.value`: along a run, what the
  channel's unspent outputs held and what wallets added is what the
  channel's unspent outputs hold, what was paid out of the channel and
  what was left as fee. `Run.whole`: for a whole life, from the first state to
  a closed or resolved channel, what wallets put in is what was paid out
  and what was left as fee.

  **3. Lineage.** `Run.lineage`: in every state a run from the first state
  reaches, each unspent output of the channel is an output of a
  transaction of the run. With `Kind.paths` of
  `PqChain/Flow/Resolution.lean` this says what any accepted spend of
  that output must contain.

  ## What these do not say

  * **They are about built transactions.** `Sound.accepted` is about the
    witness the builder made. What holds of every accepted witness,
    whoever made it, is `Kind.paths`.
  * **They do not say a step can be taken.** A step exists when its
    builder returns a transaction, which needs material the rule's
    verification parameters accept. `PqChain/Flow/Tests.lean` takes every
    step on the toy channel.
  * **"Fee" is arithmetic.** It is what a transaction's inputs hold
    beyond its outputs. Nothing here is the consensus rule that inputs
    cover outputs, and a second-level or PTLC-claim transaction, as
    built, leaves none: its broadcaster adds an input (HT6).
  * **An outpoint is a name.** `Run.accepted` says the input names the
    outpoint of an earlier transaction's output. That a chain gives one
    output to one outpoint is the chain's rule and is not modelled. That
    no outpoint is spent twice along a run is `Run.no_double_spend`.
-/

namespace PqChain.Flow

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChain.Props

/-! ## What a reachable channel holds -/

/-- **The channel's invariant.** `fund` and `update` establish it. -/
structure Channel.Wf (ch : Channel) : Prop where
  /-- The opener's current commitment is a commitment of this channel. -/
  opener : ch.Admits ch.opener
  /-- The acceptor's current commitment is a commitment of this channel. -/
  acceptor : ch.Admits ch.acceptor
  /-- Every revoked commitment is a commitment of this channel, held with
  a secret that hashes to its `per_commitment_hash`. -/
  revoked : ∀ r ∈ ch.revoked, ch.Admits r.commitment ∧ Channel.Reveals r.commitment r.secret
  /-- The two current commitments are the two sides of one state. -/
  mirror : Mirror ch.opener ch.acceptor
  /-- The two current commitments have the same commitment number. -/
  level : ch.number ch.acceptor = ch.number ch.opener
  /-- Every revoked commitment's number is below the current one. -/
  below : ∀ r ∈ ch.revoked, ch.number r.commitment < ch.number ch.opener
  /-- No revoked commitment has the `per_commitment_hash` of a current
  one. -/
  unrevoked : ∀ r ∈ ch.revoked,
    Channel.hashOf r.commitment ≠ Channel.hashOf ch.opener ∧
      Channel.hashOf r.commitment ≠ Channel.hashOf ch.acceptor

/-- The invariant of a phase: that of its channel, when it has one. -/
def Phase.Wf : Phase → Prop
  | .funded ch => ch.Wf
  | _ => True

/-- The invariant of a state: that of its phase. -/
abbrev State.Wf (s : State) : Prop := s.phase.Wf

/-! ## What a move spends -/

namespace Move

variable (m : Move)

/-- The transaction outputs a move's transaction spends, in the order of
its inputs. -/
def prevouts (rule : Rule) : List TxOut :=
  m.spends.map (·.kind.txOut rule) ++ m.wallet.map fun c => txOut rule c.tree c.value

/-- The tree each input of a move's transaction spends, and `none` for the
anchor. -/
def trees : List (Option Output) := m.spends.map (·.kind.tree) ++ m.wallet.map fun c => some c.tree

/-- What wallets add to a move's transaction: the amounts of the wallet
coins the action names. A step refuses a coin whose outpoint is an unspent
channel output or was spent before (`Move.Fresh`), so no amount is counted
twice along a run. Nothing says a transaction created the coin. -/
def walletIn : Nat := coinSum m.wallet

/-- What the outputs a move's transaction spends hold. -/
def inValue : Nat := total m.spends + m.walletIn

/-- What the outputs of a move's transaction hold. -/
def outValue : Nat :=
  match m.tx with
  | some t => outSum t.body.outputs.val
  | none => 0

/-- What a move's transaction leaves as fee: what it spends beyond what it
pays. -/
def fee : Nat := m.inValue - m.outValue

/-- What a move's transaction pays out of the channel: its outputs beyond
the channel outputs it creates. -/
def paid : Nat := m.outValue - total m.creates

end Move

/-- **What every step satisfies.** `step_sound_wf` proves it for every row
of the transition table from a phase that satisfies the channel's
invariant. -/
structure Sound (rule : Rule) (s : Phase) (m : Move) : Prop where
  /-- The channel outputs a step spends are unspent in the state it is
  taken from. -/
  spends_mem : ∀ slot ∈ m.spends, slot ∈ s.slots
  /-- The unspent outputs of the next state were unspent before or are
  created by the step. -/
  next_mem : ∀ slot ∈ m.next.slots, slot ∈ s.slots ∨ slot ∈ m.creates
  /-- A step off chain spends and creates nothing. -/
  offchain : m.tx = none → m.spends = [] ∧ m.wallet = [] ∧ m.creates = []
  /-- The inputs of the transaction name the outpoints of the outputs the
  step spends, in order. -/
  inputs : ∀ t, m.tx = some t → t.body.inputs.val.map (·.prevout) = m.outpoints
  /-- Each channel output the step creates is an output of the
  transaction: at the index its outpoint names, the transaction pays the
  output's amount to the output's tree. -/
  creates : ∀ t, m.tx = some t → ∀ slot ∈ m.creates, ∃ i,
    slot.outpoint = ⟨t.txid, UInt32.ofNat i⟩ ∧
      t.body.outputs.val[i]? = some (slot.kind.txOut rule)
  /-- **Acceptance.** The base-layer rule accepts the witness of every
  input that spends a tree, in the spend of that input by the transaction
  with the outputs the step spends. -/
  accepted : ∀ t, m.tx = some t → ∀ flags, Active rule flags →
    (∀ c ∈ m.wallet, c.tree.tree.depth ≤ 128) → ∀ i d, m.trees[i]? = some (some d) →
      verifyOutput rule flags ⟨m.prevouts rule, i, t⟩ (t.inputWitness i) (d.root rule) = .ok ()
  /-- **No step creates value.** The outputs of the transaction do not
  exceed the outputs it spends. -/
  covered : m.outValue ≤ m.inValue
  /-- The channel outputs the step creates are among the transaction's
  outputs, so they hold no more. -/
  created_le : total m.creates ≤ m.outValue
  /-- The channel's unspent outputs change by exactly what the step spends
  and creates. -/
  kept : m.next.value + total m.spends = s.value + total m.creates

/-! ## Lemmas about lists of outputs -/

/-- The total of two lists of outputs. -/
theorem total_append (a b : List Slot) : total (a ++ b) = total a + total b := by
  simp [total]

/-- Removing an output removes its amount. -/
theorem total_eraseIdx {l : List Slot} {i : Nat} {slot : Slot} (h : l[i]? = some slot) :
    total (l.eraseIdx i) + slot.value = total l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.eraseIdx_zero, List.tail_cons, total, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [total, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- Every tree of a channel output is within the proof depth of the base
layer. -/
theorem Kind.tree_depth {kind : Kind} {d : Output} (h : kind.tree = some d) :
    d.tree.depth ≤ 128 := by
  cases kind with
  | funding keys value =>
    cases h
    exact (Output.depth_ofBranches_le _ _ _).trans (by decide)
  | toLocal keys value =>
    cases h
    exact toLocalOutput_depth keys
  | toRemote keys value =>
    cases h
    exact keys.output_depth
  | entry keys e =>
    cases h
    exact e.tree_depth keys
  | anchor value => cases h

/-- The prevouts and the outputs of an assembled transaction are those of
its plans. -/
theorem assembled {version lockTime : UInt32} {plans : List InputPlan} {outputs : List TxOut}
    {t : Tx} (h : assemble version lockTime plans outputs = some t) :
    t.body.inputs.val.map (·.prevout) = plans.map (·.prevout) ∧ t.body.outputs.val = outputs := by
  obtain ⟨-, -, hin, hout⟩ := assemble_body h
  exact ⟨by rw [hin]; simp [InputPlan.txIn], hout⟩

/-! ## A step that spends one channel output -/

/-- A transaction with one input, which spends one unspent output of the
channel through a leaf of its tree, is a sound step. Every step but
`fund`, `update` and `bump` is this. -/
theorem sound_of_single {rule : Rule} {s next : Phase} {slot : Slot} {creates : List Slot}
    {t : Tx} {version lockTime : UInt32} {plan : InputPlan} {outputs : List TxOut}
    (h : assemble version lockTime [plan] outputs = some t) (hmem : slot ∈ s.slots)
    (hprev : plan.prevout = slot.outpoint) (hspent : plan.spent = slot.kind.txOut rule)
    (hwit : ∀ d, slot.kind.tree = some d →
      ∃ j material, plan.witness = leafWitness rule d j material)
    (hcreates : ∀ c ∈ creates, ∃ j,
      c.outpoint = ⟨t.txid, UInt32.ofNat j⟩ ∧ outputs[j]? = some (c.kind.txOut rule))
    (hcov : outSum outputs ≤ slot.value) (hcre : total creates ≤ outSum outputs)
    (hnext : ∀ x ∈ next.slots, x ∈ s.slots ∨ x ∈ creates)
    (hkept : next.value + slot.value = s.value + total creates) :
    Sound rule s ⟨some t, [slot], [], creates, next⟩ := by
  obtain ⟨hin, hout⟩ := assembled h
  refine ⟨?_, hnext, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ hmem
  · intro h
    cases h
  · intro t' ht
    cases ht
    simp [Move.outpoints, hin, hprev]
  · intro t' ht c hc
    cases ht
    rw [hout]
    exact hcreates c hc
  · intro t' ht flags hact _ i d hd
    cases ht
    cases i with
    | zero =>
      simp only [Move.trees, List.map_cons, List.map_nil, List.append_nil,
        List.getElem?_cons_zero, Option.some.injEq] at hd
      obtain ⟨j, material, hplan⟩ := hwit d hd
      have := assemble_accepted h (Kind.tree_depth hd) hact (i := 0) (by simp) hplan
      simpa [Move.prevouts, hspent] using this
    | succ i => simp [Move.trees] at hd
  · simp only [Move.outValue, Move.inValue, Move.walletIn, hout, total, coinSum, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · simpa [Move.outValue, hout] using hcre
  · simpa [total] using hkept

/-- A transaction that spends one unspent output of a published
commitment is a sound step. -/
theorem resolve_sound {rule : Rule} {unspent : List Slot} {i : Nat} {slot : Slot}
    {creates : List Slot} {t : Tx} {version lockTime : UInt32} {plan : InputPlan}
    {outputs : List TxOut} (h : assemble version lockTime [plan] outputs = some t)
    (hget : unspent[i]? = some slot) (hprev : plan.prevout = slot.outpoint)
    (hspent : plan.spent = slot.kind.txOut rule)
    (hwit : ∀ d, slot.kind.tree = some d →
      ∃ j material, plan.witness = leafWitness rule d j material)
    (hcreates : ∀ c ∈ creates, ∃ j,
      c.outpoint = ⟨t.txid, UInt32.ofNat j⟩ ∧ outputs[j]? = some (c.kind.txOut rule))
    (hcov : outSum outputs ≤ slot.value) (hcre : total creates ≤ outSum outputs) :
    Sound rule (.published unspent) (resolve unspent i slot creates t) := by
  refine sound_of_single h (List.mem_of_getElem? hget) hprev hspent hwit hcreates hcov hcre ?_ ?_
  · intro x hx
    simp only [Phase.slots, List.mem_append] at hx ⊢
    exact hx.imp_left List.mem_of_mem_eraseIdx
  · have := total_eraseIdx hget
    simp only [Phase.value, Phase.slots, total_append]
    omega

/-- A sweep's one output holds what it holds. -/
theorem outSum_singleton (out : TxOut) : outSum [out] = out.value.toNat := by
  simp [outSum]

/-! ## Each step is sound -/

variable {rule : Rule}

theorem openChannel_sound {version lockTime : UInt32} {coins : List Tx.Coin} {keys : FundingKeys}
    {value : UInt64} {factor : Nat} {change : List TxOut} {opener acceptor : Commitment}
    {m : Move}
    (h : openChannel rule version lockTime coins keys value factor change opener acceptor =
      some m) :
    Sound rule .unfunded m ∧ m.next.Wf := by
  simp only [openChannel, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, h⟩ := h
  split at h
  · rename_i hg
    cases h
    obtain ⟨hin, hout⟩ := assembled ht
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨hg.1, hg.2.1, by simp, hg.2.2.2.2.2, by rw [hg.2.2.2.1, hg.2.2.2.2.1], by simp, by simp⟩⟩
    · simp
    · intro x hx
      exact .inr hx
    · intro h
      cases h
    · intro t' ht'
      cases ht'
      simpa [Move.outpoints, Tx.Coin.plan, spendPlan, Function.comp_def] using hin
    · intro t' ht' x hx
      cases ht'
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨0, rfl, by rw [hout]; rfl⟩
    · intro t' ht' flags hact hdepth i d hd
      cases ht'
      simp only [Move.trees, List.map_nil, List.nil_append, List.getElem?_map,
        Option.map_eq_some_iff, Option.some.injEq] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      exact spendTx_accepted ht hact hi (hdepth _ (List.getElem_mem hi))
    · simp only [Move.outValue, Move.inValue, Move.walletIn, hout, total, List.map_nil,
        List.sum_nil]
      have := hg.2.2.1
      simp only [outSum, fundingOut, txOut, List.map_cons, List.sum_cons] at this ⊢
      omega
    · simp [Move.outValue, hout, total, outSum, Slot.value, Channel.slot, Kind.value, fundingOut,
        txOut]
    · simp [Phase.value, Phase.slots, total]
  · cases h

theorem updated_sound {ch : Channel} {opener acceptor : Commitment}
    {openerSecret acceptorSecret : List UInt8} {m : Move} (hwf : ch.Wf)
    (h : ch.updated opener acceptor openerSecret acceptorSecret = some m) :
    Sound rule (.funded ch) m ∧ m.next.Wf := by
  unfold Channel.updated at h
  split at h
  · rename_i hg
    cases h
    obtain ⟨hao, haa, hro, hra, hno, hna, hho, hha, hmir⟩ := hg
    simp only [Channel.hashes, List.mem_cons, List.mem_map, not_or, not_exists, not_and] at hho hha
    have hlevel := hwf.level
    refine ⟨⟨by simp, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hao, haa, ?_, hmir, ?_, ?_, ?_⟩⟩
    · intro x hx
      exact .inl hx
    · intro t ht
      cases ht
    · intro t ht
      cases ht
    · intro t ht
      cases ht
    · simp [Move.outValue]
    · simp [Move.outValue, total]
    · simp [Phase.value, Phase.slots, total, Channel.slot]
    · intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact ⟨hwf.opener, hro⟩
      · exact ⟨hwf.acceptor, hra⟩
      · exact hwf.revoked r hr
    · show ch.number acceptor = ch.number opener
      omega
    · intro r hr
      show ch.number r.commitment < ch.number opener
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · show ch.number ch.opener < ch.number opener
        omega
      · show ch.number ch.acceptor < ch.number opener
        omega
      · have := hwf.below r hr
        omega
    · intro r hr
      show Channel.hashOf r.commitment ≠ Channel.hashOf opener ∧
        Channel.hashOf r.commitment ≠ Channel.hashOf acceptor
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact ⟨fun e => hho.1 e.symm, fun e => hha.1 e.symm⟩
      · exact ⟨fun e => hho.2.1 e.symm, fun e => hha.2.1 e.symm⟩
      · exact ⟨fun e => hho.2.2 r hr e, fun e => hha.2.2 r hr e⟩
  · cases h

theorem closed_sound {ch : Channel} {version lockTime sequence : UInt32} {leaf : Nat}
    {material : Mat} {outputs : List TxOut} {m : Move}
    (h : ch.closed rule version lockTime sequence leaf material outputs = some m) :
    Sound rule (.funded ch) m ∧ m.next.Wf := by
  unfold Channel.closed at h
  split at h
  · rename_i hg
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    refine ⟨sound_of_single ht (by simp [Phase.slots]) rfl rfl ?_ (by simp) hg.2.2.1 (by simp [total])
      (by simp [Phase.slots]) (by simp [Phase.value, Phase.slots, total]), by simp [Phase.Wf]⟩
    intro d hd
    cases hd
    exact ⟨leaf, material, rfl⟩
  · cases h

theorem publish_sound {ch : Channel} {c : Commitment} {leaf : Nat} {material : Mat} {m : Move}
    (hc : ch.Admits c) (h : ch.publish rule c leaf material = some m) :
    Sound rule (.funded ch) m ∧ m.next.Wf := by
  simp only [Channel.publish, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨hf, hk, hv, htot⟩ := hc
  refine ⟨sound_of_single ht (by simp [Phase.slots]) (by simp [spendPlan, Channel.slot, hf])
    (by simp [spendPlan, Channel.slot, Kind.txOut, fundingOut, hk, hv]) ?_
    (fun x hx => c.slots_backed rule hx) ?_ (c.total_slots_le rule _) (fun x hx => .inr hx)
    (by simp [Phase.value, Phase.slots, total, Nat.add_comm]), by simp [Phase.Wf]⟩
  · intro d hd
    simp only [Channel.slot, Kind.tree, Option.some.injEq] at hd
    subst hd
    exact ⟨leaf, material, by rw [← hk]; rfl⟩
  · have := c.outSum_outputs_le rule
    simp only [Slot.value, Channel.slot, Kind.value]
    omega

theorem sweepLocal_sound {unspent : List Slot} {i : Nat} {version lockTime : UInt32}
    {hybrid : Bool} {material : Mat} {out : TxOut} {m : Move}
    (h : sweepLocal rule unspent i version lockTime hybrid material out = some m) :
    Sound rule (.published unspent) m ∧ m.next.Wf := by
  unfold sweepLocal at h
  split at h
  · rename_i prevout k value hget
    split at h
    · rename_i hle
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      refine ⟨resolve_sound ht hget rfl rfl ?_ (by simp) ?_ (by simp [total]),
        by simp [resolve, Phase.Wf]⟩
      · intro d hd
        cases hd
        exact ⟨_, material, rfl⟩
      · rw [outSum_singleton]
        exact UInt64.le_iff_toNat_le.mp hle
    · cases h
  · cases h

theorem sweepRemote_sound {unspent : List Slot} {i : Nat} {version lockTime sequence : UInt32}
    {hybrid : Bool} {material : Mat} {out : TxOut} {m : Move}
    (h : sweepRemote rule unspent i version lockTime sequence hybrid material out = some m) :
    Sound rule (.published unspent) m ∧ m.next.Wf := by
  unfold sweepRemote at h
  split at h
  · rename_i prevout p value hget
    split at h
    · rename_i hle
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      refine ⟨resolve_sound ht hget rfl rfl ?_ (by simp) ?_ (by simp [total]),
        by simp [resolve, Phase.Wf]⟩
      · intro d hd
        cases hd
        exact ⟨_, material, rfl⟩
      · rw [outSum_singleton]
        exact UInt64.le_iff_toNat_le.mp hle
    · cases h
  · cases h

theorem secondLevel_sound {unspent : List Slot} {i : Nat} {hybrid : Bool} {material : Mat}
    {m : Move} (h : secondLevel rule unspent i hybrid material = some m) :
    Sound rule (.published unspent) m ∧ m.next.Wf := by
  unfold secondLevel at h
  split at h
  · rename_i prevout k e hget
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    refine ⟨resolve_sound ht hget rfl rfl ?_ ?_ ?_ ?_, by simp [resolve, Phase.Wf]⟩
    · intro d hd
      cases hd
      exact ⟨_, material, rfl⟩
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨0, rfl, rfl⟩
    · simp [outSum, txOut, Slot.value, Kind.value]
    · simp [outSum, txOut, total, Slot.value, Kind.value]
  · cases h

theorem remoteSuccess_sound {unspent : List Slot} {i : Nat} {version lockTime sequence : UInt32}
    {hybrid : Bool} {material : Mat} {out : TxOut} {m : Move}
    (h : remoteSuccess rule unspent i version lockTime sequence hybrid material out = some m) :
    Sound rule (.published unspent) m ∧ m.next.Wf := by
  unfold remoteSuccess at h
  split at h
  · rename_i prevout k hash amount expiry hget
    split at h
    · rename_i hle
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      refine ⟨resolve_sound ht hget rfl rfl ?_ (by simp) ?_ (by simp [total]),
        by simp [resolve, Phase.Wf]⟩
      · intro d hd
        cases hd
        exact ⟨_, material, rfl⟩
      · rw [outSum_singleton]
        exact UInt64.le_iff_toNat_le.mp hle
    · cases h
  · cases h

theorem remoteTimeout_sound {unspent : List Slot} {i : Nat} {version lockTime sequence : UInt32}
    {hybrid : Bool} {material : Mat} {out : TxOut} {m : Move}
    (h : remoteTimeout rule unspent i version lockTime sequence hybrid material out = some m) :
    Sound rule (.published unspent) m ∧ m.next.Wf := by
  unfold remoteTimeout at h
  split at h
  · rename_i prevout k lock amount expiry hget
    split at h
    · rename_i hle
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      refine ⟨resolve_sound ht hget rfl rfl ?_ (by simp) ?_ (by simp [total]),
        by simp [resolve, Phase.Wf]⟩
      · intro d hd
        cases hd
        exact ⟨_, material, rfl⟩
      · rw [outSum_singleton]
        exact UInt64.le_iff_toNat_le.mp hle
    · cases h
  · cases h

theorem ptlcClaim_sound {unspent : List Slot} {i : Nat} {hybrid : Bool} {material : Mat}
    {m : Move} (h : ptlcClaim rule unspent i hybrid material = some m) :
    Sound rule (.published unspent) m ∧ m.next.Wf := by
  unfold ptlcClaim at h
  split at h
  · rename_i prevout k amount expiry hget
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    refine ⟨resolve_sound ht hget rfl rfl ?_ ?_ ?_ ?_, by simp [resolve, Phase.Wf]⟩
    · intro d hd
      cases hd
      exact ⟨_, material, rfl⟩
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨0, rfl, rfl⟩
    · simp [outSum, txOut, Slot.value, Kind.value]
    · simp [outSum, txOut, total, Slot.value, Kind.value]
  · cases h

theorem punish_sound {unspent : List Slot} {i : Nat} {version lockTime sequence : UInt32}
    {hybrid : Bool} {material : Mat} {out : TxOut} {m : Move}
    (h : punish rule unspent i version lockTime sequence hybrid material out = some m) :
    Sound rule (.published unspent) m ∧ m.next.Wf := by
  unfold punish at h
  split at h
  · rename_i prevout k value hget
    split at h
    · rename_i hle
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      refine ⟨resolve_sound ht hget rfl rfl ?_ (by simp) ?_ (by simp [total]),
        by simp [resolve, Phase.Wf]⟩
      · intro d hd
        cases hd
        exact ⟨_, material, rfl⟩
      · rw [outSum_singleton]
        exact UInt64.le_iff_toNat_le.mp hle
    · cases h
  · rename_i prevout k e hget
    split at h
    · rename_i hle
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      refine ⟨resolve_sound ht hget rfl rfl ?_ (by simp) ?_ (by simp [total]),
        by simp [resolve, Phase.Wf]⟩
      · intro d hd
        cases hd
        exact ⟨_, material, rfl⟩
      · rw [outSum_singleton]
        exact UInt64.le_iff_toNat_le.mp hle
    · cases h
  · cases h

theorem bump_sound {unspent : List Slot} {i : Nat} {lockTime : UInt32} {coin : Tx.Coin}
    {out : TxOut} {m : Move} (h : bump rule unspent i lockTime coin out = some m) :
    Sound rule (.published unspent) m ∧ m.next.Wf := by
  unfold bump at h
  split at h
  · rename_i prevout value hget
    split at h
    · rename_i hle
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hin, hout⟩ := assembled ht
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [Phase.Wf]⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        exact hx ▸ List.mem_of_getElem? hget
      · intro x hx
        exact .inl (List.mem_of_mem_eraseIdx hx)
      · intro h
        cases h
      · intro t' ht'
        cases ht'
        simpa [Move.outpoints, anchorPlan, Tx.Coin.plan, spendPlan] using hin
      · intro t' ht' x hx
        simp at hx
      · intro t' ht' flags hact hdepth j d hd
        cases ht'
        match j with
        | 0 => simp [Move.trees, Kind.tree] at hd
        | 1 =>
          simp only [Move.trees, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hd
          subst hd
          exact feeChild_accepted ht hact (hdepth coin (by simp))
        | j + 2 => simp [Move.trees] at hd
      · simp only [Move.outValue, Move.inValue, Move.walletIn, hout, total, coinSum, outSum,
          Slot.value, Kind.value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · simp [total]
      · have := total_eraseIdx hget
        simp only [Phase.value, Phase.slots, total, Slot.value, Kind.value, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
        omega
    · cases h
  · cases h

/-! ## Every step -/

/-- **Every step is sound, and keeps the channel's invariant.** -/
theorem step_sound_wf {s : Phase} {a : Action} {m : Move} (hwf : s.Wf)
    (h : step rule s a = some m) : Sound rule s m ∧ m.next.Wf := by
  unfold step at h
  split at h
  · exact openChannel_sound h
  · exact updated_sound hwf h
  · exact closed_sound h
  · rename_i ch who leaf material
    have hc : ch.Admits (ch.current who) := by
      cases who
      · exact hwf.opener
      · exact hwf.acceptor
    exact publish_sound hc h
  · rename_i ch index leaf material
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    exact publish_sound (hwf.revoked r (List.mem_of_getElem? hr)).1 h
  · exact sweepLocal_sound h
  · exact sweepRemote_sound h
  · exact secondLevel_sound h
  · exact remoteSuccess_sound h
  · exact remoteTimeout_sound h
  · exact ptlcClaim_sound h
  · exact punish_sound h
  · exact bump_sound h
  · cases h

end PqChain.Flow
