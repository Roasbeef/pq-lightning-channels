import LeanScript.Assemble
/-!
  # btclean's assembler, unfolded the way pqtx's `Assemble` runs

  pqtx's `Assemble` builds the unsigned transaction, asks each plan's
  witnesser for its witness in input order, stops at the first failure, and
  fails when no input has witness data. These lemmas state btclean's
  `assemble` in those terms, so that the Go proof can compare a loop
  invariant with it: a witness stack converts back to itself
  (`toWitnessStack_val`), `collectWitnesses` over plans that all produce a
  witness (`collect_some`) or over plans of which one fails
  (`collect_none`), and `assemble` itself (`assemble_nil`,
  `assemble_some`, `assemble_none_witness`, `assemble_none_empty`).
-/

namespace PqGoose.Tx

open BtcLean BtcLean.Serialize BtcLean.Script LeanScript

/-- A witness stack's items as byte lists. -/
def stackItems (st : WitnessStack) : List (List UInt8) := st.val.map Subtype.val

/-- A witness stack's items convert back to the stack. -/
theorem toWitnessStack_val (st : WitnessStack) : toWitnessStack (stackItems st) = some st := by
  unfold toWitnessStack stackItems
  have h : (st.val.map Subtype.val).length < 2 ^ 64 ∧
      ∀ e ∈ st.val.map Subtype.val, e.length < 2 ^ 64 := by
    refine ⟨by simpa using st.2, ?_⟩
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨x, -, rfl⟩ := he
    exact x.2
  rw [dite_eq_left h]
  congr 1
  apply Subtype.ext
  simp only
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- The witnesses of a transaction, in input order: a SegWit transaction's
sts, and none for any other. -/
def txWitnesses : Tx → List WitnessStack
  | .segwit _ ins _ _ _ => segwitWitnesses ins
  | _ => []

/-- `collectWitnesses` from index `i` over plans that each produce the
items of the matching stack is `some` of those stacks. -/
theorem collect_some (spent : List TxOut) (tx : Tx) :
    ∀ (plans : List InputPlan) (i : Nat) (sts : List WitnessStack),
      sts.length = plans.length →
      (∀ j (hj : j < plans.length) (hs : j < sts.length),
        plans[j].witness ⟨spent, i + j, tx⟩ = some (stackItems sts[j])) →
      collectWitnesses spent tx i plans = some sts
  | [], _, sts, hl, _ => by
    cases sts with
    | nil => rfl
    | cons _ _ => simp at hl
  | plan :: plans, i, sts, hl, h => by
    cases sts with
    | nil => simp at hl
    | cons st sts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have h0 := h 0 (by simp) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      have ih := collect_some spent tx plans (i + 1) sts hl (fun j hj hs => by
        have := h (j + 1) (by simpa using hj) (by simpa using hs)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      simp only [collectWitnesses, h0, Option.bind_eq_bind, Option.bind_some, toWitnessStack_val,
        ih, Option.pure_def]

/-- `collectWitnesses` from index `i` is `none` when plan `k` produces no
witness, whatever the plans before it produce. -/
theorem collect_none (spent : List TxOut) (tx : Tx) :
    ∀ (plans : List InputPlan) (i k : Nat) (hk : k < plans.length),
      (∀ j (hj : j < k), ∃ st, plans[j].witness ⟨spent, i + j, tx⟩ = some (stackItems st)) →
      plans[k].witness ⟨spent, i + k, tx⟩ = none →
      collectWitnesses spent tx i plans = none
  | [], _, _, hk, _, _ => by simp at hk
  | plan :: plans, i, k, hk, hprev, hnone => by
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at hnone
      simp [collectWitnesses, hnone]
    | succ k =>
      obtain ⟨st, hst⟩ := hprev 0 (by omega)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hst
      have ih := collect_none spent tx plans (i + 1) k (by simpa using hk)
        (fun j hj => by
          obtain ⟨st', h'⟩ := hprev (j + 1) (by omega)
          exact ⟨st', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h'⟩)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hnone)
      simp [collectWitnesses, hst, ih]

/-- The unsigned body of `assemble`, for counts that fit. -/
def bodyOf (version lockTime : UInt32) (plans : List InputPlan) (outputs : List TxOut)
    (hp : plans.length < 2 ^ 64) (ho : outputs.length < 2 ^ 64) : TxBody :=
  ⟨version, ⟨plans.map InputPlan.txIn, by simpa using hp⟩, ⟨outputs, ho⟩, lockTime⟩

/-- The unsigned transaction of `assemble`, for plans that are not empty. -/
def unsignedOf (version lockTime : UInt32) (plans : List InputPlan) (outputs : List TxOut)
    (hp : plans.length < 2 ^ 64) (ho : outputs.length < 2 ^ 64) (hne : plans ≠ []) : Tx :=
  .legacy (bodyOf version lockTime plans outputs hp ho) (by simpa [bodyOf] using hne)

/-- With no plans, `assemble` returns `none`. -/
theorem assemble_nil (version lockTime : UInt32) (outputs : List TxOut) :
    assemble version lockTime [] outputs = none := by
  simp [assemble, unsignedBody, CountedList.ofList?, Tx.legacy?]
  split <;> simp

/-- `assemble` as the Go code runs it: for counts that fit and plans that are
not empty, it is the witnesses' collection on the unsigned transaction,
then the SegWit transaction if some witness is not empty. -/
theorem assemble_eq (version lockTime : UInt32) (plans : List InputPlan) (outputs : List TxOut)
    (hp : plans.length < 2 ^ 64) (ho : outputs.length < 2 ^ 64) (hne : plans ≠ []) :
    assemble version lockTime plans outputs =
      (collectWitnesses (plans.map InputPlan.spent)
        (unsignedOf version lockTime plans outputs hp ho hne) 0 plans).bind fun wstacks =>
        let inputs := List.zipWith SegwitInput.mk (plans.map InputPlan.txIn) wstacks
        if h : inputs.length < 2 ^ 64 then
          if hw : ∃ input, input ∈ inputs ∧ input.witness.NonEmpty then
            some (.segwit version ⟨inputs, h⟩ ⟨outputs, ho⟩ lockTime hw)
          else none
        else none := by
  have hp' : (plans.map InputPlan.txIn).length < 2 ^ 64 := by simpa using hp
  have hne' : (plans.map InputPlan.txIn) ≠ [] := by simpa using hne
  simp only [assemble, unsignedBody, CountedList.ofList?, dite_eq_left hp', dite_eq_left ho,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Tx.legacy?]
  rw [dite_eq_left hne']
  rfl

/-- `assemble` returns `none` when plan `k` produces no witness and the
plans before it do. -/
theorem assemble_none_witness (version lockTime : UInt32) (plans : List InputPlan)
    (outputs : List TxOut) (hp : plans.length < 2 ^ 64) (ho : outputs.length < 2 ^ 64)
    (hne : plans ≠ []) (k : Nat) (hk : k < plans.length)
    (hprev : ∀ j (hj : j < k), ∃ st, plans[j].witness
      ⟨plans.map InputPlan.spent, j, unsignedOf version lockTime plans outputs hp ho hne⟩ =
        some (stackItems st))
    (hnone : plans[k].witness
      ⟨plans.map InputPlan.spent, k, unsignedOf version lockTime plans outputs hp ho hne⟩ = none) :
    assemble version lockTime plans outputs = none := by
  rw [assemble_eq version lockTime plans outputs hp ho hne,
    collect_none _ _ plans 0 k hk (by simpa using hprev) (by simpa using hnone)]
  rfl

/-- When every plan produces a witness and some witness is not empty,
`assemble` returns the SegWit transaction whose body is the unsigned one and
whose witnesses are the stacks produced. -/
theorem assemble_some (version lockTime : UInt32) (plans : List InputPlan)
    (outputs : List TxOut) (hp : plans.length < 2 ^ 64) (ho : outputs.length < 2 ^ 64)
    (hne : plans ≠ []) (sts : List WitnessStack) (hl : sts.length = plans.length)
    (h : ∀ j (hj : j < plans.length) (hs : j < sts.length), plans[j].witness
      ⟨plans.map InputPlan.spent, j, unsignedOf version lockTime plans outputs hp ho hne⟩ =
        some (stackItems sts[j]))
    (hw : ∃ st ∈ sts, st.val ≠ []) :
    ∃ t, assemble version lockTime plans outputs = some t ∧
      t.body = bodyOf version lockTime plans outputs hp ho ∧ txWitnesses t = sts := by
  rw [assemble_eq version lockTime plans outputs hp ho hne,
    collect_some _ _ plans 0 sts hl (by simpa using h)]
  have hlen : (List.zipWith SegwitInput.mk (plans.map InputPlan.txIn) sts).length < 2 ^ 64 := by
    simp only [List.length_zipWith, List.length_map, hl, Nat.min_self]; exact hp
  have hex : ∃ input, input ∈ List.zipWith SegwitInput.mk (plans.map InputPlan.txIn) sts ∧
      input.witness.NonEmpty := by
    obtain ⟨st, hst, hne⟩ := hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    refine ⟨⟨(plans.map InputPlan.txIn)[j]'(by simp; omega), sts[j]⟩, ?_, hne⟩
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩
  simp only [Option.bind_some, dite_eq_left hlen, dite_eq_left hex]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [Tx.body, bodyOf, TxBody.mk.injEq, true_and, and_true]
    apply Subtype.ext
    simp only
    exact List.map_zipWith_left (fun _ _ => rfl) _ sts (by simp [hl])
  · simp only [txWitnesses, segwitWitnesses]
    exact List.map_zipWith_right (fun _ _ => rfl) _ sts (by simp [hl])

/-- When every plan produces a witness and every witness is empty,
`assemble` returns `none`. -/
theorem assemble_none_empty (version lockTime : UInt32) (plans : List InputPlan)
    (outputs : List TxOut) (hp : plans.length < 2 ^ 64) (ho : outputs.length < 2 ^ 64)
    (hne : plans ≠ []) (sts : List WitnessStack) (hl : sts.length = plans.length)
    (h : ∀ j (hj : j < plans.length) (hs : j < sts.length), plans[j].witness
      ⟨plans.map InputPlan.spent, j, unsignedOf version lockTime plans outputs hp ho hne⟩ =
        some (stackItems sts[j]))
    (hw : ∀ st ∈ sts, st.val = []) :
    assemble version lockTime plans outputs = none := by
  rw [assemble_eq version lockTime plans outputs hp ho hne,
    collect_some _ _ plans 0 sts hl (by simpa using h)]
  have hex : ¬ ∃ input, input ∈ List.zipWith SegwitInput.mk (plans.map InputPlan.txIn) sts ∧
      input.witness.NonEmpty := by
    rintro ⟨input, hin, hne⟩
    rw [List.mem_iff_getElem] at hin
    obtain ⟨j, hj, rfl⟩ := hin
    simp only [List.getElem_zipWith] at hne
    exact hne (hw _ (List.getElem_mem _))
  simp only [Option.bind_some]
  split
  · rfl
  · rfl

/-- Setting element `k` of a list whose first `k` elements are `f` of a
prefix and whose rest is filler extends the prefix by one. -/
theorem set_take_replicate {α β : Type} (f : α → β) (l : List α) (z : β) (k : Nat)
    (hk : k < l.length) :
    ((l.take k).map f ++ List.replicate (l.length - k) z).set k (f l[k]) =
      (l.take (k + 1)).map f ++ List.replicate (l.length - (k + 1)) z := by
  have h1 : ((l.take k).map f).length = k := by simp; omega
  rw [List.set_append_right _ _ (by omega), h1, Nat.sub_self]
  obtain ⟨m, hm⟩ : ∃ m, l.length - k = m + 1 := ⟨l.length - k - 1, by omega⟩
  rw [hm, List.replicate_succ, List.set_cons_zero, List.take_succ_eq_append_getElem hk,
    List.map_append, List.append_assoc]
  simp only [List.map_cons, List.map_nil, List.singleton_append]
  congr 3
  omega

/-- The first `k + 1` elements of a list with element `k` set are the first
`k` elements and the new one. -/
theorem take_succ_set {α : Type} (l : List α) (k : Nat) (x : α) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_set_self,
    List.take_set_of_le (Nat.le_refl k)]

/-- Setting element `k` of a list whose first `k` elements are `l` and whose
rest is padding appends to `l`. -/
theorem set_append_replicate {α : Type} (l : List α) (z x : α) (n : Nat) (hl : l.length < n + 1)
    (hn : l.length < n) :
    (l ++ List.replicate (n - l.length) z).set l.length x =
      (l ++ [x]) ++ List.replicate (n - (l.length + 1)) z := by
  have : n - l.length = (n - (l.length + 1)) + 1 := by omega
  rw [this, List.replicate_succ, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    List.set_cons_zero, List.append_assoc]
  rfl

end PqGoose.Tx
