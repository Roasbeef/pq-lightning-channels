import PqChain.Flow.Machine

/-!
  # The outputs of a commitment transaction, counted

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain/Tx/Channel.lean` builds the outputs of a commitment by listing
  candidates and sorting them (CT3). This module says what that list holds
  and what it adds up to, for every commitment.

  * `Commitment.mem_outputs_iff`: **the outputs are exactly** `to_local`
    and `to_remote` when at or above the dust limit, one output for each
    entry that is not trimmed, and the anchor.
  * `Commitment.fee`: what a commitment transaction leaves to the miner. A
    commitment has no fee output and no fee rate (CT1, CT5), so this is
    only what the rules drop: a balance below the dust limit, and the
    trimmed amounts beyond the anchor's 240 satoshis (CT9).
  * `Commitment.outSum_outputs`: **the outputs and the fee add up to the
    balances and the entries.** Nothing else enters or leaves.
  * `Commitment.slots_backed`: each channel output a commitment creates is
    an output of the transaction, at the index its outpoint names, paying
    its amount to its tree.
-/

namespace PqChain.Flow

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx

/-! ## Sums over a filtered list -/

/-- Filtering the entries of an indexed list by a test of the entry, and
adding up a function of the entry, is the same on the list itself. -/
theorem sum_zipIdx_filter {α : Type} (l : List α) (f : α → Bool) (g : α → Nat) (n : Nat) :
    (((l.zipIdx n).filter fun p => f p.1).map fun p => g p.1).sum = ((l.filter f).map g).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.filter_cons]
    split <;> simp [ih]

/-- A sum splits into the part that passes a test and the part that does
not. -/
theorem sum_filter_add {α : Type} (l : List α) (f : α → Bool) (g : α → Nat) :
    ((l.filter f).map g).sum + ((l.filter fun a => !f a).map g).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases f a <;> simp <;> omega

/-- A sum over the entries a partial function keeps is at most the sum
over all of them, when each kept entry counts for no more. -/
theorem sum_filterMap_le {α β : Type} (l : List α) (f : α → Option β) (g : β → Nat)
    (h : α → Nat) (hle : ∀ a ∈ l, ∀ b, f a = some b → g b ≤ h a) :
    ((l.filterMap f).map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih fun a ha => hle a (List.mem_cons_of_mem _ ha)
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases hf : f a with
    | none => simp only; omega
    | some b =>
      have := hle a List.mem_cons_self b hf
      simp only [List.map_cons, List.sum_cons]
      omega

end PqChain.Flow

namespace PqChain.Tx.Commitment

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChain.Flow

variable (rule : Rule) (c : Commitment)

/-- The trimmed amounts of a commitment, added up. -/
def trimmedSum : Nat := ((c.entries.filter c.trimmed).map (·.amount.toNat)).sum

/-- **What a commitment transaction leaves as fee.** A balance below the
owner's dust limit has no output (CT3), and the trimmed amounts beyond the
anchor's cap of 240 satoshis have none either (CT9). There is no other fee
(CT1, CT5). -/
def fee : Nat :=
  (if c.dustLimit ≤ c.toLocal then 0 else c.toLocal.toNat) +
    (if c.dustLimit ≤ c.toRemote then 0 else c.toRemote.toNat) +
    (c.trimmedSum - anchorCap)

/-- The anchor holds the trimmed amounts, capped (CT9). -/
theorem anchorValue_toNat : c.anchorValue.toNat = min anchorCap c.trimmedSum := by
  have h : min anchorCap c.trimmedSum < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
  simp only [anchorValue, trimmedSum] at h ⊢
  rw [UInt64.toNat_ofNat_of_lt' h]

/-- A commitment's outputs hold what its candidates hold: sorting does not
change a sum. -/
theorem outSum_outputs_eq :
    outSum (c.outputs rule) = outSum ((c.candidates rule).map (·.out)) := by
  unfold outputs ordered outSum
  exact (((List.mergeSort_perm _ _).map _).map _).sum_nat

/-- **The outputs and the fee add up to the balances and the entries.** -/
theorem outSum_outputs : outSum (c.outputs rule) + c.fee = c.total := by
  have hsplit := sum_filter_add c.entries c.trimmed (·.amount.toNat)
  have hidx := sum_zipIdx_filter c.entries (fun e => !c.trimmed e) (·.amount.toNat) 0
  have hanchor := c.anchorValue_toNat
  rw [outSum_outputs_eq]
  simp only [candidates, outSum, List.map_append, List.sum_append, List.map_map]
  have hentries : (List.map ((fun x : TxOut => x.value.toNat) ∘ (fun x : Candidate => x.out) ∘
      fun p : Entry × Nat => (⟨.entry p.2, txOut rule (p.1.tree c.keys) p.1.amount, p.1.expiry.1⟩ :
        Candidate)) (c.entries.zipIdx.filter fun p => !c.trimmed p.1)).sum =
      ((c.entries.filter fun e => !c.trimmed e).map (·.amount.toNat)).sum := by
    rw [← hidx]
    rfl
  rw [hentries]
  simp only [fee, total, trimmedSum] at hsplit hanchor ⊢
  have hcap : anchorCap = 240 := rfl
  split <;> split <;>
    simp [anchorOut, txOut, hanchor] <;> omega

/-- The outputs do not exceed the balances and the entries. -/
theorem outSum_outputs_le : outSum (c.outputs rule) ≤ c.total := by
  have := c.outSum_outputs rule
  omega

/-- An output of the commitment is the output of a candidate. -/
theorem mem_outputs {out : TxOut} :
    out ∈ c.outputs rule ↔ ∃ cand ∈ c.candidates rule, cand.out = out := by
  simp only [outputs, ordered, List.mem_map, (List.mergeSort_perm _ _).mem_iff]

/-- **The outputs of a commitment transaction are exactly these** (CT3,
CT4, CT9): `to_local` with the owner's balance and `to_remote` with the
remote node's, each when at or above the owner's dust limit, one output
for each entry that is not trimmed, of the entry's amount and to the
entry's tree, and the anchor. -/
theorem mem_outputs_iff {out : TxOut} :
    out ∈ c.outputs rule ↔
      (c.dustLimit ≤ c.toLocal ∧ out = txOut rule c.keys.toLocalOutput c.toLocal) ∨
      (c.dustLimit ≤ c.toRemote ∧ out = txOut rule c.keys.toRemote.output c.toRemote) ∨
      (∃ e ∈ c.entries, c.trimmed e = false ∧ out = txOut rule (e.tree c.keys) e.amount) ∨
      out = anchorOut c.anchorValue := by
  rw [mem_outputs]
  simp only [candidates, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton,
    Bool.not_eq_true']
  constructor
  · rintro ⟨cand, (((h | h) | ⟨p, ⟨hp, ht⟩, rfl⟩) | rfl), rfl⟩
    · split at h
      · rename_i hd
        simp only [List.mem_singleton] at h
        subst h
        exact .inl ⟨hd, rfl⟩
      · simp at h
    · split at h
      · rename_i hd
        simp only [List.mem_singleton] at h
        subst h
        exact .inr (.inl ⟨hd, rfl⟩)
      · simp at h
    · exact .inr (.inr (.inl ⟨p.1, (List.mem_zipIdx hp).2.2 ▸ List.getElem_mem _, ht, rfl⟩))
    · exact .inr (.inr (.inr rfl))
  · rintro (⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨e, he, ht, rfl⟩ | rfl)
    · exact ⟨⟨.toLocal, txOut rule c.keys.toLocalOutput c.toLocal, 0⟩,
        .inl (.inl (.inl (by simp [hd]))), rfl⟩
    · exact ⟨⟨.toRemote, txOut rule c.keys.toRemote.output c.toRemote, 0⟩,
        .inl (.inl (.inr (by simp [hd]))), rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨_, .inl (.inr ⟨(c.entries[i], i), ⟨List.mem_zipIdx_iff_getElem?.mpr (by simp), ht⟩,
        rfl⟩), rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩

/-- What an output of a commitment is, is what the transaction pays: the
transaction output of a candidate is its kind's, with its amount and its
tree. -/
theorem kindOf_txOut {cand : Candidate} {kind : Kind} (hc : cand ∈ c.candidates rule)
    (hk : c.kindOf cand.role = some kind) : kind.txOut rule = cand.out := by
  simp only [candidates, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton] at hc
  rcases hc with ((h | h) | ⟨p, ⟨hp, -⟩, rfl⟩) | rfl
  · split at h
    · simp only [List.mem_singleton] at h
      subst h
      simp only [kindOf, Option.some.injEq] at hk
      subst hk
      rfl
    · simp at h
  · split at h
    · simp only [List.mem_singleton] at h
      subst h
      simp only [kindOf, Option.some.injEq] at hk
      subst hk
      rfl
    · simp at h
  · have hget : c.entries[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.mp hp
    simp only [kindOf, hget, Option.map_some, Option.some.injEq] at hk
    subst hk
    rfl
  · simp only [kindOf, Option.some.injEq] at hk
    subst hk
    rfl

/-- **Each channel output a commitment creates is an output of its
transaction**: at the index its outpoint names, the transaction pays the
output's amount to the output's tree, or is the anchor. -/
theorem slots_backed {txid : Hash256} {slot : Slot} (h : slot ∈ c.slots rule txid) :
    ∃ i, slot.outpoint = ⟨txid, UInt32.ofNat i⟩ ∧
      (c.outputs rule)[i]? = some (slot.kind.txOut rule) := by
  simp only [slots, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, kind, hk, rfl⟩ := h
  have hget : (c.ordered rule)[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.mp hp
  have hmem : p.1 ∈ c.candidates rule :=
    (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_getElem? hget)
  refine ⟨p.2, rfl, ?_⟩
  simp only [outputs, List.getElem?_map, hget, Option.map_some, kindOf_txOut rule c hmem hk]

/-- The amount of a channel output is the amount of its transaction
output. -/
theorem _root_.PqChain.Flow.Kind.txOut_value (rule : Rule) (kind : Kind) :
    (kind.txOut rule).value = kind.value := by
  cases kind <;> rfl

/-- The channel outputs a commitment creates hold no more than its
transaction's outputs. -/
theorem total_slots_le (txid : Hash256) : Flow.total (c.slots rule txid) ≤ outSum (c.outputs rule) := by
  have hle := sum_filterMap_le (c.ordered rule).zipIdx
    (fun p => (c.kindOf p.1.role).map fun kind => (⟨⟨txid, UInt32.ofNat p.2⟩, kind⟩ : Slot))
    Slot.value (fun p => p.1.out.value.toNat) (by
      intro p hp slot hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨kind, hk, rfl⟩ := hs
      have hget : (c.ordered rule)[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.mp hp
      have hmem : p.1 ∈ c.candidates rule :=
        (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_getElem? hget)
      simp only [Slot.value, ← kindOf_txOut rule c hmem hk, Kind.txOut_value, Nat.le_refl])
  have hsum : ((c.ordered rule).zipIdx.map fun p => p.1.out.value.toNat).sum =
      outSum (c.outputs rule) := by
    have := sum_zipIdx_filter (c.ordered rule) (fun _ => true) (fun x => x.out.value.toNat) 0
    simp only [List.filter_true] at this
    simp only [outputs, outSum, List.map_map]
    exact this
  rw [← hsum]
  exact hle

end PqChain.Tx.Commitment
