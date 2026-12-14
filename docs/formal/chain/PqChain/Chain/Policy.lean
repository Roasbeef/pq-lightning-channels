import PqChain.Tx.Tests

/-!
  # Fees and the relay rules of version 3 transactions

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  This module is a policy layer, kept apart from the consensus layer of
  `PqChain.Chain.Block` because none of it is consensus. A block may hold a
  transaction that breaks every rule below, and a node that relays
  transactions under other rules is not out of consensus. What the rules
  decide is whether a node of the network will pass a transaction on before
  it is in a block, which is what a fee bump needs.

  ## What is modelled

  The fee of a transaction is what the outputs it spends hold less what it
  pays out. Rules 3 to 6 of BIP 431 (Topologically Restricted Until
  Confirmation, `nVersion=3`), as its text reads in the bitcoin/bips
  repository at commit `c1adae92e056679a24d0849d46a9909e5f3cbf93`, read for
  this module on 2026-12-14:

  * rule 3: an unconfirmed version 3 transaction has at most one
    unconfirmed ancestor and at most one unconfirmed descendant;
  * rule 4: a version 3 transaction is at most 10,000 virtual bytes,
    sigop-adjusted;
  * rule 5: a version 3 transaction with an unconfirmed version 3 ancestor
    is at most 1,000 virtual bytes, sigop-adjusted;
  * rule 6: a version 3 transaction may pay less than the minimum relay
    fee rate on its own when the package it is relayed in meets it.

  `TrucPackage` is a parent and its one child under those rules, and
  `TrucPackage.childPays` says what rule 6 asks of a zero-fee parent such
  as the commitment transaction (CT1, FC3).

  Rules 1 and 2 (replaceability, and that every unconfirmed ancestor and
  descendant of a version 3 transaction is version 3) are in the package's
  shape: both transactions are version 3. Sibling eviction, replacement
  and the ephemeral dust rule that BIP 433's pay-to-anchor output relies on
  are not modelled. The sizes are not sigop-adjusted: a signature
  operation of the proposed output type has no cost in btclean's model
  (its `Script/Pq/README.md` says there is no signature-operation count
  for the type), so the adjustment has nothing to read.

  ## The known problem

  `stateless_input_over_child_limit` is rule FC4's problem as a theorem: by
  the method of appendix A, a transaction with one input whose witness
  holds a stateless SHRINCS signature, 5,777 bytes, is over the 1,000
  virtual byte limit on the child of a version 3 transaction, whatever its
  other inputs and outputs. The signature alone is 1,444 virtual bytes,
  rounded down. The `#guard`s at the end check the same on the fee-paying
  children the builders return for the toy channel, under btclean's
  serialization: the stateful and ECC children meet every limit of a
  package with the commitment, and the stateless child, which the
  base-layer rule accepts, does not.
-/

namespace PqChain.Chain.Policy

open BtcLean PqChain.Script PqChain.Tx

/-! ## The limits -/

/-- The version a transaction signals TRUC with (BIP 431). -/
def trucVersion : UInt32 := 3

/-- BIP 431 rule 4: a version 3 transaction is at most 10,000 virtual
bytes. -/
def trucMaxVsize : Nat := 10000

/-- BIP 431 rule 5: a version 3 transaction with an unconfirmed version 3
ancestor is at most 1,000 virtual bytes. -/
def trucChildMaxVsize : Nat := 1000

/-! ## Fees -/

/-- The amounts of some outputs, added up. -/
def valueOf (outs : List TxOut) : Nat := (outs.map (·.value.toNat)).sum

/-- **The fee of a transaction**: what the outputs it spends hold, less
what it pays out. It is a natural number, so a transaction that pays out
more than it spends has fee 0 here; consensus refuses such a transaction
(`Tx.InputsValid.values_cover`). -/
def fee (spent : List TxOut) (tx : Tx) : Nat := valueOf spent - valueOf tx.body.outputs.val

/-! ## Version 3 relay -/

/-- **A version 3 transaction on its own** (BIP 431, rule 4): version 3,
and at most 10,000 virtual bytes. -/
def TrucAlone (tx : Tx) : Prop := tx.body.version = trucVersion ∧ vsize tx ≤ trucMaxVsize

instance (tx : Tx) : Decidable (TrucAlone tx) := by
  unfold TrucAlone
  infer_instance

/-- Whether an input spends an output of a transaction. -/
def spendsOutputOf (parent : Tx) (input : TxIn) : Bool := input.prevout.txid == parent.txid

/-- **A parent and its child, relayed as one version 3 package** (BIP 431,
rules 2 to 6), with a minimum fee rate in satoshis per virtual byte.
`confirmed` says which outpoints are in the chain already: every input of
the parent, and every input of the child that is not the parent's, must be
confirmed, so that each transaction has the other as its only unconfirmed
relative (rule 3). The two pay at least the minimum rate together, and
either may pay less on its own (rule 6). -/
structure TrucPackage (minFeeRate : Nat) (confirmed : OutPoint → Bool)
    (parentSpent childSpent : List TxOut) (parent child : Tx) : Prop where
  /-- The parent is a version 3 transaction within rule 4. -/
  parentTruc : TrucAlone parent
  /-- The child is a version 3 transaction within rule 4. -/
  childTruc : TrucAlone child
  /-- The child is within rule 5. -/
  childSize : vsize child ≤ trucChildMaxVsize
  /-- The child spends an output of the parent. -/
  spends : ∃ input ∈ child.body.inputs.val, spendsOutputOf parent input = true
  /-- The parent has no unconfirmed parent (rule 3). -/
  parentConfirmed : ∀ input ∈ parent.body.inputs.val, confirmed input.prevout = true
  /-- The child has no unconfirmed parent but this one (rule 3). -/
  childConfirmed : ∀ input ∈ child.body.inputs.val,
    spendsOutputOf parent input = true ∨ confirmed input.prevout = true
  /-- The package pays at least the minimum rate (rule 6). -/
  feeRate : minFeeRate * (vsize parent + vsize child) ≤ fee parentSpent parent + fee childSpent child

instance (minFeeRate : Nat) (confirmed : OutPoint → Bool) (parentSpent childSpent : List TxOut)
    (parent child : Tx) :
    Decidable (TrucPackage minFeeRate confirmed parentSpent childSpent parent child) :=
  decidable_of_iff (TrucAlone parent ∧ TrucAlone child ∧ vsize child ≤ trucChildMaxVsize ∧
      (∃ input ∈ child.body.inputs.val, spendsOutputOf parent input = true) ∧
      (∀ input ∈ parent.body.inputs.val, confirmed input.prevout = true) ∧
      (∀ input ∈ child.body.inputs.val,
        spendsOutputOf parent input = true ∨ confirmed input.prevout = true) ∧
      minFeeRate * (vsize parent + vsize child) ≤ fee parentSpent parent + fee childSpent child)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
      fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- **A zero-fee parent is paid for by its child** (rule 6): in a package
whose parent pays no fee, as the commitment transaction does (CT1), the
child alone pays the minimum rate on both transactions' sizes. -/
theorem TrucPackage.childPays {minFeeRate : Nat} {confirmed : OutPoint → Bool}
    {parentSpent childSpent : List TxOut} {parent child : Tx}
    (h : TrucPackage minFeeRate confirmed parentSpent childSpent parent child)
    (hzero : fee parentSpent parent = 0) :
    minFeeRate * (vsize parent + vsize child) ≤ fee childSpent child := by
  have := h.feeRate
  omega

/-- A package's child is at most 1,000 virtual bytes, so a transaction over
that is never the child of a version 3 package. -/
theorem not_trucPackage_of_child_over {minFeeRate : Nat} {confirmed : OutPoint → Bool}
    {parentSpent childSpent : List TxOut} {parent child : Tx}
    (hover : trucChildMaxVsize < vsize child) :
    ¬ TrucPackage minFeeRate confirmed parentSpent childSpent parent child :=
  fun h => absurd h.childSize (Nat.not_le.mpr hover)

/-! ## The stateless SHRINCS input -/

/-- **A stateless SHRINCS signature is over the child limit on its own.**
5,777 bytes of witness are 1,444 virtual bytes rounded down, and more
than 1,000. -/
theorem shrincsStateless_vbytes : shrincsStateless / 4 = 1444 ∧
    trucChildMaxVsize < shrincsStateless / 4 := by
  decide

/-- **No version 3 child can carry a stateless SHRINCS signature** (rule
FC4, open point 14). By the method of appendix A, a transaction with an
input whose witness is at least a stateless SHRINCS signature, 5,777
bytes, is over 1,000 virtual bytes, whatever its other inputs and
outputs. So no wallet input signed that way can be in the fee-paying child
of a version 3 commitment, and a node that can sign only statelessly
cannot bump its commitment by a child. -/
theorem stateless_input_over_child_limit (witnesses outputs : List Nat)
    (h : ∃ w ∈ witnesses, shrincsStateless ≤ w) :
    trucChildMaxVsize < txVsize witnesses outputs := by
  obtain ⟨w, hw, hle⟩ := h
  have hsum : w ≤ witnesses.sum := List.le_sum_of_mem hw
  have hlen : 1 ≤ witnesses.length := List.length_pos_of_mem hw
  have hs : shrincsStateless = 5777 := rfl
  unfold txVsize trucChildMaxVsize
  omega

/-! ## The channel's transactions, on the toy channel -/

namespace Toy

open PqChain.Tx.Tests

/-- Every outpoint taken as confirmed: the wallet coins and the funding
output are in the chain. -/
def allConfirmed : OutPoint → Bool := fun _ => true

/-- The commitment transaction with the toy channel's five entries, and the
outputs it spends. -/
def commitment (s : Setup) : Option (Tx × List TxOut) :=
  (s.commitTx Setup.entries).map fun t => (t, [s.fundingOutput])

/-- The commitment and its fee-paying child as a version 3 package, at a
minimum rate of 1 satoshi per virtual byte. -/
def bumpPackage (s : Setup) (rate : Nat) : Bool :=
  match s.commitTx Setup.entries, s.child with
  | some c, some (child, spent) => decide (TrucPackage rate allConfirmed [s.fundingOutput] spent c child)
  | _, _ => false

/-- The size of the fee-paying child. -/
def childVsize (s : Setup) : Option Nat := s.child.map fun r => vsize r.1

/-- The size of the commitment transaction with the toy channel's entries. -/
def commitVsize (s : Setup) : Option Nat := (s.commitTx Setup.entries).map vsize

/-- The size of the second-level transaction of the entry at an index. -/
def secondVsize (s : Setup) (i : Nat) : Option Nat := (s.second i).map fun r => vsize r.1

/-- Whether a transaction is version 3 within rule 4. -/
def alone (r : Option Tx) : Bool := match r with
  | some t => decide (TrucAlone t)
  | none => false

-- The commitment, with seven outputs, is version 3 and within rule 4
-- through every kind of leaf.
#guard alone (eccSetup.commitTx Setup.entries) && alone (statefulSetup.commitTx Setup.entries) &&
  alone (statelessSetup.commitTx Setup.entries)

-- Its sizes, under btclean's serialization.
#guard commitVsize eccSetup == some 382
#guard commitVsize statefulSetup == some 836
#guard commitVsize statelessSetup == some 3298

-- The fee-paying child: within rule 5 through ECC leaves and with a
-- stateful signature, over it with a stateless one.
#guard childVsize eccSetup == some 195
#guard childVsize statefulSetup == some 346
#guard childVsize statelessSetup == some 1653

-- The base-layer rule accepts all three children (`Setup.allAccepted`
-- checks them), and only the first two make a version 3 package with the
-- commitment. The commitment pays no fee here beyond its trimmed entry, so
-- the child pays for both, which at 1 satoshi per virtual byte the toy
-- child's 59,000 satoshis of fee covers.
#guard bumpPackage eccSetup 1 && bumpPackage statefulSetup 1
#guard !bumpPackage statelessSetup 1

-- Every second-level transaction is version 3 within rule 4. As the child of
-- an unconfirmed commitment it would be a second child beside the anchor's,
-- which rule 3 refuses, and through stateless leaves it is over rule 5 as
-- well.
#guard [0, 1, 2, 3].all fun i =>
  alone ((eccSetup.second i).map (·.1)) && alone ((statefulSetup.second i).map (·.1)) &&
    alone ((statelessSetup.second i).map (·.1))
#guard (List.range 4).all fun i =>
  ((statelessSetup.second i).map fun r => decide (trucChildMaxVsize < vsize r.1)) == some true

end Toy

end PqChain.Chain.Policy
