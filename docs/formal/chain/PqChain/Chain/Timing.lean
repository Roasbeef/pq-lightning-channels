import PqChain.Chain.Block
import PqChain.Props.Delay
import PqChain.Props.Htlc
import PqChain.Tx.Channel

/-!
  # When the channel's transactions can confirm

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The spend theorems of `PqChain.Props` say what an accepted spend contains:
  a spend of `to_local` without the revocation key's signature has an input
  sequence of at least `to_self_delay` (`toLocal_delay_blocks`), and a
  timeout spend of a received HTLC has a lock time of at least
  `cltv_expiry` (`receivedHtlc_expiry`). Those are statements about the
  spending transaction's fields, as the script checks them. This module
  adds the chain: the consensus rules that keep such a transaction out of
  a block until the lock has passed (BIP68 for the sequence, `IsFinalTx`
  for the lock time), and the soft fork that runs the base-layer rule in
  the block.

  ## The results

  | Theorem | What it says | Hypotheses |
  |---|---|---|
  | `toLocal_confirms_after_delay` | A confirmed spend of a `to_local` coin without the revocation key's signature is at least `to_self_delay` blocks above the coin | the block connects under the soft fork, binding, `Active`, a delay below `2 ^ 16`, CSV active |
  | `secondLevel_confirms_after_delay` | The same for a second-level output | the same |
  | `revocation_first` | If the revocation spend is broadcast at `t` and miners include it within `d` blocks, with `t + d` below the coin's height plus `to_self_delay`, then the coin is spent by a spend carrying the revocation key's signature, at a height at most `t + d`, and by no other spend, so the owner's delayed sweep never confirms on that chain | a valid chain under the soft fork, `Fresh`, `IncludedWithin`, `ToLocalAt`, binding, `Active`, a delay below `2 ^ 16`, CSV active from the coin's height |
  | `receivedHtlc_timeout_after_expiry` | A confirmed spend of a received HTLC coin carrying neither the owner's HTLC signature nor the revocation key's is in a block above `cltv_expiry` | the block connects under the soft fork, binding, `Active`, a height `cltv_expiry` |
  | `receivedPtlc_timeout_after_expiry` | The same for a received PTLC | the same |
  | `htlcTimeoutTx_after_expiry` | A confirmed HTLC-timeout or PTLC-timeout transaction (HT4) is in a block above `cltv_expiry` | the block connects, the builder returned the transaction, a nonzero height `cltv_expiry` |
  | `htlcSuccessTx_final` | An HTLC-success or PTLC-success transaction meets the finality rule at every height and time: its lock time is 0 | the builder returned the transaction |
  | `funding_spent_once` | If the transaction the run published to spend the funding output is on the chain, no other transaction of the chain spends it | a valid chain, `Fresh`, the run's transaction on the chain |

  ## The named hypotheses

  Every assumption about confirmation is a hypothesis with a name, and
  none is proved.

  * `IncludedWithin blocks tx o t d`: **miner inclusion.** A transaction
    that spends `o`, broadcast when the chain's next block has height `t`,
    is in a block at height at most `t + d`, or some conflicting
    transaction that spends `o` is. This is what "the remote node
    broadcasts in time and the fee is enough" means here. Nothing in the
    consensus model makes it true: miners choose what to include.
  * `ToLocalAt rule params blocks o k h₀`: every spend of outpoint `o` on
    the chain reads a `to_local` coin of the keys `k` that consensus
    recorded at height `h₀`. This is "the commitment confirmed at `h₀`",
    stated as what the spends read. That the coin a spend reads is the one
    the commitment created is not derived here from the commitment's place
    in the chain.
  * `Fresh params blocks`: btclean's freshness hypotheses
    (`NoTxidCollision` and the others; see `PqChain.Chain.Block`).

  The tree's binding hypothesis and `Active` are those of every spend
  theorem of `PqChain.Props`.

  ## What is not here

  Knowledge and unforgeability. `revocation_first` says the coin is taken
  by a spend that carries the revocation key's signature; it does not say
  who made that signature, and a spend made by the owner with a stolen or
  forged revocation signature would satisfy it too. Reorganisations: the
  chain is one valid chain, and a theorem about it says nothing about a
  chain with more work that replaces part of it. Time locks measured in
  seconds: every lock here is in blocks, as `to_self_delay` and
  `cltv_expiry` are, though `BlockConnects.lockTime_lt` is stated for
  height locks and the commitment's own lock time, a time lock below every
  real median time past, is checked by the chain of
  `PqChain.Chain.Life`.
-/

namespace PqChain.Chain

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow BtcLean.Script BtcLean.Script.Pq
open LeanScript LeanScript.Pq PqChain.Script PqChain.Props PqChain.Tx

/-! ## Sequence bits -/

/-- A sequence whose bit 31 is clear has the disable flag clear. -/
theorem disable_eq_zero {seq : UInt32} (h : seq.toNat.testBit 31 = false) :
    seq &&& sequenceLockTimeDisableFlag = 0 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i = 31
  · subst hi
    simp [h]
  · have : (sequenceLockTimeDisableFlag.toNat).testBit i = false := by
      change (2 ^ 31 : Nat).testBit i = false
      rw [Nat.testBit_two_pow]
      simp [Ne.symm hi]
    simp [this]

/-- A sequence whose bits under the mask `0x40ffff` are a height, as
`OP_CHECKSEQUENCEVERIFY` reads them, has the type flag clear, and those
bits are its BIP68 lock value. -/
theorem type_eq_zero_and_value {seq : UInt32} (h : seq.toNat &&& 0x40ffff < 0x400000) :
    seq &&& sequenceLockTimeTypeFlag = 0 ∧
      relativeLockValue seq = seq.toNat &&& 0x40ffff := by
  have h22 : seq.toNat.testBit 22 = false := by
    by_contra hb
    have hb : seq.toNat.testBit 22 = true := by simpa using hb
    have : (seq.toNat &&& 0x40ffff).testBit 22 = true := by
      rw [Nat.testBit_and, hb]
      decide
    have := Nat.ge_two_pow_of_testBit this
    omega
  constructor
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 22
    · subst hi
      simp [h22]
    · have : (sequenceLockTimeTypeFlag.toNat).testBit i = false := by
        change (2 ^ 22 : Nat).testBit i = false
        rw [Nat.testBit_two_pow]
        simp [Ne.symm hi]
      simp [this]
  · unfold relativeLockValue
    rw [UInt32.toNat_and]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and]
    change (seq.toNat.testBit i && (0xffff : Nat).testBit i) =
      (seq.toNat.testBit i && (0x40ffff : Nat).testBit i)
    by_cases hi : i < 23
    · by_cases h22' : i = 22
      · subst h22'
        simp [h22]
      · have : (0xffff : Nat).testBit i = (0x40ffff : Nat).testBit i := by
          interval_cases i <;> first | rfl | exact absurd rfl h22'
        rw [this]
    · have h1 : (0xffff : Nat).testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by omega)
          (show 16 ≤ i by omega)))
      have h2 : (0x40ffff : Nat).testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by omega)
          (show 23 ≤ i by omega)))
      rw [h1, h2]

/-! ## The relative lock on chain -/

section OneBlock

variable {rule : Rule} {flags : Flags} {pow : PowParams} {params : ChainParams} {s : ChainState}
  {b : Block} {spent : List (List BtcLean.Coin)}

/-- **A relative lock in blocks, on chain.** In a block that connects, at
a height where `OP_CHECKSEQUENCEVERIFY` is active, an input whose spend
satisfies `SequenceMet` for a lock `n` below `2 ^ 16`, as every delay
leaf's spend does, spends a coin at least `n` blocks below the block. -/
theorem BlockConnects.sequenceMet_height (h : BlockConnects pow params s b)
    (hspent : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spent) {i : Nat}
    (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) (hs : i < spent.length)
    {j : Nat} (hj : j < spent[i].length)
    (hcsv : params.scriptFlags.checkSequenceVerifyHeight ≤ s.height) {n : Nat}
    (hn : n < 2 ^ 16) (hmet : SequenceMet ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩ n) :
    spent[i][j].provenance.height + n ≤ s.height := by
  obtain ⟨input, hinput, hversion, h31, hmask, hle⟩ := hmet.blocks hn
  obtain ⟨_, hlen⟩ := spent_length hspent hi hcb
  have hj' : j < b.txs.val[i].body.inputs.val.length := hlen ▸ hj
  have hin : b.txs.val[i].body.inputs.val[j] = input := by
    change b.txs.val[i].body.inputs.val[j]? = some input at hinput
    rw [List.getElem?_eq_getElem hj'] at hinput
    exact Option.some.inj hinput
  subst hin
  obtain ⟨htype, hvalue⟩ := type_eq_zero_and_value hmask
  have hv : 2 ≤ b.txs.val[i].body.version.toNat := by
    have := UInt32.le_iff_toNat_le.mp hversion
    simpa using this
  obtain ⟨_, _, hlock⟩ := BlockConnects.relativeLock h hspent hi hcb hj' hcsv hv (disable_eq_zero h31) htype
  rw [hvalue] at hlock
  omega

/-- The coin of input `j` of a transaction, spending a tree's output, is
accepted for the tree's root. -/
theorem accepts_tree (h : PqBlockConnects rule flags pow params s b)
    (hspent : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spent) {i : Nat}
    (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) (hs : i < spent.length)
    {j : Nat} (hj : j < spent[i].length) {d : Output} {value : UInt64}
    (hout : spent[i][j].output = Tx.txOut rule d value) :
    Accepts rule flags ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩ (b.txs.val[i].inputWitness j)
      d :=
  h.accepts hspent hi hcb hs hj (d.root_length rule) (by rw [hout]; rfl)

/-- **The delay of `to_local`, on chain.** In a block that connects under
the soft fork, at a height where `OP_CHECKSEQUENCEVERIFY` is active, a
spend of a `to_local` coin that does not carry the revocation key's
signature is at least `to_self_delay` blocks above the coin.

Hypotheses: the tree's binding hypothesis, `Active`, and a delay below
`2 ^ 16`, the two bytes rule CT6 gives it. -/
theorem toLocal_confirms_after_delay (h : PqBlockConnects rule flags pow params s b)
    (hspent : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spent) {i : Nat}
    (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) (hs : i < spent.length)
    {j : Nat} (hj : j < spent[i].length) {k : CommitKeys} {value : UInt64}
    (hout : spent[i][j].output = Tx.txOut rule k.toLocalOutput value)
    (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (hdelay : k.toSelfDelay.1 < 2 ^ 16)
    (hcsv : params.scriptFlags.checkSequenceVerifyHeight ≤ s.height)
    (hrev : ¬ Carries rule ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩ k.toLocalOutput
      (b.txs.val[i].inputWitness j) k.revocation.1) :
    spent[i][j].provenance.height + k.toSelfDelay.1 ≤ s.height := by
  have hacc := accepts_tree h hspent hi hcb hs hj hout
  obtain ⟨-, -, hmet⟩ := toLocal_delay hbind hact hacc hrev
  exact BlockConnects.sequenceMet_height h.core hspent hi hcb hs hj hcsv hdelay hmet

/-- **The delay of a second-level output, on chain.** The output of an
HTLC-timeout, HTLC-success, PTLC-timeout or PTLC-success transaction is the
`to_local` tree (HT5), so `toLocal_confirms_after_delay` holds for it. -/
theorem secondLevel_confirms_after_delay (h : PqBlockConnects rule flags pow params s b)
    (hspent : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spent) {i : Nat}
    (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) (hs : i < spent.length)
    {j : Nat} (hj : j < spent[i].length) {k : CommitKeys} {value : UInt64}
    (hout : spent[i][j].output = Tx.txOut rule k.secondLevel value)
    (hbind : k.secondLevel.Binding rule) (hact : Active rule flags)
    (hdelay : k.toSelfDelay.1 < 2 ^ 16)
    (hcsv : params.scriptFlags.checkSequenceVerifyHeight ≤ s.height)
    (hrev : ¬ Carries rule ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩ k.secondLevel
      (b.txs.val[i].inputWitness j) k.revocation.1) :
    spent[i][j].provenance.height + k.toSelfDelay.1 ≤ s.height :=
  toLocal_confirms_after_delay h hspent hi hcb hs hj hout hbind hact hdelay hcsv hrev

/-! ## The absolute lock on chain -/

/-- **An absolute lock in blocks, on chain.** In a block that connects, an
input whose spend satisfies `LockTimeMet` for a nonzero lock `n` below
500,000,000, a height, is in a block above `n`. -/
theorem BlockConnects.lockTimeMet_height (h : BlockConnects pow params s b) {i : Nat}
    (hi : i < b.txs.val.length) (hs : i < spent.length)
    {j : Nat} {n : Nat} (hn0 : n ≠ 0) (hn : n < 500000000)
    (hmet : LockTimeMet ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩ n) : n < s.height := by
  obtain ⟨input, hinput, hseq, hkind, hle⟩ := hmet
  dsimp only at hinput hkind hle
  have hlock : b.txs.val[i].body.lockTime.toNat < 500000000 := by omega
  have hmem : input ∈ b.txs.val[i].body.inputs.val := List.mem_of_getElem? hinput
  have hlt := BlockConnects.lockTime_lt h (List.getElem_mem hi) (by
      intro h0
      rw [h0] at hle
      simp at hle
      omega) hlock ⟨input, hmem, hseq⟩
  omega

/-- **The timeout of a received HTLC, on chain.** In a block that connects
under the soft fork, a spend of a received HTLC coin that carries neither
the owner's HTLC signature nor the revocation key's is the remote node's
timeout, and the block is above `cltv_expiry`.

Hypotheses: the tree's binding hypothesis, `Active`, and that
`cltv_expiry` is a height (below 500,000,000), as rule HT2's three-byte
`cltv_expiry` is. -/
theorem receivedHtlc_timeout_after_expiry (h : PqBlockConnects rule flags pow params s b)
    (hspent : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spent) {i : Nat}
    (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) (hs : i < spent.length)
    {j : Nat} (hj : j < spent[i].length) {k : CommitKeys} {hash : Hash256} {expiry : LockValue}
    {value : UInt64} (hout : spent[i][j].output = Tx.txOut rule (k.receivedHtlc hash expiry) value)
    (hbind : (k.receivedHtlc hash expiry).Binding rule) (hact : Active rule flags)
    (hheight : expiry.1 < 500000000)
    (howner : ¬ Carries rule ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩
      (k.receivedHtlc hash expiry) (b.txs.val[i].inputWitness j) k.localHtlc.1)
    (hrev : ¬ Carries rule ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩
      (k.receivedHtlc hash expiry) (b.txs.val[i].inputWitness j) k.revocation.1) :
    expiry.1 < s.height := by
  have hacc := accepts_tree h hspent hi hcb hs hj hout
  obtain ⟨hne, hmet, -⟩ := receivedHtlc_expiry hbind hact hacc howner hrev
  exact BlockConnects.lockTimeMet_height h.core hi hs hne hheight hmet

/-- **The timeout of a received PTLC, on chain**, as for an HTLC. -/
theorem receivedPtlc_timeout_after_expiry (h : PqBlockConnects rule flags pow params s b)
    (hspent : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spent) {i : Nat}
    (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) (hs : i < spent.length)
    {j : Nat} (hj : j < spent[i].length) {k : CommitKeys} {expiry : LockValue}
    {value : UInt64} (hout : spent[i][j].output = Tx.txOut rule (k.receivedPtlc expiry) value)
    (hbind : (k.receivedPtlc expiry).Binding rule) (hact : Active rule flags)
    (hheight : expiry.1 < 500000000)
    (howner : ¬ Carries rule ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩
      (k.receivedPtlc expiry) (b.txs.val[i].inputWitness j) k.localHtlc.1)
    (hrev : ¬ Carries rule ⟨spent[i].map BtcLean.Coin.output, j, b.txs.val[i]⟩
      (k.receivedPtlc expiry) (b.txs.val[i].inputWitness j) k.revocation.1) :
    expiry.1 < s.height := by
  have hacc := accepts_tree h hspent hi hcb hs hj hout
  obtain ⟨hne, hmet, -⟩ := receivedPtlc_expiry hbind hact hacc howner hrev
  exact BlockConnects.lockTimeMet_height h.core hi hs hne hheight hmet

/-- **The HTLC-timeout transaction, on chain** (HT4). An HTLC-timeout or
PTLC-timeout transaction the builder returns, for an offered entry with a
nonzero height `cltv_expiry`, is in a block above `cltv_expiry`: its lock
time is `cltv_expiry` and its one input's sequence is 0, so `IsFinalTx`
holds only there. The offered output's own leaves hold no lock; the lock is
this transaction's, which the remote node signs
(`TwoKey.lockTime_of_presigned`). -/
theorem htlcTimeoutTx_after_expiry (h : BlockConnects pow params s b) {k : CommitKeys}
    {e : Entry} {prevout : OutPoint} {hybrid : Bool} {material : Mat} {t : Tx}
    (hbuild : secondLevelTx rule k e prevout hybrid material = some t) (hoffered : e.offered = true)
    (hne : e.expiry.1 ≠ 0) (hheight : e.expiry.1 < 500000000) (ht : t ∈ b.txs.val) :
    e.expiry.1 < s.height := by
  obtain ⟨-, hlock, hinputs, -⟩ := secondLevelTx_fields hbuild
  simp only [hoffered, ↓reduceIte] at hlock
  have hval : t.body.lockTime.toNat = e.expiry.1 := by
    rw [hlock]
    simp
    omega
  have hlt := BlockConnects.lockTime_lt h ht (by
      intro h0
      rw [h0] at hval
      exact hne (by simpa using hval.symm)) (by rw [hval]; exact hheight)
    ⟨⟨prevout, InputPlan.emptyScript, 0⟩, by rw [hinputs]; exact List.mem_singleton_self _,
      by simp [sequenceFinal]⟩
  omega

/-- **The success transactions carry no lock** (HT4). An HTLC-success or
PTLC-success transaction the builder returns, for a received entry, has
lock time 0, so it meets the finality rule under every clock at every
height and time. Its input's sequence is 0, so BIP68 asks only that the
coin be at or below the block. -/
theorem htlcSuccessTx_final {k : CommitKeys} {e : Entry} {prevout : OutPoint} {hybrid : Bool}
    {material : Mat} {t : Tx} (hbuild : secondLevelTx rule k e prevout hybrid material = some t)
    (hreceived : e.offered = false) (clock : LockTimeClock) (ctx : TxContext) :
    t.body.LockTimeSatisfied clock ctx ∧ t.body.inputs.val.map (·.sequence) = [0] := by
  obtain ⟨-, hlock, hinputs, -⟩ := secondLevelTx_fields hbuild
  simp only [hreceived, Bool.false_eq_true, ↓reduceIte] at hlock
  refine ⟨Or.inl ?_, by simp [hinputs]⟩
  unfold TxBody.interpretedLockTime LockTime.ofUInt32
  simp [hlock, LockTime.Past]

end OneBlock

/-! ## Along a chain -/

section Chain

variable {rule : Rule} {flags : Flags} {pow : PowParams} {params : ChainParams}
  {genesis : Block} {blocks : List Block}

/-- Transaction `i` of block `n` of the list after the genesis block is
`tx`, and is not a coinbase. -/
def At (blocks : List Block) (n i : Nat) (tx : Tx) : Prop :=
  ∃ hn : n < blocks.length, ∃ hi : i < blocks[n].txs.val.length,
    blocks[n].txs.val[i] = tx ∧ ¬ tx.Coinbase

/-- **Miner inclusion within `d` blocks**, a hypothesis. A transaction `tx`
that spends `o`, broadcast when the next block has height `t`, is in a
block at height at most `t + d`, or some transaction that spends `o`, a
conflicting one, is. Block `n` of the list is at height `n + 1`. Nothing in
the consensus model makes this true: miners choose what to include, and
whether they include `tx` depends on its fee and the relay policy of
`PqChain.Chain.Policy`. -/
def IncludedWithin (blocks : List Block) (tx : Tx) (o : OutPoint) (t d : Nat) : Prop :=
  o ∈ tx.body.spends ∧
    ((∃ n i, At blocks n i tx ∧ n + 1 ≤ t + d) ∨
      ∃ n i tx', At blocks n i tx' ∧ o ∈ tx'.body.spends ∧ n + 1 ≤ t + d)

/-- Input `j` of transaction `i` of block `n` spends `o`, and Core's coin
lists for block `n` are `spent`. -/
def SpendsAt (params : ChainParams) (blocks : List Block) (spent : List (List BtcLean.Coin)) (n i j : Nat)
    (o : OutPoint) : Prop :=
  ∃ hn : n < blocks.length, ∃ hi : i < blocks[n].txs.val.length,
    ¬ blocks[n].txs.val[i].Coinbase ∧
    (before params blocks n).utxos.blockSpentCoinsCore? (before params blocks n).height
      blocks[n].txs.val = some spent ∧
    ∃ hj : j < blocks[n].txs.val[i].body.inputs.val.length,
      blocks[n].txs.val[i].body.inputs.val[j].prevout = o

/-- **The `to_local` coin at `o` has height `h₀`**, a hypothesis: every
spend of `o` on the chain reads a coin that pays the `to_local` tree of
the keys `k` and that consensus recorded at height `h₀`. This is "the
commitment confirmed at height `h₀`", stated as what the spends read. -/
def ToLocalAt (rule : Rule) (params : ChainParams) (blocks : List Block) (o : OutPoint)
    (k : CommitKeys) (h₀ : Nat) : Prop :=
  ∀ spent n i j, SpendsAt params blocks spent n i j o →
    ∀ (hs : i < spent.length) (hj : j < spent[i].length),
      spent[i][j].provenance.height = h₀ ∧ ∃ value, spent[i][j].output =
        Tx.txOut rule k.toLocalOutput value

/-- **A revocation spend confirms before the owner's delayed sweep.** On a
valid chain under the soft fork, let `o` be the outpoint of a `to_local`
coin that consensus recorded at height `h₀` (`ToLocalAt`). Let `R` be a
transaction that spends `o`, broadcast when the next block has height `t`,
and included within `d` blocks (`IncludedWithin`), with `t + d` below
`h₀ + to_self_delay`. Then:

* some transaction spends `o` in a block at height at most `t + d`, and
* every spend of `o` on the chain carries the revocation key's signature,

so the owner's delayed sweep, which carries none, never confirms on this
chain. The spend that takes `o` need not be `R`: another spend that carries
the revocation key's signature may take it first, which the theorem allows.

Hypotheses: `IncludedWithin`, `ToLocalAt` and `Fresh`, named above; the
tree's binding hypothesis, `Active`, a delay below `2 ^ 16`, and
`OP_CHECKSEQUENCEVERIFY` active from `h₀`. -/
theorem revocation_first (hchain : PqValidChain rule flags pow params (genesis :: blocks))
    (hfresh : Fresh params blocks) {o : OutPoint} {k : CommitKeys} {h₀ : Nat}
    (hcoin : ToLocalAt rule params blocks o k h₀) (hbind : k.toLocalOutput.Binding rule)
    (hact : Active rule flags) (hdelay : k.toSelfDelay.1 < 2 ^ 16)
    (hcsv : params.scriptFlags.checkSequenceVerifyHeight ≤ h₀)
    {R : Tx} {t d : Nat} (hinc : IncludedWithin blocks R o t d)
    (hwin : t + d < h₀ + k.toSelfDelay.1) :
    (∃ n i tx, At blocks n i tx ∧ o ∈ tx.body.spends ∧ n + 1 ≤ t + d) ∧
      ∀ spent n i j, SpendsAt params blocks spent n i j o →
        ∀ (hn : n < blocks.length) (hi : i < blocks[n].txs.val.length) (hs : i < spent.length),
          Carries rule ⟨spent[i].map BtcLean.Coin.output, j, blocks[n].txs.val[i]⟩ k.toLocalOutput
            (blocks[n].txs.val[i].inputWitness j) k.revocation.1 := by
  have hfirst : ∃ n i tx, At blocks n i tx ∧ o ∈ tx.body.spends ∧ n + 1 ≤ t + d := by
    obtain ⟨hR, ⟨n, i, hat, hle⟩ | hother⟩ := hinc
    · exact ⟨n, i, R, hat, hR, hle⟩
    · exact hother
  refine ⟨hfirst, ?_⟩
  obtain ⟨n₀, i₀, tx₀, ⟨hn₀, hi₀, htx₀, hcb₀⟩, ho₀, hle₀⟩ := hfirst
  subst htx₀
  intro spent n i j hspend _ _ hs
  obtain ⟨hn, hi, hcb, hspent, hj, hjo⟩ := hspend
  -- The spend at `(n, i)` is the first one, by consensus's no-double-spend.
  have hmem : o ∈ blocks[n].txs.val[i].body.spends := by
    simp only [TxBody.spends]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hj, hjo⟩
  obtain ⟨hnn, -⟩ :=
    ValidChain.spend_unique hchain.valid hfresh hn₀ hn hi₀ hi hcb₀ hcb ho₀ hmem
  obtain ⟨_, hlen⟩ := spent_length hspent hi hcb
  have hj' : j < spent[i].length := by omega
  obtain ⟨hheight, value, hout⟩ := hcoin spent n i j ⟨hn, hi, hcb, hspent, hj, hjo⟩ hs hj'
  have hH := height_before params (blocks := blocks) (n := n) hn.le
  have hH' : ((ChainState.genesis params).successors (blocks.take n)).height = n + 1 := hH
  have hcoinle := coin_height_le (heightsBelow_before params blocks n) hspent hi hcb hs hj'
  by_contra hrev
  have hconn := hchain.2.getElem n hn
  have hdelayed := toLocal_confirms_after_delay hconn hspent hi hcb hs hj' hout hbind hact hdelay
    (hcsv.trans (hheight ▸ hcoinle)) hrev
  omega

/-- **A conflicting transaction is excluded.** On a valid chain, under the
freshness hypotheses, if the transaction a run publishes to spend an
outpoint `o` (the funding output, spent by a commitment or the closing
transaction) is transaction `i` of block `n`, then any transaction of the
chain that spends `o` is that same transaction at that same place. A
double spend of the funding output, made outside the run, is not on the
chain. -/
theorem funding_spent_once (hchain : ValidChain pow params (genesis :: blocks))
    (hfresh : Fresh params blocks) {o : OutPoint} {n i n' i' : Nat} {tx tx' : Tx}
    (hat : At blocks n i tx) (ho : o ∈ tx.body.spends) (hat' : At blocks n' i' tx')
    (ho' : o ∈ tx'.body.spends) : n' = n ∧ i' = i ∧ tx' = tx := by
  obtain ⟨hn, hi, rfl, hcb⟩ := hat
  obtain ⟨hn', hi', rfl, hcb'⟩ := hat'
  obtain ⟨rfl, rfl⟩ := ValidChain.spend_unique hchain hfresh hn hn' hi hi' hcb hcb' ho ho'
  exact ⟨rfl, rfl, rfl⟩

end Chain

end PqChain.Chain
