import PqChain.Props.Basic
import BtcLean.Consensus.ChainFreshOutpoints
import BtcLean.Consensus.ConnectBlockFast

/-!
  # The channel's transactions in blocks

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  btclean's `BlockConnects pow params s b` is every rule Bitcoin Core v28.0
  enforces when it connects block `b` onto the chain state `s`, and
  `ValidChain` folds it over a chain from genesis. That rule does not run
  the base-layer rule of `BtcLean.Script.Pq`: an output of the new type has
  a witness version from 2 to 16, which Core's consensus leaves
  unencumbered. The proposal is a soft fork on top of it, and this module
  states the soft fork at the block level.

  * `PqInputs rule flags coins tx`: every input of `tx` that spends a coin
    whose script is a base-layer program (rule BL1: the version opcode of
    the rule's witness version and a 32-byte push) passes `verifyOutput`,
    with the spent outputs and the witness the consensus rule reads.
  * `PqBlockConnects`: `BlockConnects`, and `PqInputs` for every
    transaction of the block that is not a coinbase, over the same coin
    lists Core's running view gives, `UtxoSet.blockSpentCoinsCore?`.
  * `PqValidChain`: the fold from genesis, as `ValidChain` is.

  `pqConnectBlockVerdict` is the checker: btclean's `connectBlockVerdict`,
  which the fast variant of `ConnectBlockFast.lean` replaces when compiled,
  and then the base-layer rule, reported as `"pq-scripts"`.
  `pqConnectBlockVerdict_eq_ok_iff` and `checkPqValidChain_iff` tie the
  checkers to the statements.

  The soft fork runs under one set of script flags, `flags`, at every
  height. btclean derives Core's flags from the height; a base-layer rule
  deployed with its own activation would be stated with its own schedule,
  which the proposal does not give. The timing theorems need only that the
  two lock-time opcodes are on (`Active`).

  ## What a block that connects says about its transactions

  The facts the timing theorems of `PqChain.Chain.Timing` use, each read
  from one conjunct of `BlockConnects` or from the soft fork:

  * `PqBlockConnects.accepts`: an input that spends a base-layer output is
    accepted by the base-layer rule for its root (the soft fork).
  * `BlockConnects.relativeLock`: an input whose sequence carries a
    relative lock in blocks spends a coin at least that many blocks below
    the block (BIP68, the `sequenceLocks` conjunct).
  * `BlockConnects.lockTime_lt`: a transaction with a nonzero height lock
    and an input whose sequence is not final is in a block above its lock
    time (`IsFinalTx`, the `finality` conjunct).
  * `ValidChain.spend_unique`: on a valid chain, no outpoint is spent by
    two transactions, under btclean's named freshness hypotheses (the
    `inputs` conjunct and `ValidChain.spentStaysSpent`).

  The heights are btclean's: block `n` of the list after the genesis block
  is connected at height `n + 1`, and a coin's height is
  `coin.provenance.height`, the height Core records when the coin is
  created and BIP68 measures from.
-/

namespace PqChain.Chain

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow BtcLean.Script BtcLean.Script.Pq

/-! ## The soft fork -/

/-- The 32-byte program of a base-layer output script, if the script is one
(rule BL1): the version opcode of the rule's witness version, a 32-byte
push, and the program. -/
def program? (rule : Rule) (spk : List UInt8) : Option (List UInt8) :=
  let root := spk.drop 2
  if root.length = 32 ∧ spk = Pq.scriptPubKey rule root then some root else none

/-- The program of the output script of a root is the root. -/
theorem program?_scriptPubKey (rule : Rule) {root : List UInt8} (h : root.length = 32) :
    program? rule (Pq.scriptPubKey rule root) = some root := by
  simp [program?, Pq.scriptPubKey, h]

/-- **The base-layer rule on one transaction**: every input that spends a
coin whose script is a base-layer program is accepted by `verifyOutput`
for that program, with the outputs the transaction spends, the input's
index and the transaction, which is the spend context of btclean's script
check. -/
def PqInputs (rule : Rule) (flags : Flags) (coins : List Coin) (tx : Tx) : Prop :=
  ∀ j (hj : j < coins.length), ∀ root ∈ program? rule coins[j].output.scriptPubKey.code.val,
    verifyOutput rule flags ⟨coins.map Coin.output, j, tx⟩ (tx.inputWitness j) root = .ok ()

instance (rule : Rule) (flags : Flags) (coins : List Coin) (tx : Tx) :
    Decidable (PqInputs rule flags coins tx) := by
  unfold PqInputs
  infer_instance

/-- The base-layer rule on every transaction of a block that is not a
coinbase, with the coin lists of Core's running view. `False` when those
lists do not exist, in which case the block does not connect anyway. -/
def PqBlock (rule : Rule) (flags : Flags) (s : ChainState) (b : Block) : Prop :=
  match s.utxos.blockSpentCoinsCore? s.height b.txs.val with
  | some spent => ∀ entry ∈ spent.zip b.txs.val, ¬ entry.2.Coinbase →
      PqInputs rule flags entry.1 entry.2
  | none => False

instance (rule : Rule) (flags : Flags) (s : ChainState) (b : Block) :
    Decidable (PqBlock rule flags s b) := by
  unfold PqBlock
  split <;> infer_instance

/-- **A block connects under the soft fork**: every rule of Bitcoin Core
v28.0 (`BlockConnects`), and the base-layer rule on every input that spends
a base-layer output. -/
structure PqBlockConnects (rule : Rule) (flags : Flags) (pow : PowParams) (params : ChainParams)
    (s : ChainState) (b : Block) : Prop where
  /-- Core's rules. -/
  core : BlockConnects pow params s b
  /-- The base-layer rule. -/
  pq : PqBlock rule flags s b

/-- Every block of a list connects under the soft fork onto the state the
blocks before it produce. -/
def PqBlocksConnect (rule : Rule) (flags : Flags) (pow : PowParams) (params : ChainParams) :
    ChainState → List Block → Prop
  | _, [] => True
  | s, b :: blocks =>
    PqBlockConnects rule flags pow params s b ∧
      PqBlocksConnect rule flags pow params (s.successor b) blocks

/-- **A valid chain under the soft fork**: the genesis block, and blocks
that each connect under the soft fork. -/
def PqValidChain (rule : Rule) (flags : Flags) (pow : PowParams) (params : ChainParams) :
    List Block → Prop
  | [] => False
  | genesis :: blocks =>
    genesis.header = params.genesis.header ∧
      PqBlocksConnect rule flags pow params (ChainState.genesis params) blocks

/-- Blocks that connect under the soft fork connect under Core's rules. -/
theorem PqBlocksConnect.core {rule : Rule} {flags : Flags} {pow : PowParams}
    {params : ChainParams} :
    ∀ {s : ChainState} {blocks : List Block}, PqBlocksConnect rule flags pow params s blocks →
      BlocksConnect pow params s blocks
  | _, [], _ => trivial
  | _, _ :: _, ⟨h, hs⟩ => ⟨h.core, hs.core⟩

/-- A valid chain under the soft fork is a valid chain: the soft fork only
removes blocks. -/
theorem PqValidChain.valid {rule : Rule} {flags : Flags} {pow : PowParams}
    {params : ChainParams} : ∀ {chain : List Block}, PqValidChain rule flags pow params chain →
      ValidChain pow params chain
  | _ :: _, ⟨hg, h⟩ => ⟨hg, h.core⟩

/-- Block `n` of blocks that connect under the soft fork connects under it
onto the state the first `n` produce. -/
theorem PqBlocksConnect.getElem {rule : Rule} {flags : Flags} {pow : PowParams}
    {params : ChainParams} :
    ∀ {s : ChainState} {blocks : List Block}, PqBlocksConnect rule flags pow params s blocks →
      ∀ n (hn : n < blocks.length),
        PqBlockConnects rule flags pow params (s.successors (blocks.take n)) blocks[n]
  | _, [], _, n, hn => absurd hn (Nat.not_lt_zero n)
  | _, _ :: _, ⟨h, _⟩, 0, _ => h
  | _, _ :: _, ⟨_, hs⟩, n + 1, hn => hs.getElem n (by simpa using hn)

/-! ## The checkers -/

/-- **The checker**: btclean's verdict, then the base-layer rule. The
successor state when both pass, and otherwise the name of the first rule
that fails, `"pq-scripts"` for the base-layer rule. -/
def pqConnectBlockVerdict (rule : Rule) (flags : Flags) (pow : PowParams) (params : ChainParams)
    (s : ChainState) (b : Block) : Except String ChainState :=
  match connectBlockVerdict pow params s b with
  | .error name => .error name
  | .ok s' => if PqBlock rule flags s b then .ok s' else .error "pq-scripts"

/-- The checker returns a state exactly when the block connects under the
soft fork, and the state is the successor. -/
theorem pqConnectBlockVerdict_eq_ok_iff (rule : Rule) (flags : Flags) (pow : PowParams)
    (params : ChainParams) (s s' : ChainState) (b : Block) :
    pqConnectBlockVerdict rule flags pow params s b = .ok s' ↔
      PqBlockConnects rule flags pow params s b ∧ s' = s.successor b := by
  have hcore := connectBlock_eq_some_iff pow params s s' b
  unfold connectBlock at hcore
  unfold pqConnectBlockVerdict
  cases hv : connectBlockVerdict pow params s b with
  | error name =>
    simp only [hv, Except.toOption, reduceCtorEq, false_iff, not_and] at hcore ⊢
    exact fun h => hcore h.core
  | ok t =>
    simp only [hv, Except.toOption, Option.some.injEq] at hcore
    by_cases hpq : PqBlock rule flags s b
    · simp only [hpq, ↓reduceIte, Except.ok.injEq]
      constructor
      · rintro rfl
        obtain ⟨hc, rfl⟩ := hcore.mp rfl
        exact ⟨⟨hc, hpq⟩, rfl⟩
      · rintro ⟨hc, rfl⟩
        exact (hcore.mpr ⟨hc.core, rfl⟩).symm ▸ rfl
    · simp only [hpq, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      exact fun h => absurd h.pq hpq

/-- Connect blocks in order under the soft fork, failing at the first that
does not connect. -/
def pqConnectBlocks (rule : Rule) (flags : Flags) (pow : PowParams) (params : ChainParams) :
    ChainState → List Block → Option ChainState
  | s, [] => some s
  | s, b :: blocks =>
    match pqConnectBlockVerdict rule flags pow params s b with
    | .ok s' => pqConnectBlocks rule flags pow params s' blocks
    | .error _ => none

/-- The fold returns a state exactly when every block connects under the
soft fork, and the state is the one after them all. -/
theorem pqConnectBlocks_eq_some_iff (rule : Rule) (flags : Flags) (pow : PowParams)
    (params : ChainParams) :
    ∀ (s s' : ChainState) (blocks : List Block),
      pqConnectBlocks rule flags pow params s blocks = some s' ↔
        PqBlocksConnect rule flags pow params s blocks ∧ s' = s.successors blocks
  | s, s', [] => by
    simp [pqConnectBlocks, PqBlocksConnect, ChainState.successors, eq_comm]
  | s, s', b :: blocks => by
    unfold pqConnectBlocks
    have hstep := pqConnectBlockVerdict_eq_ok_iff rule flags pow params s (s.successor b) b
    cases hv : pqConnectBlockVerdict rule flags pow params s b with
    | error name =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hc
      have := hstep.mpr ⟨hc.1, rfl⟩
      rw [hv] at this
      cases this
    | ok t =>
      have ht : t = s.successor b := by
        have hiff := pqConnectBlockVerdict_eq_ok_iff rule flags pow params s t b
        exact (hiff.mp hv).2
      subst ht
      rw [pqConnectBlocks_eq_some_iff rule flags pow params (s.successor b) s' blocks]
      have hc := (hstep.mp hv).1
      simp only [PqBlocksConnect, hc, true_and, ChainState.successors, List.foldl_cons]

/-- Decide whether a list of blocks is a valid chain under the soft fork. -/
def checkPqValidChain (rule : Rule) (flags : Flags) (pow : PowParams) (params : ChainParams) :
    List Block → Bool
  | [] => false
  | genesis :: blocks =>
    decide (genesis.header = params.genesis.header) &&
      (pqConnectBlocks rule flags pow params (ChainState.genesis params) blocks).isSome

/-- The checker accepts exactly the valid chains under the soft fork. -/
theorem checkPqValidChain_iff (rule : Rule) (flags : Flags) (pow : PowParams)
    (params : ChainParams) :
    ∀ chain : List Block,
      checkPqValidChain rule flags pow params chain = true ↔ PqValidChain rule flags pow params chain
  | [] => by simp [checkPqValidChain, PqValidChain]
  | genesis :: blocks => by
    simp only [checkPqValidChain, PqValidChain, Bool.and_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists, pqConnectBlocks_eq_some_iff]
    exact and_congr_right fun _ => ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-! ## What one block says -/

section OneBlock

variable {rule : Rule} {flags : Flags} {pow : PowParams} {params : ChainParams} {s : ChainState}
  {b : Block} {spent : List (List Coin)}

/-- **The soft fork accepts each base-layer input.** In a block that
connects under the soft fork, with Core's coin lists `spent`, input `j` of
transaction `i`, which is not a coinbase, spending a coin whose script is
the output script of a 32-byte root, is accepted by `verifyOutput` for that
root. -/
theorem PqBlockConnects.accepts (h : PqBlockConnects rule flags pow params s b)
    (hspent : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spent) {i : Nat}
    (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) {j : Nat}
    (hs : i < spent.length) (hj : j < spent[i].length) {root : List UInt8}
    (hroot : root.length = 32)
    (hspk : spent[i][j].output.scriptPubKey.code.val = Pq.scriptPubKey rule root) :
    verifyOutput rule flags ⟨spent[i].map Coin.output, j, b.txs.val[i]⟩
      (b.txs.val[i].inputWitness j) root = .ok () := by
  have hpq := h.pq
  unfold PqBlock at hpq
  rw [hspent] at hpq
  have hmem : (spent[i], b.txs.val[i]) ∈ spent.zip b.txs.val := by
    have : (spent.zip b.txs.val)[i]'(by simp; omega) = (spent[i], b.txs.val[i]) := by
      simp
    rw [← this]
    exact List.getElem_mem _
  refine hpq _ hmem hcb j hj root ?_
  rw [hspk, program?_scriptPubKey rule hroot]
  rfl

/-- Core's coin list for a transaction that is not a coinbase has one coin
per input. -/
theorem spent_length {txs : List Tx} {height : Nat} {utxos : UtxoSet}
    (hspent : utxos.blockSpentCoinsCore? height txs = some spent) {i : Nat}
    (hi : i < txs.length) (hcb : ¬ txs[i].Coinbase) :
    ∃ hs : i < spent.length, spent[i].length = txs[i].body.inputs.val.length := by
  obtain ⟨hlen, haligned⟩ := spentCoinsAligned_of_blockSpentCoinsCore? hspent
  have hs : i < spent.length := by omega
  refine ⟨hs, ?_⟩
  have hmem : (txs[i], spent[i]) ∈ txs.zip spent := by
    have : (txs.zip spent)[i]'(by simp; omega) = (txs[i], spent[i]) := by simp
    rw [← this]
    exact List.getElem_mem _
  exact haligned _ hmem hcb

/-- **BIP68 in a block.** In a block that connects, with Core's coin lists
`spent`, at a height where `OP_CHECKSEQUENCEVERIFY` is active, input `j` of
transaction `i` of version at least 2, whose sequence has the disable and
type bits clear, spends a coin at least the sequence's lock value below
the block: the coin's height plus the value is at most the block's
height. -/
theorem BlockConnects.relativeLock (h : BlockConnects pow params s b)
    (hspent : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spent) {i : Nat}
    (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) {j : Nat}
    (hj : j < b.txs.val[i].body.inputs.val.length)
    (hcsv : params.scriptFlags.checkSequenceVerifyHeight ≤ s.height)
    (hversion : 2 ≤ b.txs.val[i].body.version.toNat)
    (hdisable : b.txs.val[i].body.inputs.val[j].sequence &&& sequenceLockTimeDisableFlag = 0)
    (htype : b.txs.val[i].body.inputs.val[j].sequence &&& sequenceLockTimeTypeFlag = 0) :
    ∃ hs : i < spent.length, ∃ hc : j < spent[i].length,
      spent[i][j].provenance.height +
        relativeLockValue b.txs.val[i].body.inputs.val[j].sequence ≤ s.height := by
  obtain ⟨hs, hlen⟩ := spent_length hspent hi hcb
  obtain ⟨found, hfound, hrule⟩ := h.sequenceLocks
  change found ∈ s.utxos.blockSpentCoinsCore? s.height b.txs.val at hfound
  rw [hspent, Option.mem_def, Option.some.injEq] at hfound
  subst hfound
  obtain ⟨-, hall⟩ := hrule
  dsimp only [connectInput] at hall
  have hmem : (b.txs.val[i], spent[i]) ∈ b.txs.val.zip spent := by
    have : (b.txs.val.zip spent)[i]'(by simp; omega) = (b.txs.val[i], spent[i]) := by simp
    rw [← this]
    exact List.getElem_mem _
  have hcheck := hall _ hmem hcb
  simp only [hcsv, decide_true] at hcheck
  rw [sequenceLocks_iff hversion] at hcheck
  have hc : j < spent[i].length := by omega
  refine ⟨hs, hc, ?_⟩
  have hentry : (b.txs.val[i].body.inputs.val[j], spent[i][j].provenance.height) ∈
      b.txs.val[i].body.inputs.val.zip (spent[i].map (·.provenance.height)) := by
    have : (b.txs.val[i].body.inputs.val.zip (spent[i].map (·.provenance.height)))[j]'(by
        simp; omega) = (b.txs.val[i].body.inputs.val[j], spent[i][j].provenance.height) := by
      simp
    rw [← this]
    exact List.getElem_mem _
  have hpass := hcheck _ hentry hdisable
  exact hpass.2 htype

/-- **`IsFinalTx` in a block.** A transaction of a block that connects,
whose lock time is a nonzero height (below 500,000,000) and which has an
input whose sequence is not final, is in a block above its lock time. -/
theorem BlockConnects.lockTime_lt (h : BlockConnects pow params s b) {tx : Tx}
    (htx : tx ∈ b.txs.val) (hzero : tx.body.lockTime ≠ 0)
    (hheight : tx.body.lockTime.toNat < lockTimeThreshold)
    (hinput : ∃ input ∈ tx.body.inputs.val, input.sequence ≠ sequenceFinal) :
    tx.body.lockTime.toNat < s.height := by
  have hfinal := (blockFinalityRule_holds_iff params s.height s.headers b).mp h.finality tx htx
  rcases hfinal with hpast | hall
  · unfold TxBody.interpretedLockTime LockTime.ofUInt32 at hpast
    simp only [hzero, ↓reduceIte, hheight] at hpast
    exact hpast
  · obtain ⟨input, hmem, hne⟩ := hinput
    exact absurd (hall input hmem) hne

end OneBlock

/-! ## Heights along a chain -/

/-- The state before block `n` of a chain, whose first block is connected
at height 1. -/
abbrev before (params : ChainParams) (blocks : List Block) (n : Nat) : ChainState :=
  (ChainState.genesis params).successors (blocks.take n)

/-- Block `n` of the list after the genesis block is connected at height
`n + 1`. -/
theorem height_before (params : ChainParams) {blocks : List Block} {n : Nat}
    (hn : n ≤ blocks.length) : (before params blocks n).height = n + 1 := by
  rw [ChainState.height_successors]
  simp [ChainState.genesis, ChainState.height, List.length_take, Nat.min_eq_left hn]
  omega

/-! ## A coin is never above the block that spends it -/

/-- Every coin of a set was recorded at a height of at most `H`. -/
def HeightsBelow (H : Nat) (u : UtxoSet) : Prop :=
  ∀ o c, u.lookup o = some c → c.provenance.height ≤ H

/-- A lookup after creating coins finds a created coin or the old one. -/
theorem lookup_create_cases {u : UtxoSet} :
    ∀ {coins : List (OutPoint × Coin)} {o : OutPoint} {c : Coin},
      (u.create coins).lookup o = some c → (o, c) ∈ coins ∨ u.lookup o = some c
  | [], _, _, h => Or.inr h
  | e :: coins, o, c, h => by
    change (UtxoSet.create (u.insert e.1 e.2) coins).lookup o = some c at h
    rcases lookup_create_cases h with hmem | hold
    · exact Or.inl (List.mem_cons_of_mem _ hmem)
    · by_cases he : o = e.1
      · subst he
        rw [Finmap.lookup_insert] at hold
        cases hold
        exact Or.inl List.mem_cons_self
      · rw [Finmap.lookup_insert_of_ne _ he] at hold
        exact Or.inr hold

/-- Core's action of a transaction at a height of at most `H` keeps every
height at most `H`. -/
theorem HeightsBelow.applyCore {H : Nat} {u : UtxoSet} (h : HeightsBelow H u) {p : Provenance}
    (hp : p.height ≤ H) (body : TxBody) : HeightsBelow H (u.applyCore p body) := by
  intro o c hc
  rcases lookup_create_cases hc with hmem | hold
  · obtain ⟨⟨o', out⟩, -, he⟩ := List.mem_map.mp (List.mem_filter.mp hmem).1
    cases he
    exact hp
  · by_cases hs : o ∈ body.spends
    · rw [UtxoSet.lookup_spend_of_mem hs] at hold
      cases hold
    · rw [UtxoSet.lookup_spend_of_notMem hs] at hold
      exact h o c hold

/-- Applying transactions at a height of at most `H` keeps every height at
most `H`. -/
theorem HeightsBelow.applyTxsCore {H height : Nat} (hh : height ≤ H) :
    ∀ {u : UtxoSet} (txs : List Tx), HeightsBelow H u → HeightsBelow H (u.applyTxsCore height txs)
  | _, [], h => h
  | _, tx :: txs, h => HeightsBelow.applyTxsCore hh txs (h.applyCore hh tx.body)

/-- A bound is a bound at every larger height. -/
theorem HeightsBelow.mono {H H' : Nat} {u : UtxoSet} (h : HeightsBelow H u) (hle : H ≤ H') :
    HeightsBelow H' u := fun o c hc => (h o c hc).trans hle

/-- Every coin of the state after blocks from genesis was recorded at a
height below the next one. -/
theorem heightsBelow_successors :
    ∀ (blocks : List Block) (s : ChainState), HeightsBelow s.height s.utxos →
      HeightsBelow (s.successors blocks).height (s.successors blocks).utxos
  | [], _, h => h
  | b :: blocks, s, h => by
    have hnext : HeightsBelow (s.successor b).height (s.successor b).utxos := by
      rw [ChainState.height_successor]
      exact (h.applyTxsCore le_rfl b.txs.val).mono (Nat.le_succ _)
    exact heightsBelow_successors blocks _ hnext

/-- The state before block `n` holds no coin above its height. -/
theorem heightsBelow_before (params : ChainParams) (blocks : List Block) (n : Nat) :
    HeightsBelow (before params blocks n).height (before params blocks n).utxos :=
  heightsBelow_successors _ _ fun o c hc => by
    simp [ChainState.genesis] at hc

/-- **A spent coin is not above the block.** Core's coin list of a
transaction of a block holds only coins recorded at a height of at most the
block's, when the state holds no coin above its height. -/
theorem coin_height_le {s : ChainState} {txs : List Tx} {spent : List (List Coin)}
    (hbound : HeightsBelow s.height s.utxos)
    (hspent : s.utxos.blockSpentCoinsCore? s.height txs = some spent) {i : Nat}
    (hi : i < txs.length) (hcb : ¬ txs[i].Coinbase) (hs : i < spent.length) {j : Nat}
    (hj : j < spent[i].length) : spent[i][j].provenance.height ≤ s.height := by
  obtain ⟨-, hall⟩ := UtxoSet.blockSpentCoinsCore?_eq_some_iff.mp hspent
  have hcoins := hall i hs hi
  unfold Tx.inputCoins? at hcoins
  simp only [hcb, ↓reduceIte] at hcoins
  have h2 := Tx.spentCoins?_eq_some_iff.mp hcoins
  have hlen := h2.length_eq
  have hjin : j < txs[i].body.inputs.val.length := by omega
  have hlookup := (List.forall₂_iff_get.mp h2).2 j hjin hj
  exact (hbound.applyTxsCore le_rfl _) _ _ hlookup

/-! ## No outpoint spent twice along a chain -/

section Unique

variable {pow : PowParams} {params : ChainParams} {genesis : Block} {blocks : List Block}

/-- btclean's hypotheses for the freshness of created outpoints over a
valid chain, named once. No two of the chain's transactions collide under
double SHA-256 (`NoTxidCollision`); the parameters' BIP34 limit is at most
`2 ^ 31`, as on every network btclean defines; the chain's repeated
coinbases from before BIP34 recreate only unspent outpoints
(`PreBip34CoinbaseRepeatsUnspent`, which holds for every chain under
parameters whose BIP34 height is at most 1); and the chain is below the
height from which BIP30 is enforced again, where btclean's history
invariant stops. -/
structure Fresh (params : ChainParams) (blocks : List Block) : Prop where
  /-- No txid collision among the chain's transactions. -/
  collision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)
  /-- The parameters' BIP34 limit is at most `2 ^ 31`. -/
  limit : params.bip34ImpliesBip30Limit ≤ 2 ^ 31
  /-- Repeated coinbases from before BIP34 recreate only unspent outpoints. -/
  repeats : PreBip34CoinbaseRepeatsUnspent params blocks
  /-- The chain is below the limit. -/
  below : blocks.length < params.bip34ImpliesBip30Limit

/-- The first transaction of a block that connects is coinbase-shaped, so a
transaction that is not is at a positive index. -/
private theorem pos_of_not_coinbase {s : ChainState} {b : Block}
    (h : BlockConnects pow params s b) {i : Nat} (hi : i < b.txs.val.length)
    (hcb : ¬ b.txs.val[i].Coinbase) : 0 < i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact absurd (h.coinbase_zero hi) hcb
  · exact hpos

/-- No collision among the transactions before block `n` and those of
block `n`. -/
private theorem collision_at (hfresh : Fresh params blocks) {n : Nat} (hn : n < blocks.length) :
    NoTxidCollision (((blocks.take n).flatMap fun b => b.txs.val) ++ blocks[n].txs.val) := by
  refine hfresh.collision.mono fun t ht => ?_
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨b', hb', htb⟩ := List.mem_flatMap.mp ht
    exact List.mem_flatMap.mpr ⟨b', List.mem_of_mem_take hb', htb⟩
  · exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, ht⟩

/-- An outpoint spent by a transaction of block `n` that is not a coinbase
is in Core's running view before that transaction. -/
private theorem mem_view {s : ChainState} {b : Block} (h : BlockConnects pow params s b)
    {i : Nat} (hi : i < b.txs.val.length) (hcb : ¬ b.txs.val[i].Coinbase) {o : OutPoint}
    (ho : o ∈ b.txs.val[i].body.spends) :
    o ∈ s.utxos.applyTxsCore s.height (b.txs.val.take i) :=
  (h.inputs i hi hcb).spends_mem o ho

/-- In block `n`, two transactions that are not coinbases do not spend one
outpoint, the earlier at `i` and the later at `i'`. -/
private theorem unique_same_block (hchain : ValidChain pow params (genesis :: blocks))
    (hfresh : Fresh params blocks) {n : Nat} (hn : n < blocks.length) {i i' : Nat}
    (hii : i < i') (hi' : i' < blocks[n].txs.val.length)
    (hcb : ¬ (blocks[n].txs.val[i]'(by omega)).Coinbase) (hcb' : ¬ blocks[n].txs.val[i'].Coinbase)
    {o : OutPoint} (ho : o ∈ (blocks[n].txs.val[i]'(by omega)).body.spends)
    (ho' : o ∈ blocks[n].txs.val[i'].body.spends) : False := by
  have hi : i < blocks[n].txs.val.length := by omega
  have hconn := hchain.2.getElem n hn
  have hinv := hchain.spentStaysSpent hfresh.collision hfresh.limit hfresh.repeats n hn.le
    (by have := hfresh.below; omega)
  have hcoinbase := hchain.coinbaseNewOrOverwrites hfresh.collision hfresh.limit hfresh.repeats
    hn (by have := hfresh.below; omega)
  have hnew := hconn.txid_new_of_spentStaysSpent hinv hcoinbase (collision_at hfresh hn)
  -- The later spend finds `o`, so a transaction `k` with `i ≤ k < i'` created it.
  obtain ⟨k, hk, hik, hki', hcreates⟩ := UtxoSet.mem_applyTxsCore_take_of_mem_spends hi ho hii
    hi'.le (mem_view hconn hi' hcb' ho')
  have hkpos : 0 < k := Nat.lt_of_lt_of_le (pos_of_not_coinbase hconn hi hcb) hik
  have htxidk : o.txid = blocks[n].txs.val[k].txid := TxBody.txid_of_mem_creates hcreates
  -- The earlier spend found `o` too: it was before the block, or made earlier in it.
  rcases UtxoSet.mem_applyTxsCore_take hi.le (mem_view hconn hi hcb ho) with hpre | ⟨v, hv, hvi, hv'⟩
  · obtain ⟨t, ht, htxid⟩ := hinv.1 o hpre
    exact (hnew k hk).1 hkpos t ht (htxid.trans htxidk)
  · have htxidv : o.txid = blocks[n].txs.val[v].txid := TxBody.txid_of_mem_creates hv'
    exact (hnew k hk).2 v (by omega) (htxidv.symm.trans htxidk)

/-- A transaction of block `n` and one of a later block `n'`, neither a
coinbase, do not spend one outpoint. -/
private theorem unique_later_block (hchain : ValidChain pow params (genesis :: blocks))
    (hfresh : Fresh params blocks) {n n' : Nat} (hnn : n < n') (hn' : n' < blocks.length)
    {i i' : Nat} (hi : i < (blocks[n]'(by omega)).txs.val.length)
    (hi' : i' < blocks[n'].txs.val.length)
    (hcb : ¬ ((blocks[n]'(by omega)).txs.val[i]).Coinbase)
    (hcb' : ¬ blocks[n'].txs.val[i'].Coinbase) {o : OutPoint}
    (ho : o ∈ ((blocks[n]'(by omega)).txs.val[i]).body.spends)
    (ho' : o ∈ blocks[n'].txs.val[i'].body.spends) : False := by
  have hconn := hchain.2.getElem n' hn'
  have hinv := hchain.spentStaysSpent hfresh.collision hfresh.limit hfresh.repeats n' hn'.le
    (by have := hfresh.below; omega)
  have hcoinbase := hchain.coinbaseNewOrOverwrites hfresh.collision hfresh.limit hfresh.repeats
    hn' (by have := hfresh.below; omega)
  -- The earlier transaction is in the history before block `n'`, so `o` is spent there.
  have hhist : (blocks[n]'(by omega)).txs.val[i] ∈ (blocks.take n').flatMap fun b => b.txs.val :=
    List.mem_flatMap.mpr ⟨blocks[n]'(by omega),
      List.mem_take_iff_getElem.mpr ⟨n, by simp; omega, rfl⟩, List.getElem_mem _⟩
  obtain ⟨hnot, hold⟩ := hinv.2 _ hhist hcb o ho
  rcases UtxoSet.mem_applyTxsCore_take_spendable hi'.le (mem_view hconn hi' hcb' ho') with
    hpre | ⟨v, hv, -, out, hcreates, hspendable⟩
  · exact hnot hpre
  · exact hnot (hconn.mem_of_creates_old hinv hcoinbase (collision_at hfresh hn') hv hcreates
      hspendable hold)

/-- **No outpoint is spent twice on a chain.** On a valid chain, under the
freshness hypotheses `Fresh`, two transactions that are not coinbases and
spend one outpoint are the same transaction of the same block: transaction
`i` of block `n` and transaction `i'` of block `n'` have `n = n'` and
`i = i'`. This is consensus's no-double-spend, read from btclean's input
checks and its history invariant. -/
theorem ValidChain.spend_unique (hchain : ValidChain pow params (genesis :: blocks))
    (hfresh : Fresh params blocks) {n n' i i' : Nat} (hn : n < blocks.length)
    (hn' : n' < blocks.length) (hi : i < blocks[n].txs.val.length)
    (hi' : i' < blocks[n'].txs.val.length) (hcb : ¬ blocks[n].txs.val[i].Coinbase)
    (hcb' : ¬ blocks[n'].txs.val[i'].Coinbase) {o : OutPoint}
    (ho : o ∈ blocks[n].txs.val[i].body.spends) (ho' : o ∈ blocks[n'].txs.val[i'].body.spends) :
    n = n' ∧ i = i' := by
  rcases Nat.lt_trichotomy n n' with hlt | rfl | hgt
  · exact (unique_later_block hchain hfresh hlt hn' hi hi' hcb hcb' ho ho').elim
  · refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy i i' with hlt | rfl | hgt
    · exact (unique_same_block hchain hfresh hn hlt hi' hcb hcb' ho ho').elim
    · rfl
    · exact (unique_same_block hchain hfresh hn hgt hi hcb' hcb ho' ho).elim
  · exact (unique_later_block hchain hfresh hgt hn hi' hi hcb' hcb ho' ho).elim

end Unique

end PqChain.Chain
