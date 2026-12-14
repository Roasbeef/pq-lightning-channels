import PqChain.Chain.Block
import PqChain.Flow.Tests

/-!
  # A channel's life on a chain of blocks

  **The base layer is a proposal with no BIP text.** The signature schemes
  are the toys of `PqChain/Tx/Tests.lean`: anyone can make a signature. The
  chain says nothing about any signature scheme.

  Run 4 of `PqChain.Flow.Tests` (a revoked commitment, published and
  punished) is put on a chain of blocks that btclean's `connectBlockVerdict`
  accepts, with the base-layer rule of `PqChain.Chain.Block` run on every
  input. The chain:

  * a test genesis block, and blocks 1 to 101 that each hold only a
    coinbase paying 50 BTC to `OP_TRUE`;
  * block 102, whose one transaction spends block 1's coinbase output to
    three wallet coins of the new output type and change;
  * one block per transaction of the run, from block 103: the funding
    transaction, the revoked commitment, the fee-paying child, and the
    seven spends that resolve the commitment's outputs.

  The run is the one of `PqChain.Flow.Tests`, with its three wallet coins
  moved to the outpoints block 102 creates. The blocks that carry witness
  data commit to it in their coinbase (BIP141). The block times start at
  1,700,000,000 seconds: the commitment's lock time is a time lock
  (`0x20` in its top byte), which the finality rule checks against the
  median time past, so a chain whose times start near zero would refuse
  it.

  The chain parameters are those of btclean's synthetic test chain
  (`Tests/ConnectBlock.lean`), with every soft fork active from block 1 or
  2 and a proof-of-work limit every header meets.

  The checks:

  * the chain is a valid chain under the soft fork (`checkPqValidChain`),
    and so a valid chain (`checkValidChain`);
  * **the delay.** The owner's delayed sweep of the revoked commitment's
    `to_local`, made by the same machine, is refused by BIP68
    (`"bad-txns-nonfinal (BIP68)"`) in every block up to 143 blocks after
    the commitment's, and connects 144 blocks after it, `to_self_delay`;
  * **the conflict.** A second commitment that spends the funding output,
    the opener's current one, is refused (`"inputs"`) in the block after
    the revoked commitment;
  * **the soft fork matters.** A spend of a wallet coin with a witness the
    base-layer rule refuses connects under Core's rules, which leave the
    new output type unencumbered, and is refused under the soft fork
    (`"pq-scripts"`).
-/

namespace PqChain.Chain.Life

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow BtcLean.Script BtcLean.Script.Pq
open BtcLean.Serialize LeanScript LeanScript.Pq Impl.BitcoinCore
open PqChain.Script PqChain.Tx PqChain.Tx.Tests PqChain.Flow PqChain.Flow.Tests PqChannels

set_option linter.hashCommand false

/-! ## Builders -/

/-- A script with the given bytes. -/
def script (bytes : List UInt8) : BtcLean.Script :=
  if h : bytes.length < 2 ^ 64 then ⟨⟨bytes, h⟩⟩ else ⟨⟨[], by simp⟩⟩

/-- `OP_TRUE`. -/
def opTrue : List UInt8 := [0x51]

/-- An output paying `value` to `OP_TRUE`. -/
def trueOut (value : UInt64) : TxOut := ⟨value, script opTrue⟩

/-- A transaction without witness data, or `none` when it has no input. -/
def legacyTx (version : UInt32) (inputs : List TxIn) (outputs : List TxOut)
    (lockTime : UInt32 := 0) : Option Tx := do
  let ins ← CountedList.ofList? inputs
  let outs ← CountedList.ofList? outputs
  Tx.legacy? ⟨version, ins, outs, lockTime⟩

/-- A transaction with witness data, or `none` when no witness is
nonempty or a count does not fit. -/
def segwitTx (version : UInt32) (inputs : List (TxIn × List (List UInt8)))
    (outputs : List TxOut) (lockTime : UInt32 := 0) : Option Tx := do
  let ws ← inputs.mapM (fun p => toWitnessStack p.2)
  let ins := List.zipWith SegwitInput.mk (inputs.map Prod.fst) ws
  let outs ← CountedList.ofList? outputs
  if h : ins.length < 2 ^ 64 then
    if hw : ∃ input, input ∈ ins ∧ input.witness.NonEmpty then
      some (.segwit version ⟨ins, h⟩ outs lockTime hw)
    else none
  else none

/-- The coinbase input at `height`: the BIP34 push of the height and one
more byte. -/
def coinbaseIn (height : Nat) : TxIn :=
  ⟨OutPoint.null, script (coinbaseHeightPrefix height ++ [0x00]), 0xffffffff⟩

/-- The output that records a BIP141 witness commitment. -/
def commitmentOut (commitment : Hash256) : TxOut :=
  ⟨0, script ([0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed] ++ commitment.val)⟩

/-- The block subsidy at `height`: 50 BTC, halved every 150 blocks. -/
def subsidy (height : Nat) : UInt64 := UInt64.ofNat (5000000000 / 2 ^ (height / 150))

/-- The coinbase at `height`, paying the subsidy to `OP_TRUE`. When the block's
other transactions carry witness data, it carries the zero reserved value
as its witness and commits to their witness root. -/
def coinbase (height : Nat) (txs : List Tx) : Option Tx :=
  if txs.any Tx.isSegWit then
    let reserved : Hash256 := 0
    let root : Hash256 := Merkle.root (0 :: txs.map Tx.wtxid)
    segwitTx 1 [(coinbaseIn height, [reserved.val])]
      [trueOut (subsidy height), commitmentOut (witnessCommitment root reserved)]
  else legacyTx 1 [coinbaseIn height] [trueOut (subsidy height)]

/-- The proof-of-work target of every header, which every header meets. -/
def bits : UInt32 := 0x2100ffff

/-- The genesis header. -/
def genesisHeader : BlockHeader := ⟨1, 0, 0, 1_700_000_000, bits, 0⟩

/-- The genesis block: the genesis header and mainnet's coinbase, which is
never connected. -/
def genesisBlock : Block := { ChainParams.mainnetGenesis with header := genesisHeader }

/-- The proof-of-work parameters: limit `2 ^ 256 - 1`, no retargeting. -/
def lifePow : PowParams where
  powLimit := 2 ^ 256 - 1
  targetTimespan := 14 * 24 * 60 * 60
  targetSpacing := 10 * 60
  allowMinDifficultyBlocks := false
  noRetargeting := true
  enforceBip94 := false

/-- The chain parameters of btclean's synthetic test chain, with this
genesis block. -/
def lifeParams : ChainParams where
  genesis := genesisBlock
  subsidyHalvingInterval := 150
  bip34Height := 2
  bip34Hash := 0
  bip30Repeats := []
  bip34ImpliesBip30Limit := 1_000_000
  scriptFlags :=
    { derSigHeight := 1, checkLockTimeVerifyHeight := 1, checkSequenceVerifyHeight := 1,
      segwitHeight := 1, exceptions := [] }

/-- The block at `height` on top of `parent`: a coinbase and `txs`, time
`1,700,000,000 + 600 * height`, nonce 0. -/
def blockOn (parent : BlockHeader) (height : Nat) (txs : List Tx) : Option Block := do
  let cb ← coinbase height txs
  let all ← CountedList.ofList? (cb :: txs)
  let time : UInt32 := UInt32.ofNat (1700000000 + 600 * height)
  let header : BlockHeader :=
    ⟨4, parent.hash, (computeMerkleRoot (all.val.map Tx.txid)).1, time, bits, 0⟩
  pure ⟨header, all⟩

/-- Blocks on top of `parent` from `height`, one per list of transactions,
oldest first. -/
def blocksOn : BlockHeader → Nat → List (List Tx) → Option (List Block)
  | _, _, [] => some []
  | parent, height, txs :: rest => do
    let b ← blockOn parent height txs
    let bs ← blocksOn b.header (height + 1) rest
    pure (b :: bs)

/-- The verdict on a block connected onto a state, under the soft fork:
the rule name, or `ok`. -/
def verdict (s : ChainState) (b : Block) : String :=
  match pqConnectBlockVerdict rule Flags.all lifePow lifeParams s b with
  | .ok _ => "ok"
  | .error name => name

/-- The verdict under Core's rules alone. -/
def coreVerdict (s : ChainState) (b : Block) : String :=
  match connectBlockVerdict lifePow lifeParams s b with
  | .ok _ => "ok"
  | .error name => name

/-! ## The chain -/

/-- Blocks 1 to 101. -/
def early : List Block := (blocksOn genesisHeader 1 (List.replicate 101 [])).getD []

/-- Block 1's coinbase output. -/
def coin1 : OutPoint := ⟨((coinbase 1 []).map Tx.txid).getD 0, 0⟩

variable (s : Setup)

/-- The wallet transaction: three wallet coins of 60,000 satoshis and
change, from block 1's coinbase output. -/
def walletTx : Option Tx :=
  legacyTx 2 [⟨coin1, script [], 0xffffffff⟩]
    [s.coinOut, s.coinOut, s.coinOut, trueOut 4_999_819_000]

/-- Wallet coin `n` of the run, at output `n - 1` of the wallet
transaction. -/
def chainCoin (n : Nat) : Tx.Coin :=
  { s.coin n with prevout := ⟨((walletTx s).map Tx.txid).getD 0, UInt32.ofNat (n - 1)⟩ }

/-- The funding transaction, from wallet coins 1 and 2. -/
def fundingAt : Option Tx :=
  fundingTx rule 2 0 [chainCoin s 1, chainCoin s 2] (fkeys s.d1 s.d2) 100000 [payOut]

/-- `fund` from the chain's wallet coins. -/
def openingAt (o : OutPoint) : Action :=
  .fund 2 0 [chainCoin s 1, chainCoin s 2] (fkeys s.d1 s.d2) 100000 (obscuringFactor [1] [2])
    [payOut] (commitOf s o .local 0 t0) (commitOf s o .remote 0 t0)

/-- The steps up to the publication of the revoked commitment and its
fee-paying child: run 4 of `PqChain.Flow.Tests` to that point. -/
def toPublished (o : OutPoint) : List Action :=
  [openingAt s o, turn s o 0 t1, turn s o 1 t2, turn s o 2 t3, turn s o 3 t4, turn s o 4 t5,
    .publishRevoked 0 s.pairLeaf (mat [] []), .bump 0 0 (chainCoin s 3) payOut]

/-- Run 4 of `PqChain.Flow.Tests` on the chain's wallet coins. -/
def lifeActions (o : OutPoint) : List Action :=
  toPublished s o ++
  [punishFirst s (secretOf .local 4),
    .secondLevel 0 s.hybrid (htlcMat s),
    punishFirst s (secretOf .local 4),
    punishFirst s (secretOf .local 4),
    .sweepRemote 0 2 0 0xfffffffd s.hybrid (mat [] []) payOut,
    punishFirst s (secretOf .local 4),
    punishFirst s (secretOf .local 4)]

/-- Runs actions from the first state, with the chain's funding outpoint. -/
def runAt (actions : OutPoint → List Action) : Option (List Move × State) := do
  let t ← fundingAt s
  runFrom rule .start (actions ⟨t.txid, 0⟩)

/-- The transactions of the run, in order. -/
def runTxs : List Tx :=
  match runAt s (lifeActions s) with
  | some (ms, _) => ms.filterMap (·.tx)
  | none => []

/-- Blocks 102 on: the wallet transaction, then one transaction of the run
per block. -/
def late : List Block :=
  (blocksOn ((early.getLast?.map Block.header).getD genesisHeader) 102
    ((walletTx s).toList :: (runTxs s).map ([·]))).getD []

/-- The whole chain. -/
def chain : List Block := genesisBlock :: early ++ late s

/-- The state after the first `n` blocks after genesis. -/
def stateAt (n : Nat) : ChainState :=
  (ChainState.genesis lifeParams).successors ((early ++ late s).take n)

/-- The tip header of a state. -/
def tipOf (st : ChainState) : BlockHeader := st.headers.headD genesisHeader

-- Ten transactions in the run, and 112 blocks after genesis.
#guard (runTxs eccSetup).length == 10
#guard early.length == 101
#guard (late eccSetup).length == 11

-- The chain is a valid chain under the soft fork, and under Core's rules.
#guard checkPqValidChain rule Flags.all lifePow lifeParams (chain eccSetup)
#guard checkValidChain lifePow lifeParams (chain eccSetup)

/-! ## The delay -/

/-- The revoked commitment is the second transaction of the run, in block
104; the state before it is after 103 blocks. -/
def published : Option State := do
  let (_, st) ← runAt s (fun o => (toPublished s o).take 7)
  pure st

/-- The owner's delayed sweep of the revoked commitment's `to_local`, which
the machine allows: the chain cannot tell a revoked commitment from a
current one. -/
def delayedSweep : Option Tx := do
  let st ← published s
  let i ← st.slots.findIdx? fun slot => slot.kind matches .toLocal ..
  let m ← fire rule st (.sweepLocal i 2 0 s.hybrid (mat [] []) payOut)
  m.tx

/-- The verdict on the delayed sweep in a block `k` blocks after the
commitment's, with `k - 1` coinbase-only blocks between. -/
def sweepVerdict (k : Nat) : String :=
  match delayedSweep s with
  | none => "not built"
  | some t =>
    match blocksOn (tipOf (stateAt s 104)) 105 (List.replicate (k - 1) [] ++ [[t]]) with
    | none => "not built"
    | some bs =>
      match pqConnectBlocks rule Flags.all lifePow lifeParams (stateAt s 104) bs.dropLast with
      | some st => (bs.getLast?.map (verdict st)).getD "no block"
      | none => "filler refused"

-- The machine builds the sweep, and its input's sequence is 144.
#guard ((delayedSweep eccSetup).map fun t => t.body.inputs.val.map (·.sequence)) == some [144]
-- One block after the commitment, and 143, BIP68 refuses it.
#guard sweepVerdict eccSetup 1 == "bad-txns-nonfinal (BIP68)"
#guard sweepVerdict eccSetup 143 == "bad-txns-nonfinal (BIP68)"
-- 144 blocks after the commitment it connects.
#guard sweepVerdict eccSetup 144 == "ok"

/-! ## The conflict -/

/-- The opener's current commitment, which spends the funding output as
the revoked one does. -/
def current : Option Tx := do
  let (ms, _) ← runAt s fun o => (toPublished s o).take 6 ++ [.forceClose .opener s.pairLeaf (mat [] [])]
  (ms.filterMap (·.tx)).getLast?

-- The two commitments are different transactions that spend one outpoint.
#guard match current eccSetup, (runTxs eccSetup)[1]? with
  | some a, some b => a.txid != b.txid && a.body.spends == b.body.spends
  | _, _ => false
-- In the block after the revoked commitment the current one is refused: its
-- input is spent.
#guard match current eccSetup, blockOn (tipOf (stateAt eccSetup 104)) 105 (current eccSetup).toList with
  | some _, some b => verdict (stateAt eccSetup 104) b == "inputs"
  | _, _ => false
-- In place of the revoked commitment, the current one connects.
#guard match current eccSetup, blockOn (tipOf (stateAt eccSetup 103)) 104 (current eccSetup).toList with
  | some _, some b => verdict (stateAt eccSetup 103) b == "ok"
  | _, _ => false

/-! ## The soft fork -/

/-- A spend of wallet coin 3 whose witness is one byte, which the
base-layer rule refuses. -/
def badSpend : Option Tx :=
  segwitTx 2 [(⟨(chainCoin s 3).prevout, script [], 0xfffffffd⟩, [[0x01]])] [payOut]

-- Core's rules accept it at block 104 in place of the revoked commitment;
-- the soft fork refuses it.
#guard match blockOn (tipOf (stateAt eccSetup 103)) 104 (badSpend eccSetup).toList with
  | some b => coreVerdict (stateAt eccSetup 103) b == "ok" &&
      verdict (stateAt eccSetup 103) b == "pq-scripts"
  | none => false

end PqChain.Chain.Life
