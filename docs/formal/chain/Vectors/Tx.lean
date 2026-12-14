import Vectors.Script
/-!
  # Transaction vectors

  For a set of scenarios, every transaction `PqChain.Tx.Channel` builds:
  the funding transaction, the commitment, the cooperative close, the
  second-level and PTLC-claim transactions, the sweeps, the revocation
  spends and the fee-paying child. Each vector names the builder and its
  arguments, and gives the transaction Lean builds (or none, when the
  builder refuses), its txid, weight and virtual size, and for each input
  the output it spends, the `TapLeaf` hash of the leaf it spends through
  and the BIP 341 signature hashes under `SIGHASH_DEFAULT` and
  `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`.

  Signatures are the toy schemes of `PqChain.Tx.Tests`: a hash of the key
  and the signature hash, repeated to the scheme's length. A Go test that
  reproduces a witness byte for byte has therefore computed every signature
  hash of it the same way.

  The scenarios are the toy channel's three setups and channels drawn from
  a seed, with random keys, entries, amounts, delays and obscured
  commitment numbers.
-/

namespace Vectors.Tx

open Lean BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx Vectors Vectors.Script

/-! ## Scenarios -/

/-- A channel and everything its transactions are built from. -/
structure Scenario where
  /-- The scenario's name. -/
  name : String
  /-- The base-layer rule. -/
  rule : Rule
  /-- Whether spends go through hybrid leaves. -/
  hybrid : Bool
  /-- The funding keys. -/
  fkeys : FundingKeys
  /-- The commitment's keys. -/
  ckeys : CommitKeys
  /-- The wallet's keys, the tree of every wallet coin and payout. -/
  wallet : PaymentKeys
  /-- The txids of three wallet coins: two fund the channel, one pays for
  the child. -/
  coins : List Hash256
  /-- The value of each wallet coin. -/
  coinValue : UInt64
  /-- The funding output's value. -/
  fundingValue : UInt64
  /-- `to_local`'s amount. -/
  toLocal : UInt64
  /-- `to_remote`'s amount. -/
  toRemote : UInt64
  /-- The dust limit. -/
  dustLimit : UInt64
  /-- The obscured commitment number. -/
  obscured : Nat
  /-- The pending HTLCs and PTLCs. -/
  entries : List Entry
  /-- The payment preimages known to the spender. -/
  preimages : List (List UInt8)
  /-- The per-commitment secret. -/
  secret : List UInt8

namespace Scenario

variable (s : Scenario)

/-- The leaf of a two-leaf tree. -/
def pairLeaf : Nat := if s.hybrid then 1 else 0

/-- A leaf of a four-leaf or six-leaf tree from its index in the ECC half. -/
def half (i size : Nat) : Nat := if s.hybrid then i + size else i

/-- Material from the toy keyring under the scenario's rule. -/
def mat (flagged preimages : List (List UInt8)) : Mat :=
  fun ctx l => (Tests.ring flagged).material s.rule preimages ctx l

/-- The payout of every sweep: a wallet output of 1000 satoshis. -/
def payOut : TxOut := txOut s.rule s.wallet.output 1000

/-- Wallet coin `i`. -/
def coin (i : Nat) : PqChain.Tx.Coin :=
  ⟨⟨s.coins.getD i (fit 32 []), 0⟩, s.coinValue, s.wallet.output, s.pairLeaf, 0xfffffffd,
    s.mat [] []⟩

/-- The funding transaction. -/
def funding : Option Tx :=
  fundingTx s.rule 2 0 [s.coin 0, s.coin 1] s.fkeys s.fundingValue [s.payOut]

/-- The funding outpoint: the funding transaction's first output, or a
fixed outpoint when the builder refused. -/
def fundingPoint : OutPoint :=
  match s.funding with
  | some t => ⟨t.txid, 0⟩
  | none => ⟨fit 32 [], 0⟩

/-- The commitment. -/
def commitment (entries : List Entry) : Commitment where
  keys := s.ckeys
  fundingKeys := s.fkeys
  funding := s.fundingPoint
  fundingValue := s.fundingValue
  toLocal := s.toLocal
  toRemote := s.toRemote
  dustLimit := s.dustLimit
  entries := entries
  obscured := s.obscured

/-- The commitment transaction. -/
def commitTx : Option Tx := (s.commitment s.entries).tx s.rule s.pairLeaf (s.mat [] [])

/-- The outpoint and value of the commitment's output with a role. -/
def commitOut (role : Role) : Option (OutPoint × UInt64) := do
  let t ← s.commitTx
  let i ← (s.commitment s.entries).indexOf s.rule role
  let out ← t.body.outputs.val[i]?
  pure (⟨t.txid, UInt32.ofNat i⟩, out.value)

end Scenario

/-! ## JSON of arguments -/

/-- An outpoint. -/
def pointJson (p : OutPoint) : Json :=
  Json.mkObj [("txid", jhex p.txid.1), ("vout", jnat p.vout.toNat)]

/-- An output. -/
def outJson (o : TxOut) : Json :=
  Json.mkObj [("value", jnat o.value.toNat), ("script", jhex o.scriptPubKey.code.val)]

/-- Material: the keys signed with `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`
and the preimages. -/
def matJson (flagged preimages : List (List UInt8)) : Json :=
  Json.mkObj [("flagged", Json.arr (flagged.map jhex).toArray),
    ("preimages", Json.arr (preimages.map jhex).toArray)]

/-- An entry. -/
def entryJson (e : Entry) : Json :=
  Json.mkObj [("offered", Json.bool e.offered),
    ("paymentHash", match e.lock with
      | .hash h => jhex h.1
      | .point => Json.null),
    ("amount", jnat e.amount.toNat), ("expiry", jnat e.expiry.val)]

/-- A tree named by its place in the scenario. -/
inductive TreeRef where
  /-- The wallet's tree. -/
  | wallet
  /-- `to_local`. -/
  | toLocal
  /-- The second-level tree. -/
  | secondLevel
  /-- The tree of entry `i`. -/
  | entry (i : Nat)

/-- A tree reference as JSON. -/
def TreeRef.json : TreeRef → Json
  | .wallet => Json.mkObj [("tree", Json.str "wallet")]
  | .toLocal => Json.mkObj [("tree", Json.str "toLocal")]
  | .secondLevel => Json.mkObj [("tree", Json.str "secondLevel")]
  | .entry i => Json.mkObj [("tree", Json.str "entry"), ("entry", jnat i)]

/-- The output a tree reference names. -/
def TreeRef.output (s : Scenario) : TreeRef → Output
  | .wallet => s.wallet.output
  | .toLocal => s.ckeys.toLocalOutput
  | .secondLevel => s.ckeys.secondLevel
  | .entry i => (s.entries.getD i ⟨true, .point, 0, 0⟩).tree s.ckeys

/-- A coin for `spendTx`, with its JSON. -/
structure CoinArg where
  /-- The outpoint. -/
  prevout : OutPoint
  /-- The value. -/
  value : UInt64
  /-- The tree. -/
  tree : TreeRef
  /-- The leaf. -/
  leaf : Nat
  /-- The sequence. -/
  sequence : UInt32
  /-- The flagged keys. -/
  flagged : List (List UInt8)
  /-- The preimages. -/
  preimages : List (List UInt8)

/-- A coin argument as a coin. -/
def CoinArg.coin (s : Scenario) (c : CoinArg) : PqChain.Tx.Coin :=
  ⟨c.prevout, c.value, c.tree.output s, c.leaf, c.sequence, s.mat c.flagged c.preimages⟩

/-- A coin argument as JSON. -/
def CoinArg.json (c : CoinArg) : Json :=
  Json.mkObj [("prevout", pointJson c.prevout), ("value", jnat c.value.toNat),
    ("tree", c.tree.json), ("leaf", jnat c.leaf), ("sequence", jnat c.sequence.toNat),
    ("material", matJson c.flagged c.preimages)]

/-! ## Results -/

/-- What an input spends: the output, and the tree and leaf it spends
through (none for an anchor). -/
abbrev Spent := TxOut × Option (Output × Nat)

/-- The JSON of one input of a built transaction. -/
def inputJson (r : Rule) (spent : List TxOut) (tx : Tx) (i : Nat) (via : Option (Output × Nat)) :
    Json :=
  let ctx : SpendContext := ⟨spent, i, tx⟩
  let leaf : Option Hash256 := via.bind fun (d, j) =>
    ((d.proofs r)[j]?).map fun (l, _) => tapleafHash (r.leafVersion l.kind) l.script
  let sighash (ht : UInt8) : Json :=
    match leaf with
    | some h => jopt ((sigMessage ctx h ht 0xFFFFFFFF).map (·.1))
    | none => Json.null
  Json.mkObj [("spent", outJson (spent.getD i ⟨0, scriptOf [] (by decide)⟩)),
    ("leafHash", jopt (leaf.map (·.1))), ("sighashDefault", sighash 0),
    ("sighashSingleAcp", sighash 0x83)]

/-- One vector: the builder, its arguments and its result. -/
def caseJson (r : Rule) (name builder : String) (args : List (String × Json)) (tx : Option Tx)
    (spent : List Spent) : Json :=
  let result := match tx with
    | none => Json.null
    | some t =>
      let outs := spent.map (·.1)
      Json.mkObj [("tx", jhex (Codec.encode t)), ("txid", jhex t.txid.1),
        ("weight", jnat (weight t)), ("vsize", jnat (vsize t)),
        ("inputs", Json.arr ((spent.zipIdx.map fun (sp, i) => inputJson r outs t i sp.2)).toArray)]
  Json.mkObj [("name", Json.str name), ("builder", Json.str builder),
    ("args", Json.mkObj args), ("result", result)]

/-! ## The cases of a scenario -/

namespace Scenario

variable (s : Scenario)

/-- A `spendTx` case: one coin to the payout. -/
def spendCase (name : String) (version lockTime : UInt32) (c : CoinArg) : Json :=
  let tx := spendTx s.rule version lockTime [c.coin s] [s.payOut]
  caseJson s.rule name "spend"
    [("version", jnat version.toNat), ("lockTime", jnat lockTime.toNat),
      ("coins", Json.arr #[c.json]), ("outputs", Json.arr #[outJson s.payOut])]
    tx [(txOut s.rule (c.tree.output s) c.value, some (c.tree.output s, c.leaf))]

/-- Every case of the scenario. -/
def cases : List Json := Id.run do
  let r := s.rule
  let k := s.ckeys
  let mut out := []
  -- The funding transaction.
  let fcoin := s.coin 0
  out := out ++ [caseJson r "funding" "funding"
    [("version", jnat 2), ("lockTime", jnat 0),
      ("coins", Json.arr #[CoinArg.json ⟨fcoin.prevout, s.coinValue, .wallet, s.pairLeaf,
        0xfffffffd, [], []⟩, CoinArg.json ⟨(s.coin 1).prevout, s.coinValue, .wallet,
        s.pairLeaf, 0xfffffffd, [], []⟩]),
      ("value", jnat s.fundingValue.toNat), ("change", Json.arr #[outJson s.payOut])]
    s.funding
    [(txOut r s.wallet.output s.coinValue, some (s.wallet.output, s.pairLeaf)),
      (txOut r s.wallet.output s.coinValue, some (s.wallet.output, s.pairLeaf))]]
  -- The commitment.
  let fundOut := fundingOut r s.fkeys s.fundingValue
  out := out ++ [caseJson r "commitment" "commitment"
    [("funding", pointJson s.fundingPoint), ("leaf", jnat s.pairLeaf),
      ("material", matJson [] [])]
    s.commitTx [(fundOut, some (s.fkeys.output, s.pairLeaf))]]
  -- The cooperative close.
  out := out ++ [caseJson r "close" "closing"
    [("version", jnat 2), ("lockTime", jnat 0), ("sequence", jnat 0xfffffffd),
      ("funding", pointJson s.fundingPoint), ("value", jnat s.fundingValue.toNat),
      ("leaf", jnat s.pairLeaf), ("material", matJson [] []),
      ("outputs", Json.arr #[outJson s.payOut, outJson s.payOut])]
    (closingTx r 2 0 0xfffffffd s.fkeys s.fundingPoint s.fundingValue s.pairLeaf
      (s.mat [] []) [s.payOut, s.payOut])
    [(fundOut, some (s.fkeys.output, s.pairLeaf))]]
  -- Each untrimmed entry: its second-level transaction, its PTLC claim, its
  -- revocation, and the remote node's success or timeout spend.
  let remoteKeys := [k.remoteHtlc.1, k.remotePqHtlc.1]
  for (e, i) in s.entries.zipIdx do
    match s.commitOut (.entry i) with
    | none => pure ()
    | some (prevout, value) =>
      let tree := e.tree k
      let spent : TxOut := txOut r tree value
      out := out ++ [caseJson r s!"second-level {i}" "secondLevel"
        [("entry", jnat i), ("prevout", pointJson prevout), ("hybrid", Json.bool s.hybrid),
          ("material", matJson remoteKeys s.preimages)]
        (secondLevelTx r k e prevout s.hybrid (s.mat remoteKeys s.preimages))
        [(spent, some (tree, secondLevelLeaf e s.hybrid))]]
      if e.offered then
        if let .point := e.lock then
          out := out ++ [caseJson r s!"ptlc claim {i}" "ptlcClaim"
            [("amount", jnat e.amount.toNat), ("prevout", pointJson prevout),
              ("hybrid", Json.bool s.hybrid), ("material", matJson [k.localHtlc.1] [])]
            (ptlcClaimTx r k e.amount prevout s.hybrid (s.mat [k.localHtlc.1] []))
            [(spent, some (tree, if s.hybrid then 5 else 2))]]
      out := out ++ [s.spendCase s!"revocation {i}" 2 0
        ⟨prevout, value, .entry i, s.half 0 3, 0xfffffffd, [], [s.secret]⟩]
      if e.offered then
        if let .hash _ := e.lock then
          out := out ++ [s.spendCase s!"remote success {i}" 2 0
            ⟨prevout, value, .entry i, s.half 2 3, 0, [], s.preimages⟩]
          out := out ++ [s.spendCase s!"remote success {i}, wrong preimage" 2 0
            ⟨prevout, value, .entry i, s.half 2 3, 0, [], [Tests.wrongPreimage]⟩]
      else
        let ex := UInt32.ofNat e.expiry.val
        out := out ++ [s.spendCase s!"remote timeout {i}" 2 ex
          ⟨prevout, value, .entry i, s.half 1 3, 0, [], []⟩]
        out := out ++ [s.spendCase s!"remote timeout {i}, one block early" 2 (ex - 1)
          ⟨prevout, value, .entry i, s.half 1 3, 0, [], []⟩]
        out := out ++ [s.spendCase s!"remote timeout {i}, final sequence" 2 ex
          ⟨prevout, value, .entry i, s.half 1 3, 0xffffffff, [], []⟩]
  -- `to_local`: the delayed sweep, a sweep one block short, and the
  -- revocation.
  match s.commitOut .toLocal with
  | none => pure ()
  | some (prevout, value) =>
    out := out ++ [caseJson r "to_local sweep" "toLocalSweep"
      [("version", jnat 2), ("lockTime", jnat 0), ("prevout", pointJson prevout),
        ("value", jnat value.toNat), ("hybrid", Json.bool s.hybrid),
        ("material", matJson [] []), ("output", outJson s.payOut)]
      (toLocalSweep r 2 0 k prevout value s.hybrid (s.mat [] []) s.payOut)
      [(txOut r k.toLocalOutput value, some (k.toLocalOutput, s.half 0 2))]]
    out := out ++ [s.spendCase "to_local sweep, one block short" 2 0
      ⟨prevout, value, .toLocal, s.half 0 2, UInt32.ofNat k.toSelfDelay.val - 1, [], []⟩]
    out := out ++ [s.spendCase "to_local revocation" 2 0
      ⟨prevout, value, .toLocal, s.half 1 2, 0xfffffffd, [], [s.secret]⟩]
  -- `to_remote`.
  match s.commitOut .toRemote with
  | none => pure ()
  | some (prevout, value) =>
    let p := k.toRemote
    out := out ++ [caseJson r "to_remote sweep" "toRemoteSweep"
      [("version", jnat 2), ("lockTime", jnat 0), ("sequence", jnat 0xfffffffd),
        ("prevout", pointJson prevout), ("value", jnat value.toNat),
        ("hybrid", Json.bool s.hybrid), ("material", matJson [] []),
        ("output", outJson s.payOut)]
      (toRemoteSweep r 2 0 0xfffffffd p prevout value s.hybrid (s.mat [] []) s.payOut)
      [(txOut r p.output value, some (p.output, s.pairLeaf))]]
  -- The fee-paying child.
  match s.commitOut .anchor with
  | none => pure ()
  | some (prevout, value) =>
    let c := s.coin 2
    out := out ++ [caseJson r "fee child" "feeChild"
      [("lockTime", jnat 0), ("anchor", pointJson prevout), ("anchorValue", jnat value.toNat),
        ("coin", CoinArg.json ⟨c.prevout, s.coinValue, .wallet, s.pairLeaf, 0xfffffffd, [],
          []⟩), ("output", outJson s.payOut)]
      (feeChild r 0 prevout value c s.payOut)
      [(anchorOut value, none), (txOut r s.wallet.output s.coinValue,
        some (s.wallet.output, s.pairLeaf))]]
  -- The sweep of the first second-level output after the delay.
  match s.entries.zipIdx.findSome? fun (e, i) => (s.commitOut (.entry i)).bind fun (p, _) =>
      (secondLevelTx r k e p s.hybrid (s.mat remoteKeys s.preimages)).map (·, e.amount) with
  | none => pure ()
  | some (t, amount) =>
    let prevout : OutPoint := ⟨t.txid, 0⟩
    out := out ++ [caseJson r "second-level sweep" "toLocalSweep"
      [("version", jnat 2), ("lockTime", jnat 0), ("prevout", pointJson prevout),
        ("value", jnat amount.toNat), ("hybrid", Json.bool s.hybrid),
        ("material", matJson [] []), ("output", outJson s.payOut)]
      (toLocalSweep r 2 0 k prevout amount s.hybrid (s.mat [] []) s.payOut)
      [(txOut r k.secondLevel amount, some (k.secondLevel, s.half 0 2))]]
  return out

/-- The scenario as JSON: its parameters and its cases. -/
def json : Json :=
  Json.mkObj [("name", Json.str s.name), ("rule", ruleJson s.rule),
    ("hybrid", Json.bool s.hybrid), ("funding", fundingJson s.fkeys),
    ("commit", commitJson s.ckeys), ("wallet", paymentJson s.wallet),
    ("fundingValue", jnat s.fundingValue.toNat), ("toLocal", jnat s.toLocal.toNat),
    ("toRemote", jnat s.toRemote.toNat), ("dustLimit", jnat s.dustLimit.toNat),
    ("obscured", jnat s.obscured), ("entries", Json.arr (s.entries.map entryJson).toArray),
    ("cases", Json.arr s.cases.toArray)]

end Scenario

/-! ## The scenarios -/

/-- The toy channel of `PqChain.Tx.Tests` under one of its setups. -/
def toy (name : String) (st : Tests.Setup) : Scenario where
  name := name
  rule := Tests.rule
  hybrid := st.hybrid
  fkeys := Tests.fkeys st.d1 st.d2
  ckeys := Tests.ckeys st.dh st.dx
  wallet := Tests.wallet st.dx
  coins := [fit 32 (List.replicate 32 1), fit 32 (List.replicate 32 2),
    fit 32 (List.replicate 32 3)]
  coinValue := 60000
  fundingValue := 100000
  toLocal := 50000
  toRemote := 35700
  dustLimit := 546
  obscured := 0x123456789abc
  entries := Tests.Setup.entries
  preimages := [Tests.preimage]
  secret := Tests.secret

/-- A SHRINCS key whose first byte sets its toy signature's length. -/
def genShrincs : Gen ShrincsKey := do
  let d ← pick [0, 1, 7, 20]
  pure (fit 48 (d :: (← bytes 47)))

/-- A channel drawn from the generator. -/
def genScenario (i : Nat) : Gen Scenario := do
  let p521 : Gen P521Key := do pure (fit 66 (← bytes 66))
  let secret ← bytes 32
  let delay ← pick [0, 1, 16, 144, 2016]
  let k : CommitKeys := {
    localDelayed := ← p521, revocation := ← p521, remotePayment := ← p521,
    localHtlc := ← p521, remoteHtlc := ← p521, localPqDelayed := ← genShrincs,
    remotePqRevocation := ← genShrincs, remotePqPayment := ← genShrincs,
    localPqHtlc := ← genShrincs, remotePqHtlc := ← genShrincs,
    perCommitmentHash := Tests.digest secret, toSelfDelay := lock delay }
  let preimage ← bytes 32
  let n ← below 6
  let mut entries := []
  for _ in [0:n] do
    let lk : Lock := if (← below 2) = 0 then .hash (Tests.digest preimage) else .point
    let amount ← pick [100, 330, 546, 600, 2000, 5000, 20000]
    let expiry := 500000 + (← below 100)
    entries := entries ++ [⟨(← below 2) = 0, lk, UInt64.ofNat amount, lock expiry⟩]
  pure {
    name := s!"random {i}"
    rule := if i % 3 = 2 then rule2 else Tests.rule
    hybrid := (← below 2) = 0
    fkeys := ⟨← p521, ← genShrincs, ← genShrincs⟩
    ckeys := k
    wallet := ⟨← p521, ← genShrincs⟩
    coins := [fit 32 (← bytes 32), fit 32 (← bytes 32), fit 32 (← bytes 32)]
    coinValue := UInt64.ofNat (50000 + (← below 50000))
    fundingValue := UInt64.ofNat (100000 + (← below 100000))
    toLocal := UInt64.ofNat ((← pick [0, 300, 546]) + (← below 60000))
    toRemote := UInt64.ofNat ((← pick [0, 300, 546]) + (← below 60000))
    dustLimit := UInt64.ofNat (← pick [354, 546])
    obscured := (← next).toNat % 2 ^ 48
    entries := entries
    preimages := [preimage]
    secret := secret }

/-- Every transaction vector, from a seed. -/
def all (seed : UInt64) : Json := runGen seed do
  let mut scenarios := [toy "toy ecc" Tests.eccSetup, toy "toy stateful" Tests.statefulSetup,
    toy "toy stateless" Tests.statelessSetup]
  for i in [0:6] do
    scenarios := scenarios ++ [← genScenario i]
  pure (Json.mkObj [
    ("comment", Json.str "Generated by docs/formal/chain/Vectors from PqChain.Tx; do not edit."),
    ("scenarios", Json.arr (scenarios.map Scenario.json).toArray)])

end Vectors.Tx
