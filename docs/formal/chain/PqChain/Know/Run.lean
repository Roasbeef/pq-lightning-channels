import PqChain.Know.Who
import PqChain.Ecc.Tests
import PqChain.Shrincs.Closing

/-!
  # The state machine run on libp521, from each party's view

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain.Flow.Tests` runs the machine with toy signatures, and
  `PqChain.Ecc.Tests` builds and checks single transactions with
  libp521's P-521 signatures. This module runs the machine itself,
  `fire` step by step, with the signing material of each party computed
  from its view (`View.material`) by libp521's signer, under a rule whose
  verification is libp521's P-521 verifier and the reference SHRINCS
  verifier (`Real`). It is checked by `#guard`.

  **The run.** Node A's commitment of `PqChain.Ecc.Tests`, with six
  entries, is published through `funding_ecc` with a MuSig2 signature of
  the two funding keys. From that published state the run takes every
  output, each by the party `PqChain.Know.Who` names and with that party's
  view only:

  | Output | Who | Step |
  |---|---|---|
  | `to_local` | A | `sweepLocal`, sequence `to_self_delay` |
  | `to_remote` | B | `sweepRemote` |
  | offered HTLC 1 | B | `remoteSuccess` with the preimage |
  | offered HTLC 2 | A | `secondLevel` (HTLC-timeout) with B's signature, then `sweepLocal` of its output |
  | received HTLC 1 | B | `remoteTimeout` at `cltv_expiry` |
  | received HTLC 2 | A | `secondLevel` (HTLC-success) with the preimage and B's signature, then `sweepLocal` |
  | offered PTLC | B | `ptlcClaim` with A's pre-signature completed, then `sweepRemote` of its output |
  | received PTLC | A | `secondLevel` (PTLC-success) with B's pre-signature completed, then `sweepLocal` |
  | anchor | A | `bump`, with a wallet coin A holds the key of |

  A second run publishes the same commitment after A revoked it, and B,
  holding its revocation basepoint secret and A's revealed per-commitment
  secret, takes every output but `to_remote` and the anchor through the
  revocation leaves. B's view holds no revocation private key: the
  material derives it (`View.p521Secrets`).

  **What is not real.** Every leaf spent is an ECC leaf, so the SHRINCS
  verifier is never called: real SHRINCS signing in the interpreter is too
  slow for `#guard` (`PqChain.Shrincs.Run` runs it in a compiled
  executable). The counterparty signatures are made on `SIGHASH_DEFAULT`,
  not on `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` as HT6 asks; the rule
  accepts both. The hash to a scalar is `PqChain.Ecc.Tests.testHash`,
  since open point 3 of appendix B is not decided.
-/

namespace PqChain.Know.Run

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChain.Tx.Tests PqChain.Flow PqChain.Ecc PqChain.Ecc.Tests
open P521.Spec (shake compressed be base preSign)

/-- The rule: `PqChain.Tx.Tests`' rule with libp521's P-521 verifier and
the reference SHRINCS verifier under `pqsig`'s context string. -/
def runRule : Rule :=
  { Tx.Tests.rule with schemes := Ecc.schemes (PqChain.Shrincs.shrincsVerifier PqChain.Shrincs.pqsigContext) }

/-- The rule's verification is the real schemes'. -/
theorem runRule_real : Real runRule PqChain.Shrincs.pqsigContext := ⟨rfl, rfl⟩

/-! ## The commitment -/

/-- Preimages of the four HTLCs. -/
def pre1 : List UInt8 := List.replicate 32 0xa1
/-- The second preimage. -/
def pre2 : List UInt8 := List.replicate 32 0xa2
/-- The third preimage. -/
def pre3 : List UInt8 := List.replicate 32 0xa3
/-- The fourth preimage. -/
def pre4 : List UInt8 := List.replicate 32 0xa4

/-- The adaptor scalar of the received PTLC. -/
def scalarR : Nat := 0x4004

/-- The expiry of every entry, a block height. -/
def expiry : LockValue := ⟨500020, by decide⟩

/-- The six entries of node A's commitment, with distinct amounts. -/
def entries : List Entry :=
  [⟨true, .hash (digest pre1), 5000, expiry⟩, ⟨true, .hash (digest pre2), 6000, expiry⟩,
    ⟨false, .hash (digest pre3), 7000, expiry⟩, ⟨false, .hash (digest pre4), 8000, expiry⟩,
    ⟨true, .point, 9000, expiry⟩, ⟨false, .point, 10000, expiry⟩]

/-- Node A's commitment 0, with the six entries. -/
def commitment : Option Commitment := do
  let c ← Ecc.Tests.commitment
  pure { c with toLocal := 30000, toRemote := 20000, entries := entries }

/-- The commitment transaction, through `funding_ecc` with a MuSig2
signature. -/
def commitTx : Option Tx := do
  (← commitment).tx runRule 0 (realMat .ecc .plain [])

/-- The published state: the commitment's outputs, nothing spent. -/
def published : Option State := do
  let c ← commitment
  let t ← commitTx
  pure ⟨.published (c.slots runRule t.txid), []⟩

/-! ## The views -/

/-- A secret scalar as libp521's 66-byte string. -/
def sk (d : Nat) : List UInt8 := (be 66 d).toList

/-- Node A's HTLC private key for commitment 0. -/
def htlcPrivA : Nat := derivePrivJ testHash htlcA pointA

/-- Node B's HTLC private key for commitment 0. -/
def htlcPrivB : Nat := derivePrivJ testHash htlcB pointA

/-- Node A's wallet secret. -/
def walletA : Nat := 0x1009

/-- The wallet coin node A spends in the fee-paying child. -/
def walletKeys : PaymentKeys := ⟨⟨(be 66 (base walletA).x).toList, by simp [be]⟩, qk 1 99⟩

/-- A spend context of a one-input transaction, without its witnesses. -/
def ctxOf (version lockTime : UInt32) (p : InputPlan) (outputs : List TxOut) :
    Option SpendContext := do
  let body ← unsignedBody version lockTime [p] outputs
  let tx ← Tx.legacy? body
  pure ⟨[p.spent], 0, tx⟩

/-- The signature hash of a leaf on a one-input transaction. -/
def msgOf (version lockTime : UInt32) (p : InputPlan) (outputs : List TxOut) (l : Leaf) :
    Option (List UInt8) := do
  (← Output.leafSighash runRule (← ctxOf version lockTime p outputs) l).bytes

/-- No material: the signature hash does not read the witness. -/
def noMat : Mat := fun _ _ => ⟨fun _ => none, []⟩

/-- The plan of a second-level transaction of an entry. -/
def secondPlan (prevout : OutPoint) (e : Entry) : InputPlan :=
  spendPlan runRule (e.tree keys) (secondLevelLeaf e false) prevout 0 e.amount noMat

/-- The signature hash of an entry's second-level transaction. -/
def secondMsg (prevout : OutPoint) (e : Entry) : Option (List UInt8) :=
  msgOf 3 (if e.offered then UInt32.ofNat e.expiry.1 else 0) (secondPlan prevout e)
    [txOut runRule keys.secondLevel e.amount] (secondLeaf keys e false)

/-- The signature hash of the PTLC-claim transaction. -/
def claimMsg (prevout : OutPoint) (amount : UInt64) : Option (List UInt8) :=
  msgOf 3 0 (spendPlan runRule keys.offeredPtlc 2 prevout 0 amount noMat)
    [txOut runRule keys.toRemote.output amount] keys.claimEcc

/-- The outpoint of the commitment's output for an entry, by its amount. -/
def entryPoint (amount : UInt64) : Option OutPoint := do
  let s ← published
  let slot ← s.slots.find? fun slot => match slot.kind with
    | .entry _ e => e.amount == amount
    | _ => false
  pure slot.outpoint

/-- What node B hands node A with `commitment_signed`: its signatures on
the HTLC-timeout and HTLC-success transactions, and its adaptor
pre-signature on the PTLC-success transaction, under the received PTLC's
point. -/
def fromB : Option (List (List UInt8 × List UInt8) × List (List UInt8 × P521.Bytes)) := do
  let e2 ← entries[1]?
  let e4 ← entries[3]?
  let e6 ← entries[5]?
  let m2 ← secondMsg (← entryPoint 6000) e2
  let m4 ← secondMsg (← entryPoint 8000) e4
  let m6 ← secondMsg (← entryPoint 10000) e6
  let s2 ← sign (sk htlcPrivB) m2 aux
  let s4 ← sign (sk htlcPrivB) m4 aux
  let p6 ← preSign shake (be 66 htlcPrivB) m6.toArray aux.toArray (compressed scalarR)
  pure ([(keys.remoteHtlc.1, s2), (keys.remoteHtlc.1, s4)], [(keys.remoteHtlc.1, p6)])

/-- What node A hands node B: its adaptor pre-signature on the PTLC-claim
transaction, under the offered PTLC's point. -/
def fromA : Option (List UInt8 × P521.Bytes) := do
  let m ← claimMsg (← entryPoint 9000) 9000
  let p ← preSign shake (be 66 htlcPrivA) m.toArray aux.toArray paymentPoint
  pure (keys.localHtlc.1, p)

/-- **Node A's view**: its delayed, HTLC and wallet secrets, the preimages
of the HTLCs it was offered, the received PTLC's adaptor scalar, and what
node B handed it. -/
def viewA : View :=
  let (sigs, preSigs) := fromB.getD ([], [])
  ⟨⟨[sk (derivePrivJ testHash delayA pointA), sk htlcPrivA, sk walletA], aux, [], [revA],
      [pre4], [scalarR]⟩,
    ⟨sigs, preSigs, [], []⟩⟩

/-- **Node B's view**, before A revokes: its payment and HTLC secrets, its
revocation basepoint secret, the preimage of the HTLC it was offered, the
offered PTLC's adaptor scalar, and A's pre-signature. -/
def viewB : View :=
  ⟨⟨[sk payB, sk htlcPrivB], aux, [], [revB], [pre1], [paymentScalar]⟩,
    ⟨[], fromA.toList, [], []⟩⟩

/-- **Node B's view after A revoked commitment 0**: A's per-commitment
secret received. -/
def viewBRevoked : View :=
  { viewB with received := { viewB.received with secrets := [secretA] } }

/-- A view's material under the run's rule. -/
def mat (v : View) : Mat := v.material testHash PqChain.Shrincs.pqsigContext runRule

/-! ## Running -/

/-- The index of the first unspent output that `p` selects. -/
def idx (s : State) (p : Kind → Bool) : Nat := s.slots.findIdx (p ·.kind)

/-- Whether an output is an entry of an amount. -/
def isEntry (amount : UInt64) : Kind → Bool
  | .entry _ e => e.amount == amount
  | _ => false

/-- Whether an output is a `to_local` tree of an amount. -/
def isLocal (amount : UInt64) : Kind → Bool
  | .toLocal _ v => v == amount
  | _ => false

/-- Whether an output is a `to_remote` tree of an amount. -/
def isRemote (amount : UInt64) : Kind → Bool
  | .toRemote _ v => v == amount
  | _ => false

/-- Whether an output is the anchor. -/
def isAnchor : Kind → Bool
  | .anchor _ => true
  | _ => false

/-- Runs steps that read the state to find their output. -/
def runDyn (s : State) : List (State → Action) → Option (List Move × State)
  | [] => some ([], s)
  | a :: as => do
    let m ← fire runRule s (a s)
    let (ms, s') ← runDyn (s.after m) as
    pure (m :: ms, s')

/-- A wallet output of an amount. -/
def payTo (value : UInt64) : TxOut := txOut runRule walletKeys.output value

/-- The wallet coin of the fee-paying child. -/
def coin : Tx.Coin := ⟨⟨99, 0⟩, 50000, walletKeys.output, 0, 0, mat viewA⟩

/-- **The honest resolution**: each output taken by the party `Who` names. -/
def honest : List (State → Action) :=
  [fun s => .sweepLocal (idx s (isLocal 30000)) 2 0 false (mat viewA) (payTo 29000),
   fun s => .sweepRemote (idx s (isRemote 20000)) 2 0 0 false (mat viewB) (payTo 19000),
   fun s => .remoteSuccess (idx s (isEntry 5000)) 2 0 0 false (mat viewB) (payTo 4000),
   fun s => .secondLevel (idx s (isEntry 6000)) false (mat viewA),
   fun s => .remoteTimeout (idx s (isEntry 7000)) 2 500020 0 false (mat viewB) (payTo 6000),
   fun s => .secondLevel (idx s (isEntry 8000)) false (mat viewA),
   fun s => .ptlcClaim (idx s (isEntry 9000)) false (mat viewB),
   fun s => .secondLevel (idx s (isEntry 10000)) false (mat viewA),
   fun s => .sweepLocal (idx s (isLocal 6000)) 2 0 false (mat viewA) (payTo 5000),
   fun s => .sweepLocal (idx s (isLocal 8000)) 2 0 false (mat viewA) (payTo 7000),
   fun s => .sweepLocal (idx s (isLocal 10000)) 2 0 false (mat viewA) (payTo 9000),
   fun s => .sweepRemote (idx s (isRemote 9000)) 2 0 0 false (mat viewB) (payTo 8000),
   fun s => .bump (idx s isAnchor) 0 coin (payTo 49000)]

/-- **The revoked commitment punished**: B takes `to_local` and every entry
through the revocation leaves, then sweeps `to_remote`; A bumps. -/
def punished : List (State → Action) :=
  (([30000] : List UInt64).map fun v => fun s =>
      .punish (idx s (isLocal v)) 2 0 0 false (mat viewBRevoked) (payTo (v - 1000))) ++
  (([5000, 6000, 7000, 8000, 9000, 10000] : List UInt64).map fun v => fun s =>
      .punish (idx s (isEntry v)) 2 0 0 false (mat viewBRevoked) (payTo (v - 1000))) ++
  [fun s => .sweepRemote (idx s (isRemote 20000)) 2 0 0 false (mat viewB) (payTo 19000),
   fun s => .bump (idx s isAnchor) 0 coin (payTo 49000)]

/-- Whether every input of a move's transaction is accepted by the
consensus rule and the base-layer rule, with every flag set. -/
def accepted (m : Move) : Bool :=
  match m.tx with
  | some t => (List.range (m.prevouts runRule).length).all fun i =>
      accepts runRule (m.prevouts runRule) i t
  | none => true

/-- Whether every channel output a move spends is an output of an earlier
transaction, the commitment transaction included. -/
def lineage : List Move → List Tx → Bool
  | [], _ => true
  | m :: ms, earlier =>
    (m.spends.all fun slot => earlier.any fun t =>
      t.txid == slot.outpoint.txid &&
        t.body.outputs.val[slot.outpoint.vout.toNat]? == some (slot.kind.txOut runRule)) &&
    lineage ms (m.tx.toList ++ earlier)

/-- **A resolution**: from the published commitment, the steps are a run of
the machine that leaves no channel output unspent, of the given number of
transactions, each input accepted, each spent output an output of the
commitment or of an earlier step. -/
def resolves (steps : List (State → Action)) (transactions : Nat) : Bool :=
  match published, commitTx with
  | some s, some c =>
    match runDyn s steps with
    | some (ms, final) =>
      final.slots.isEmpty && (ms.filterMap (·.tx)).length == transactions &&
        ms.all accepted && lineage ms [c]
    | none => false
  | _, _ => false

-- The commitment transaction is accepted for the funding output.
#guard match fundingOutput, commitTx with
  | some out, some t => accepts runRule [out] 0 t
  | _, _ => false

-- The counterparties' signatures and pre-signatures exist.
#guard fromB.isSome && fromA.isSome

-- Each honest step is taken by the party `PqChain.Know.Who` names, with
-- that party's view, and the commitment is resolved in 13 transactions.
#guard resolves honest 13

-- After the revocation, B takes `to_local` and every entry with the
-- revocation key it derives from A's secret.
#guard resolves punished 9

/-- The punishment of `to_local` by a view, from the published state. -/
def punishLocal (v : View) : Option Move := do
  let s ← published
  fire runRule s (.punish (idx s (isLocal 30000)) 2 0 0 false (mat v) (payTo 29000))

-- Before A reveals its secret, B's view cannot take `to_local` through the
-- revocation leaf: the material has no candidate for the revocation key.
#guard (punishLocal viewB).isNone
#guard (punishLocal viewBRevoked).isSome

-- A's view cannot take B's `to_remote`, and B's view can, from the same
-- state and at the same index.
#guard (do
  let s ← published
  fire runRule s (.sweepRemote (idx s (isRemote 20000)) 2 0 0 false (mat viewA) (payTo 19000))
  ).isNone
#guard (do
  let s ← published
  fire runRule s (.sweepRemote (idx s (isRemote 20000)) 2 0 0 false (mat viewB) (payTo 19000))
  ).isSome

-- Without B's signature, A cannot take its offered HTLC to the second
-- level.
#guard (do
  let s ← published
  let v : View := { viewA with received := { viewA.received with sigs := [] } }
  fire runRule s (.secondLevel (idx s (isEntry 6000)) false (mat v))).isNone
#guard (do
  let s ← published
  fire runRule s (.secondLevel (idx s (isEntry 6000)) false (mat viewA))).isSome

-- A sweep of `to_local` whose version is 1 has no witness: the delay is
-- not met.
#guard (do
  let s ← published
  fire runRule s (.sweepLocal (idx s (isLocal 30000)) 1 0 false (mat viewA) (payTo 29000))
  ).isNone

end PqChain.Know.Run
