import PqChain.Tx.Tests
import PqChain.Shrincs.Schemes
import PqChain.Shrincs.Closing
/-!
  # A channel run with real SHRINCS signatures

  `PqChain.Tx.Tests` runs the channel's transactions with toy signature
  schemes. This module runs them again with the SHRINCS half real: every
  SHRINCS signature is made by btclean's model of btcd's signer
  (`LayoutKey.sign`) from a key generated from a fixed seed, and checked by
  the base-layer rule with btclean's transcription of the SHRINCS reference
  (`shrincsSchemes`). P-521 stays the toy scheme of `PqChain.Tx.Tests`.
  The functions here are run by `lake exe pqchain-shrincs` (`ShrincsMain`),
  not by `#guard`: kernel and interpreter evaluation of SHA-256 over whole
  trees is too slow.

  **The keys are small.** The spec's keys have trees of depth 20 (funding),
  7 (HTLC) and 1 (fixed); generating a key computes its whole tree, so the
  run uses depth 2 for the funding keys' commitment leaves, with two closing
  leaves (`closingLayout 2 2`, the layout of `pqsig`'s
  `GenerateKeyWithClosing`), and for every other key a tree with one leaf
  for each signature it makes in the run (`layoutOf`). The verifier does not
  see the layout, and the sizes of the spec's depths are proved in
  `PqChain.Shrincs.Sizes`. The funding keys are `ModeBoth` keys; the others
  are stateful-only, which skips the SLH-DSA root that key generation would
  otherwise compute, and makes a signature by one of them at a place the
  schedule does not name fail rather than fall back to the stateless path.
  The funding keys have both paths, so for them it would fall back.

  **Every key signs at successive leaves.** The oracle a `Keyring` holds
  sees a key and a message, not a state counter, so the counter comes from
  where the signature is made. `uses` is the schedule: for each key, the
  places it signs (`Site`, one input of one transaction) in the order of its
  counters. Each place's keyring (`tableAt`) gives each key the counter the
  schedule names there. The `#guard`s below check that no key has a counter
  at two places, that each key's counters are successive, and that each
  counter selects a leaf of the key's layout; `leafId_injective` turns
  distinct counters of a key into distinct one-time leaves, and the run
  checks that no two keys share their leaves' seeds (`distinctLeaves`). The
  guards check the schedule, not that each transaction is built with its
  own place: two transactions built with one `Site` would share counters,
  which no check here would see. The
  funding keys sign a hand-made spend at commitment leaf 2, the commitment
  at commitment leaf 3 and the cooperative close at closing leaf 0 (counter
  `2 ^ 2 + 0`); the HTLC keys sign the second-level transaction of the
  `i`-th HTLC output at leaf `i` (rules KY8 and KY10).

  What the run checks (`report`):
  - every intended spend of `PqChain.Tx.Tests.Setup.allAccepted` through a
    hybrid leaf, built and accepted with real signatures;
  - a cooperative close in which the second funding key signs statelessly;
  - the closing signature in the closing transaction passes
    `verifyClosing` and fails `verifyCommitment` at every height, and the
    commitment signature in the commitment transaction the reverse;
  - a hand-made spend of the funding output whose first SHRINCS funding
    signature is made by another key, and one whose signature has one byte
    changed, are refused;
  - no two keys share the seeds their one-time leaves are derived from.
-/

namespace PqChain.Shrincs.Run

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open BtcLean.Shrincs PqChain.Script PqChain.Tx PqChain.Tx.Tests

/-- A 48-byte seed from a label, as `gen/shrincs` derives one:
`sha256(label) ‖ sha256(sha256(label))[:16]`. -/
def seedOf (label : String) : List UInt8 :=
  let h := Sha256.sha256 (label.toList.map fun c => c.toNat.toUInt8)
  h ++ (Sha256.sha256 h).take 16

/-- The verification parameters: the toy P-521 scheme of
`PqChain.Tx.Tests` and btclean's SHRINCS verification under `pqsig`'s
context string. -/
def schemes : SigSchemes :=
  shrincsSchemes (fun key msg sig => sig == toy521 key msg) pqsigContext

/-- The rule of `PqChain.Tx.Tests` with real SHRINCS verification. -/
def rule : Rule where
  schemes := schemes
  witnessVersion := 2
  eccLeafVersion := 0xc2
  pqcLeafVersion := 0xc4
  eccDisabled := false
  two_le_witnessVersion := by decide
  witnessVersion_le := by decide
  leafVersion_ne := by decide

/-- **The standing hypothesis of the spend theorems holds** of the rule with
real SHRINCS verification, with every flag set. -/
theorem active : Active rule Flags.all := ⟨rfl, rfl, shrincsItemSize rfl⟩

/-- The SHRINCS keys of one channel and its wallet. -/
structure Keys where
  /-- The first funding key, with closing leaves. -/
  f1 : LayoutKey
  /-- The second funding key, with closing leaves. -/
  f2 : LayoutKey
  /-- The local node's HTLC key. -/
  localHtlc : LayoutKey
  /-- The remote node's HTLC key. -/
  remoteHtlc : LayoutKey
  /-- The local node's delayed key. -/
  localDelayed : LayoutKey
  /-- The remote node's revocation key. -/
  remoteRevocation : LayoutKey
  /-- The remote node's payment key. -/
  remotePayment : LayoutKey
  /-- The wallet's key. -/
  wallet : LayoutKey

/-- The depth of the funding keys' commitment leaves in the run. -/
def fundingDepth : Nat := 2

/-- The number of closing leaves of the funding keys in the run. -/
def closingLeaves : Nat := 2

/-- The commitment number the funding keys sign the commitment at. -/
def commitmentNumber : Nat := 3

/-- The commitment number the funding keys sign the hand-made spend of the
funding output at. -/
def handMadeNumber : Nat := 2

/-- The state counter of closing leaf 0. -/
def closingCounter : Nat := 2 ^ fundingDepth + 0

/-- The keys of the run, by role. -/
inductive KeyRole where
  /-- The first funding key. -/
  | f1
  /-- The second funding key. -/
  | f2
  /-- The local node's HTLC key. -/
  | localHtlc
  /-- The remote node's HTLC key. -/
  | remoteHtlc
  /-- The local node's delayed key. -/
  | localDelayed
  /-- The remote node's revocation key. -/
  | remoteRevocation
  /-- The remote node's payment key. -/
  | remotePayment
  /-- The wallet's key. -/
  | wallet
  deriving DecidableEq, Repr

/-- Every role. -/
def roles : List KeyRole :=
  [.f1, .f2, .localHtlc, .remoteHtlc, .localDelayed, .remoteRevocation, .remotePayment, .wallet]

/-- Where a SHRINCS signature is made in the run: one input of one
transaction. -/
inductive Site where
  /-- The funding transaction's inputs, and the fee-paying child's wallet
  input. -/
  | coin (n : Nat)
  /-- The hand-made spend of the funding output (`refusals`). -/
  | handMade
  /-- The commitment transaction. -/
  | commitment
  /-- The cooperative close. -/
  | close
  /-- The second-level transaction of the `i`-th HTLC output. -/
  | second (i : Nat)
  /-- The PTLC-claim transaction. -/
  | claim
  /-- The remote node's direct spends of the HTLC and PTLC outputs. -/
  | remoteSuccess | remoteTimeoutHtlc | remoteTimeoutPtlc
  /-- The sweeps of `to_local` and `to_remote`. -/
  | toLocalDelay | toRemote
  /-- The revocation spends. -/
  | revokeToLocal | revokeOfferedHtlc | revokeOfferedPtlc
  /-- The spends of the second-level output: after the delay, and by
  revocation. -/
  | secondSweep | secondRevoke
  deriving DecidableEq, Repr

/-- **The schedule**: for each key, the places it signs and the counter it
signs each at, in the order of the counters. -/
def uses : KeyRole → List (Site × Nat)
  | .f1 | .f2 => [(.handMade, handMadeNumber), (.commitment, commitmentNumber),
      (.close, closingCounter)]
  | .localHtlc | .remoteHtlc => (List.range 4).map fun i => (.second i, i)
  | .localDelayed => [(.toLocalDelay, 0), (.secondSweep, 1)]
  | .remoteRevocation => [(.revokeToLocal, 0), (.revokeOfferedHtlc, 1), (.revokeOfferedPtlc, 2),
      (.secondRevoke, 3)]
  | .remotePayment => [(.toRemote, 0), (.remoteSuccess, 1), (.remoteTimeoutHtlc, 2),
      (.remoteTimeoutPtlc, 3), (.claim, 4)]
  | .wallet => [(.coin 1, 0), (.coin 2, 1), (.coin 3, 2)]

/-- Each key's layout: the funding keys' closing layout, and for the others a
tree with exactly one leaf for each signature the schedule gives it, a
balanced tree when that number is a power of two and an unbalanced chain
otherwise. -/
def layoutOf : KeyRole → BtcLean.Shrincs.Layout
  | .f1 | .f2 => closingLayout fundingDepth closingLeaves
  | .localHtlc | .remoteHtlc | .remoteRevocation => .balanced 2
  | .localDelayed => .balanced 1
  | .remotePayment => .unbalanced 4
  | .wallet => .unbalanced 2

/-- The counter a key signs at in a place, if the schedule names one. -/
def counterAt (r : KeyRole) (s : Site) : Option Nat := ((uses r).find? (·.1 == s)).map (·.2)

/- **No key has a counter at two places.** -/
#guard (roles.flatMap fun r => (uses r).map fun e => (r, e.2)).Nodup
/- No key signs twice in one place. -/
#guard roles.all fun r => ((uses r).map (·.1)).Nodup
/- **Each key's counters are successive**: from 0, or from the hand-made
spend's commitment leaf for the funding keys. -/
#guard roles.all fun r =>
  let cs := (uses r).map (·.2)
  cs == List.range' (cs.headD 0) cs.length
/- **Each counter selects a leaf of the key's layout**, so no signature
falls back to the stateless path. -/
#guard roles.all fun r => (uses r).all fun e => ((layoutOf r).leaf e.2).isSome
/- The funding keys sign the commitments at commitment leaves and the close
at closing leaf 0. -/
#guard handMadeNumber < 2 ^ fundingDepth && commitmentNumber < 2 ^ fundingDepth &&
  closingCounter == 2 ^ fundingDepth + 0
/- Each layout other than the funding keys' has exactly one leaf for each
signature the schedule gives it. -/
#guard roles.all fun r => r == .f1 || r == .f2 || (layoutOf r).last + 1 == (uses r).length

/-- The keys, from seeds labelled by role. -/
def Keys.generate : Option Keys := do
  let fund label := LayoutKey.generate (seedOf label) (layoutOf .f1) .both
  let key label r := LayoutKey.generate (seedOf label) (layoutOf r) .statefulOnly
  pure ⟨← fund "run/funding/1", ← fund "run/funding/2", ← key "run/htlc/local" .localHtlc,
    ← key "run/htlc/remote" .remoteHtlc, ← key "run/delayed/local" .localDelayed,
    ← key "run/revocation/remote" .remoteRevocation, ← key "run/payment/remote" .remotePayment,
    ← key "run/wallet" .wallet⟩

/-- A generated key's public key as the script's 48-byte key. -/
def pub (k : LayoutKey) : ShrincsKey :=
  if h : k.pubkey.length = 48 then ⟨k.pubkey, h⟩ else ⟨List.replicate 48 0, by simp⟩

/-- Who signs for a key, and at which counter (`none`: statelessly). -/
abbrev Table := List (LayoutKey × Option Nat)

/-- The SHRINCS oracle of a table: the signature of the key whose public key
is asked for, under `pqsig`'s context string. -/
def oracle (t : Table) (key msg : List UInt8) : Option (List UInt8) :=
  match t.find? (fun e => e.1.pubkey == key) with
  | some (k, ctr) =>
    match k.sign msg pqsigContext ctr with
    | .ok sig => some sig
    | .error _ => none
  | none => none

/-- A keyring with the toy P-521 oracle and a table's SHRINCS oracle,
signing with `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` for the listed keys. -/
def ring (t : Table) (flagged : List (List UInt8)) : Keyring :=
  ⟨⟨fun key msg => some (toy521 key msg), oracle t⟩,
    fun key => if flagged.contains key then singleAcp else 0⟩

namespace Keys

variable (K : Keys)

/-- The key of a role. -/
def key : KeyRole → LayoutKey
  | .f1 => K.f1
  | .f2 => K.f2
  | .localHtlc => K.localHtlc
  | .remoteHtlc => K.remoteHtlc
  | .localDelayed => K.localDelayed
  | .remoteRevocation => K.remoteRevocation
  | .remotePayment => K.remotePayment
  | .wallet => K.wallet

/-- The table of a place: every key at the counter the schedule names
there, and with none named, statelessly, which a stateful-only key
refuses. -/
def tableAt (s : Site) : Table := roles.map fun r => (K.key r, counterAt r s)

/-- The table for the cooperative close: the funding keys at closing leaf
0, or the second statelessly. -/
def closeTable (stateless : Bool) : Table :=
  [(K.f1, counterAt .f1 .close), (K.f2, if stateless then none else counterAt .f2 .close)]

/-- **No two keys share the seeds of their one-time leaves**, so a leaf of
one is never a leaf of another (`leafId` holds both seeds). With the
`#guard`s on the schedule and `leafId_injective`, no one-time leaf of the
run signs twice. -/
def distinctLeaves : Bool :=
  ((roles.map K.key).map fun k => (k.leafSeed, k.pkSeed)).Nodup

/-- Material from a table, the keys to flag and some secrets. -/
def mat (t : Table) (flagged preimages : List (List UInt8)) : Mat :=
  fun ctx l => (ring t flagged).material rule preimages ctx l

/-- The funding keys, with the toy P-521 aggregate key. -/
def fkeys : FundingKeys := ⟨pk 1, pub K.f1, pub K.f2⟩

/-- The keys of the commitment. -/
def ckeys : CommitKeys where
  localDelayed := pk 10
  revocation := pk 11
  remotePayment := pk 12
  localHtlc := pk 13
  remoteHtlc := pk 14
  localPqDelayed := pub K.localDelayed
  remotePqRevocation := pub K.remoteRevocation
  remotePqPayment := pub K.remotePayment
  localPqHtlc := pub K.localHtlc
  remotePqHtlc := pub K.remoteHtlc
  perCommitmentHash := digest secret
  toSelfDelay := ⟨144, by decide⟩

/-- The wallet's keys. -/
def walletKeys : PaymentKeys := ⟨pk 30, pub K.wallet⟩

/-- An output paying the wallet. -/
def payOut : TxOut := txOut rule K.walletKeys.output 1000

/-- Whether input `i` of a transaction is accepted. -/
def acc (spent : List TxOut) (i : Nat) (tx : Tx) : Bool := accepts rule spent i tx

/-- A wallet coin, spent through its hybrid leaf. -/
def coin (n : Nat) : PqChain.Tx.Coin :=
  ⟨⟨OfNat.ofNat n, 0⟩, 60000, K.walletKeys.output, 1, 0xfffffffd, mat (K.tableAt (.coin n)) [] []⟩

/-- The output a wallet coin spends. -/
def coinOut : TxOut := txOut rule K.walletKeys.output 60000

/-- The funding transaction. -/
def funding : Option Tx :=
  fundingTx rule 2 0 [K.coin 1, K.coin 2] K.fkeys 100000 [K.payOut]

/-- The funding output. -/
def fundingOutput : TxOut := fundingOut rule K.fkeys 100000

/-- The commitment state, with the entries of `PqChain.Tx.Tests`. -/
def commitment (entries : List Entry) : Option Commitment := do
  let f ← K.funding
  pure {
    keys := K.ckeys
    fundingKeys := K.fkeys
    funding := ⟨f.txid, 0⟩
    fundingValue := 100000
    toLocal := 50000
    toRemote := 35700
    dustLimit := 546
    entries := entries
    obscured := 0x123456789abc }

/-- The commitment transaction, signed by the funding keys with a table. -/
def commitTxWith (t : Table) : Option Tx := do
  (← K.commitment Setup.entries).tx rule 1 (mat t [] [])

/-- The commitment transaction. -/
def commitTx : Option Tx := K.commitTxWith (K.tableAt .commitment)

/-- The outpoint and output of the commitment with a role. -/
def commitOut (role : Role) : Option (OutPoint × TxOut) := do
  let c ← K.commitment Setup.entries
  let t ← K.commitTx
  let i ← c.indexOf rule role
  let out ← t.body.outputs.val[i]?
  pure (⟨t.txid, UInt32.ofNat i⟩, out)

/-- The second-level transaction of an entry, and the output it spends. -/
def second (index : Nat) : Option (Tx × TxOut) := do
  let e ← Setup.entries[index]?
  let (prevout, out) ← K.commitOut (.entry index)
  let t ← secondLevelTx rule K.ckeys e prevout true
    (mat (K.tableAt (.second index)) [K.ckeys.remoteHtlc.1, K.ckeys.remotePqHtlc.1] [preimage])
  pure (t, out)

/-- The PTLC-claim transaction of the offered PTLC. -/
def claim : Option (Tx × TxOut) := do
  let (prevout, out) ← K.commitOut (.entry 2)
  let t ← ptlcClaimTx rule K.ckeys 4000 prevout true
    (mat (K.tableAt .claim) [K.ckeys.localHtlc.1] [])
  pure (t, out)

/-- A one-input spend of a commitment output through a leaf. -/
def sweep (site : Site) (role : PqChain.Tx.Role) (tree : Output) (leaf : Nat)
    (lockTime sequence : UInt32) (preimages : List (List UInt8)) : Option (Tx × TxOut) := do
  let (prevout, out) ← K.commitOut role
  let t ← spendTx rule 2 lockTime
    [⟨prevout, out.value, tree, leaf, sequence, mat (K.tableAt site) [] preimages⟩] [K.payOut]
  pure (t, out)

/-- The sweep of `to_local` after the delay. -/
def toLocalDelay : Option (Tx × TxOut) := do
  let (prevout, out) ← K.commitOut .toLocal
  let t ← toLocalSweep rule 2 0 K.ckeys prevout out.value true (mat (K.tableAt .toLocalDelay) [] [])
    K.payOut
  pure (t, out)

/-- The sweep of `to_remote`. -/
def toRemote : Option (Tx × TxOut) := do
  let (prevout, out) ← K.commitOut .toRemote
  let t ← toRemoteSweep rule 2 0 0xfffffffd K.ckeys.toRemote prevout out.value true
    (mat (K.tableAt .toRemote) [] []) K.payOut
  pure (t, out)

/-- The fee-paying child, with the two outputs it spends. -/
def child : Option (Tx × List TxOut) := do
  let (prevout, out) ← K.commitOut .anchor
  let t ← feeChild rule 0 prevout out.value (K.coin 3) K.payOut
  pure (t, [out, K.coinOut])

/-- The cooperative close, signed at the closing leaves, the second funding
key statelessly if asked. -/
def close (stateless : Bool) : Option Tx := do
  let c ← K.commitment []
  closingTx rule 2 0 0xfffffffd c.fundingKeys c.funding c.fundingValue 1
    (mat (K.closeTable stateless) [] []) [K.payOut, K.payOut]

/-- Whether a one-input transaction is accepted. -/
def good (r : Option (Tx × TxOut)) : Bool :=
  match r with
  | some (t, out) => acc [out] 0 t
  | none => false

/-- The checks of `PqChain.Tx.Tests.Setup.allAccepted` through hybrid
leaves, each with its name. -/
def spends : List (String × Bool) :=
  let k := K.ckeys
  [("funding input 0", match K.funding with
      | some t => acc [K.coinOut, K.coinOut] 0 t | none => false),
    ("funding input 1", match K.funding with
      | some t => acc [K.coinOut, K.coinOut] 1 t | none => false),
    ("commitment", match K.commitTx with
      | some t => acc [K.fundingOutput] 0 t | none => false),
    ("cooperative close", match K.close false with
      | some t => acc [K.fundingOutput] 0 t | none => false),
    ("cooperative close, one stateless signature", match K.close true with
      | some t => acc [K.fundingOutput] 0 t | none => false),
    ("HTLC-timeout, offered HTLC", good (K.second 0)),
    ("HTLC-success, received HTLC", good (K.second 1)),
    ("PTLC-timeout, offered PTLC", good (K.second 2)),
    ("PTLC-success, received PTLC", good (K.second 3)),
    ("PTLC claim", good K.claim),
    ("remote success, offered HTLC",
      good (K.sweep .remoteSuccess (.entry 0) (k.offeredHtlc (digest preimage)) 5 0 0
        [preimage])),
    ("remote timeout, received HTLC",
      good (K.sweep .remoteTimeoutHtlc (.entry 1)
        (k.receivedHtlc (digest preimage) ⟨500010, by decide⟩) 4 500010 0 [])),
    ("remote timeout, received PTLC",
      good (K.sweep .remoteTimeoutPtlc (.entry 3) (k.receivedPtlc ⟨500030, by decide⟩) 4 500030 0
        [])),
    ("to_local after the delay", good K.toLocalDelay),
    ("to_remote", good K.toRemote),
    ("revocation of to_local",
      good (K.sweep .revokeToLocal .toLocal k.toLocalOutput 3 0 0xfffffffd [secret])),
    ("revocation of the offered HTLC",
      good (K.sweep .revokeOfferedHtlc (.entry 0) (k.offeredHtlc (digest preimage)) 3 0
        0xfffffffd [secret])),
    ("revocation of the offered PTLC",
      good (K.sweep .revokeOfferedPtlc (.entry 2) k.offeredPtlc 3 0 0xfffffffd [secret])),
    ("second-level sweep and revocation", match K.second 0 with
      | some (t, _) =>
        let out := txOut rule k.secondLevel 5000
        (match toLocalSweep rule 2 0 k ⟨t.txid, 0⟩ 5000 true (mat (K.tableAt .secondSweep) [] [])
            K.payOut with
          | some t' => t.body.outputs.val == [out] && acc [out] 0 t'
          | none => false) &&
        (match spendTx rule 2 0 [⟨⟨t.txid, 0⟩, 5000, k.secondLevel, 3, 0xfffffffd,
            mat (K.tableAt .secondRevoke) [] [secret]⟩] [K.payOut] with
          | some t' => acc [out] 0 t'
          | none => false)
      | none => false),
    ("fee-paying child", match K.child with
      | some (t, spent) => acc spent 0 t && acc spent 1 t
      | none => false)]

/-- The signature hash the funding keys sign in a spend of the funding
output through its hybrid leaf, and the first funding key's signature in
the witness, without its hash-type byte. The hybrid leaf's witness is the
second funding key's item, the first's, the P-521 item, then `P_agg`. -/
def fundingSig (tx : Tx) : Option (List UInt8 × List UInt8) := do
  let (l, _) ← (K.fkeys.output.proofs rule)[1]?
  let ctx : SpendContext := ⟨[K.fundingOutput], 0, tx⟩
  let h ← sigMessage ctx (tapleafHash (rule.leafVersion l.kind) l.script) 0 0xFFFFFFFF
  let item ← (tx.inputWitness 0)[1]?
  pure (h.bytes, item.dropLast)

/-- The closing-leaf checks, on the signatures in the transactions. -/
def leafChecks : List (String × Bool) :=
  let d := fundingDepth
  let c := closingLeaves
  let pub := K.f1.pubkey
  let heights := List.range (2 ^ d)
  let closing := (K.close false).bind K.fundingSig
  let commit := K.commitTx.bind K.fundingSig
  [("closing signature passes verifyClosing", match closing with
      | some (h, sig) => verifyClosing pub d c 0 h sig | none => false),
    ("closing signature fails verifyCommitment at every height", match closing with
      | some (h, sig) => heights.all fun n => !verifyCommitment pub d c n h sig | none => false),
    ("commitment signature passes verifyCommitment", match commit with
      | some (h, sig) => verifyCommitment pub d c commitmentNumber h sig | none => false),
    ("commitment signature fails verifyClosing for every closing leaf", match commit with
      | some (h, sig) => (List.range c).all fun i => !verifyClosing pub d c i h sig
      | none => false)]

/-- A table in which the first funding key's signature is made with the
second funding key's secrets, at the hand-made spend's counter. The forged
key's `pk_seed` is the first key's, so its leaf is neither key's leaf. -/
def wrongKeyTable : Table :=
  (⟨K.f2.layout, K.f2.mode, K.f2.skSeed, K.f2.skPrf, K.f1.pkSeed, K.f2.leafSeed, K.f1.slRoot,
    K.f1.sfRoot⟩, some handMadeNumber) :: K.tableAt .handMade

/-- The items of a spend through the funding output's hybrid leaf, the
second funding key's, the first's and the P-521 item, from a table, then
`P_agg`, with `f` applied to the first funding key's item. -/
def fundingItems (t : Table) (f : List UInt8 → List UInt8) (ctx : SpendContext) (l : Leaf) :
    Option (List (List UInt8)) := do
  let r := ring t []
  let a ← r.item rule ctx l K.fkeys.pq2.1
  let b ← r.item rule ctx l K.fkeys.pq1.1
  let c ← r.item rule ctx l K.fkeys.pAgg.1
  pure [a, f b, c, K.fkeys.pAgg.1]

/-- Flip the low bit of the byte at position 100 of a signature item. -/
def flip (item : List UInt8) : List UInt8 := item.set 100 (item.getD 100 0 ^^^ 1)

/-- Spends of the funding output through its hybrid leaf, with hand-made
witnesses (`PqChain.Tx.Tests.tryLeaf`): the unchanged signatures are
accepted, and a signature by the wrong key or with one byte changed is
refused. -/
def refusals : List (String × Bool) :=
  let d := K.fkeys.output
  [("hand-made funding spend is accepted",
      tryLeaf rule d 1 0 0 (K.fundingItems (K.tableAt .handMade) id) == some true),
    ("funding spend signed by the wrong key's leaf is refused",
      tryLeaf rule d 1 0 0 (K.fundingItems K.wrongKeyTable id) == some false),
    ("funding spend with one signature byte changed is refused",
      tryLeaf rule d 1 0 0 (K.fundingItems (K.tableAt .handMade) flip) == some false)]

/-- Every check of the run, with its name. -/
def report : List (String × Bool) :=
  K.spends ++ K.leafChecks ++ K.refusals ++
    [("no two keys share the seeds of their one-time leaves", K.distinctLeaves)]

end Keys

end PqChain.Shrincs.Run
