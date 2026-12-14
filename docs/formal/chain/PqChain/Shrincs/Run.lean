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
  `GenerateKeyWithClosing`), depth 2 for the HTLC keys and depth 1 for the
  fixed keys and the wallet. The verifier does not see the layout, and the
  sizes of the spec's depths are proved in `PqChain.Shrincs.Sizes`. The
  funding keys are `ModeBoth` keys; the others are stateful-only, which
  skips the SLH-DSA root that key generation would otherwise compute.

  **Every key signs at one leaf.** The oracle a `Keyring` holds sees a key
  and a message, not a state counter, so each key is given the counter it
  signs at, and a key that signs several transactions here reuses its leaf.
  That breaks the one-time use the stateful path needs, and the run does
  not check it: it checks that the rule accepts the signatures, which does
  not depend on it. The funding keys sign the commitment at commitment leaf
  3 and the cooperative close at closing leaf 0 (counter `2 ^ 2 + 0`), with
  separate keyrings.

  What the run checks (`report`):
  - every intended spend of `PqChain.Tx.Tests.Setup.allAccepted` through a
    hybrid leaf, built and accepted with real signatures;
  - a cooperative close in which the second funding key signs statelessly;
  - the closing signature in the closing transaction passes
    `verifyClosing` and fails `verifyCommitment` at every height, and the
    commitment signature in the commitment transaction the reverse;
  - a commitment transaction whose first SHRINCS funding signature is made
    by another key, and one whose signature has one byte changed, are
    refused.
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

/-- The state counter of closing leaf 0. -/
def closingCounter : Nat := 2 ^ fundingDepth + 0

/-- The keys, from seeds labelled by role. -/
def Keys.generate : Option Keys := do
  let fund label := LayoutKey.generate (seedOf label) (closingLayout fundingDepth closingLeaves)
    .both
  let bal label d := LayoutKey.generate (seedOf label) (.balanced d) .statefulOnly
  pure ⟨← fund "run/funding/1", ← fund "run/funding/2", ← bal "run/htlc/local" 2,
    ← bal "run/htlc/remote" 2, ← bal "run/delayed/local" 1, ← bal "run/revocation/remote" 1,
    ← bal "run/payment/remote" 1, ← bal "run/wallet" 1⟩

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

/-- Every key at its counter, with the funding keys at the commitment leaf. -/
def table : Table :=
  [(K.f1, some commitmentNumber), (K.f2, some commitmentNumber), (K.localHtlc, some 0),
    (K.remoteHtlc, some 1), (K.localDelayed, some 0), (K.remoteRevocation, some 1),
    (K.remotePayment, some 0), (K.wallet, some 1)]

/-- The table for the cooperative close: the funding keys at closing leaf
0, or the second statelessly. -/
def closeTable (stateless : Bool) : Table :=
  [(K.f1, some closingCounter), (K.f2, if stateless then none else some closingCounter)]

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
  ⟨⟨OfNat.ofNat n, 0⟩, 60000, K.walletKeys.output, 1, 0xfffffffd, mat K.table [] []⟩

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
def commitTx : Option Tx := K.commitTxWith K.table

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
    (mat K.table [K.ckeys.remoteHtlc.1, K.ckeys.remotePqHtlc.1] [preimage])
  pure (t, out)

/-- The PTLC-claim transaction of the offered PTLC. -/
def claim : Option (Tx × TxOut) := do
  let (prevout, out) ← K.commitOut (.entry 2)
  let t ← ptlcClaimTx rule K.ckeys 4000 prevout true (mat K.table [K.ckeys.localHtlc.1] [])
  pure (t, out)

/-- A one-input spend of a commitment output through a leaf. -/
def sweep (role : Role) (tree : Output) (leaf : Nat) (lockTime sequence : UInt32)
    (preimages : List (List UInt8)) : Option (Tx × TxOut) := do
  let (prevout, out) ← K.commitOut role
  let t ← spendTx rule 2 lockTime
    [⟨prevout, out.value, tree, leaf, sequence, mat K.table [] preimages⟩] [K.payOut]
  pure (t, out)

/-- The sweep of `to_local` after the delay. -/
def toLocalDelay : Option (Tx × TxOut) := do
  let (prevout, out) ← K.commitOut .toLocal
  let t ← toLocalSweep rule 2 0 K.ckeys prevout out.value true (mat K.table [] []) K.payOut
  pure (t, out)

/-- The sweep of `to_remote`. -/
def toRemote : Option (Tx × TxOut) := do
  let (prevout, out) ← K.commitOut .toRemote
  let t ← toRemoteSweep rule 2 0 0xfffffffd K.ckeys.toRemote prevout out.value true
    (mat K.table [] []) K.payOut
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
      good (K.sweep (.entry 0) (k.offeredHtlc (digest preimage)) 5 0 0 [preimage])),
    ("remote timeout, received HTLC",
      good (K.sweep (.entry 1) (k.receivedHtlc (digest preimage) ⟨500010, by decide⟩) 4
        500010 0 [])),
    ("remote timeout, received PTLC",
      good (K.sweep (.entry 3) (k.receivedPtlc ⟨500030, by decide⟩) 4 500030 0 [])),
    ("to_local after the delay", good K.toLocalDelay),
    ("to_remote", good K.toRemote),
    ("revocation of to_local", good (K.sweep .toLocal k.toLocalOutput 3 0 0xfffffffd [secret])),
    ("revocation of the offered HTLC",
      good (K.sweep (.entry 0) (k.offeredHtlc (digest preimage)) 3 0 0xfffffffd [secret])),
    ("revocation of the offered PTLC",
      good (K.sweep (.entry 2) k.offeredPtlc 3 0 0xfffffffd [secret])),
    ("second-level sweep and revocation", match K.second 0 with
      | some (t, _) =>
        let out := txOut rule k.secondLevel 5000
        (match toLocalSweep rule 2 0 k ⟨t.txid, 0⟩ 5000 true (mat K.table [] []) K.payOut with
          | some t' => t.body.outputs.val == [out] && acc [out] 0 t'
          | none => false) &&
        (match spendTx rule 2 0 [⟨⟨t.txid, 0⟩, 5000, k.secondLevel, 3, 0xfffffffd,
            mat K.table [] [secret]⟩] [K.payOut] with
          | some t' => acc [out] 0 t'
          | none => false)
      | none => false),
    ("fee-paying child", match K.child with
      | some (t, spent) => acc spent 0 t && acc spent 1 t
      | none => false)]

/-- The signature hash the funding keys sign in a spend of the funding
output through its hybrid leaf, and the first funding key's signature in
the witness, without its hash-type byte. The hybrid leaf's witness is the
second funding key's item, the first's, then the P-521 item. -/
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

/-- A table in which the first funding key's signature is made by the second
funding key's leaf. -/
def wrongKeyTable : Table :=
  (⟨K.f2.layout, K.f2.mode, K.f2.skSeed, K.f2.skPrf, K.f1.pkSeed, K.f2.leafSeed, K.f1.slRoot,
    K.f1.sfRoot⟩, some commitmentNumber) :: K.table

/-- The items of a spend through the funding output's hybrid leaf, the
second funding key's, the first's and the P-521 item, from a table, with
`f` applied to the first funding key's item. -/
def fundingItems (t : Table) (f : List UInt8 → List UInt8) (ctx : SpendContext) (l : Leaf) :
    Option (List (List UInt8)) := do
  let r := ring t []
  let a ← r.item rule ctx l K.fkeys.pq2.1
  let b ← r.item rule ctx l K.fkeys.pq1.1
  let c ← r.item rule ctx l K.fkeys.pAgg.1
  pure [a, f b, c]

/-- Flip the low bit of the byte at position 100 of a signature item. -/
def flip (item : List UInt8) : List UInt8 := item.set 100 (item.getD 100 0 ^^^ 1)

/-- Spends of the funding output through its hybrid leaf, with hand-made
witnesses (`PqChain.Tx.Tests.tryLeaf`): the unchanged signatures are
accepted, and a signature by the wrong key or with one byte changed is
refused. -/
def refusals : List (String × Bool) :=
  let d := K.fkeys.output
  [("hand-made funding spend is accepted",
      tryLeaf rule d 1 0 0 (K.fundingItems K.table id) == some true),
    ("funding spend signed by the wrong key's leaf is refused",
      tryLeaf rule d 1 0 0 (K.fundingItems K.wrongKeyTable id) == some false),
    ("funding spend with one signature byte changed is refused",
      tryLeaf rule d 1 0 0 (K.fundingItems K.table flip) == some false)]

/-- Every check of the run, with its name. -/
def report : List (String × Bool) := K.spends ++ K.leafChecks ++ K.refusals

end Keys

end PqChain.Shrincs.Run
