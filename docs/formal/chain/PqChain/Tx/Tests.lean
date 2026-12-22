import PqChain.Tx.Sizes
import BtcLean.Transaction.Txid

/-!
  # Executable checks of the transactions

  **The base layer is a proposal with no BIP text.** The signature schemes
  here are toys: a signature is a hash of the key and the message, repeated
  to the length of the real scheme's signature, so anyone can make one. The
  checks exercise the scripts, the trees, the transaction builders and the
  sizes. They say nothing about any signature scheme.

  The checks build one channel: a funding transaction, a commitment with an
  offered and a received HTLC, an offered and a received PTLC and one trimmed
  HTLC, and every transaction that spends one of its outputs. Each is run
  through `BtcLean.Script.Pq.verifyScript`, the consensus rule and the
  base-layer rule together, with every flag set.

  * Each intended spend is accepted, through the ECC leaf and through the
    hybrid leaf.
  * Wrong spends are refused: a missing signature, a signature by another
    key, a wrong preimage, a timeout before the expiry, a delay not yet
    served, and an ECC leaf once ECC leaves are disabled.
  * The witness of each spend has the size `PqChain.Script.Model` gives,
    and each transaction of the size tables has the virtual size
    `PqChain.Tx.Model` gives, under btclean's serialization.

  A toy SHRINCS key's first byte sets the length of its signatures: 0 for a
  stateless signature and `d` for a stateful one of depth `d`.
-/

namespace PqChain.Tx.Tests

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx

/-! ## Toy schemes and keys -/

/-- `n` bytes derived from a key and a message. -/
def stream (key msg : List UInt8) (n : Nat) : List UInt8 :=
  ((List.replicate ((n + 31) / 32) (Sha256.sha256 (key ++ msg))).flatten).take n

/-- A toy 132-byte signature. -/
def toy521 (key msg : List UInt8) : List UInt8 := stream key msg p521Sig

/-- The length of a toy SHRINCS signature, from the first byte of its key. -/
def shrincsLen : List UInt8 → Nat
  | [] => 0
  | 0 :: _ => shrincsStateless
  | d :: _ => shrincsStateful d.toNat

/-- A toy SHRINCS signature. -/
def toyShrincs (key msg : List UInt8) : List UInt8 := stream key msg (shrincsLen key)

/-- The toy verification parameters. A SHRINCS signature under 49 bytes is
refused, as every real one is longer, so that the rule satisfies the
spend theorems' standing hypothesis (`active`). A toy signature under a
48-byte key is at least 548 bytes, so the check refuses none of them. -/
def schemes : SigSchemes :=
  ⟨fun key msg sig => sig == toy521 key msg,
    fun key msg sig => decide (49 ≤ sig.length) && sig == toyShrincs key msg⟩

/-- A rule with witness version 2 and two arbitrary leaf versions. -/
def rule : Rule where
  schemes := schemes
  witnessVersion := 2
  eccLeafVersion := 0xc2
  pqcLeafVersion := 0xc4
  eccDisabled := false
  two_le_witnessVersion := by decide
  witnessVersion_le := by decide
  leafVersion_ne := by decide

/-- The same rule with ECC leaves disabled. -/
def ruleOff : Rule := rule.disableEcc

/-- **The standing hypothesis of the spend theorems holds of the toy
rule** with every flag set: both lock-time opcodes are active, and every
SHRINCS signature the toy scheme accepts is at least 49 bytes. -/
theorem active : Active rule Flags.all :=
  ⟨rfl, rfl, fun _ _ _ h => by
    simp only [rule, schemes, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1⟩

/-- The same, with ECC leaves disabled. -/
theorem activeOff : Active ruleOff Flags.all :=
  ⟨rfl, rfl, fun _ _ _ h => by
    simp only [ruleOff, Rule.disableEcc, rule, schemes, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1⟩

/-- `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`. -/
def singleAcp : UInt8 := 0x83

/-- A keyring that holds every key and signs with
`SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` for the listed keys. -/
def ring (flagged : List (List UInt8)) : Keyring :=
  ⟨⟨fun key msg => some (toy521 key msg), fun key msg => some (toyShrincs key msg)⟩,
    fun key => if flagged.contains key then singleAcp else 0⟩

/-- Material from the keyring and some secrets. -/
def mat (flagged preimages : List (List UInt8)) : Mat :=
  fun ctx l => (ring flagged).material rule preimages ctx l

/-- A P-521 key. -/
def pk (b : UInt8) : P521Key := ⟨List.replicate 66 b, by simp⟩

/-- A SHRINCS key whose signatures have the length the byte `d` names. -/
def qk (d b : UInt8) : ShrincsKey := ⟨d :: List.replicate 47 b, by simp⟩

/-- The SHA-256 of a byte string, as a digest. -/
def digest (x : List UInt8) : Hash256 := ⟨Sha256.sha256 x, Sha256.sha256_length x⟩

/-- The per-commitment secret. -/
def secret : List UInt8 := List.replicate 32 0x55

/-- The payment preimage. -/
def preimage : List UInt8 := List.replicate 32 0x66

/-- A 32-byte string that is not the preimage. -/
def wrongPreimage : List UInt8 := List.replicate 32 0x67

/-- The funding keys, with the lengths of the two SHRINCS signatures. -/
def fkeys (d1 d2 : UInt8) : FundingKeys := ⟨pk 1, qk d1 2, qk d2 3⟩

/-- The keys of the commitment, with the lengths of the HTLC keys' and the
fixed keys' SHRINCS signatures. -/
def ckeys (dh dx : UInt8) : CommitKeys where
  localDelayed := pk 10
  revocation := pk 11
  remotePayment := pk 12
  localHtlc := pk 13
  remoteHtlc := pk 14
  localPqDelayed := qk dx 15
  remotePqRevocation := qk dx 16
  remotePqPayment := qk dx 17
  localPqHtlc := qk dh 18
  remotePqHtlc := qk dh 19
  perCommitmentHash := digest secret
  toSelfDelay := ⟨144, by decide⟩

/-- A wallet's keys. The tree of a wallet output is taken as `to_remote`'s,
as appendix A does. -/
def wallet (dx : UInt8) : PaymentKeys := ⟨pk 30, qk dx 31⟩

/-- An output of the new type, 43 bytes. -/
def payOut : TxOut := txOut rule (wallet 1).output 1000

#guard (Codec.encode payOut).length == outSize
#guard (Codec.encode (anchorOut 0)).length == anchorSize

/-- Whether a result is acceptance. -/
def ok : Except SpendError Unit → Bool
  | .ok () => true
  | .error _ => false

/-- Whether input `i` of a transaction is accepted by the consensus rule and
the base-layer rule, given the outputs its inputs spend. -/
def accepts (rule : Rule) (spent : List TxOut) (i : Nat) (tx : Tx) : Bool :=
  match spent[i]? with
  | some out =>
    ok (Script.Pq.verifyScript rule Flags.all ⟨spent, i, tx⟩ [] out.scriptPubKey.code.val
      (tx.inputWitness i))
  | none => false

/-- The size of the witness of input `i`. -/
def wsize (tx : Tx) (i : Nat) : Nat := witnessSerializedSize (tx.inputWitness i)

/-! ## The channel -/

/-- The parameters of one run: whether spends go through hybrid leaves, and
the lengths of the SHRINCS signatures. -/
structure Setup where
  /-- Whether every spend goes through a hybrid leaf. -/
  hybrid : Bool
  /-- The first funding key's length byte. -/
  d1 : UInt8
  /-- The second funding key's length byte. -/
  d2 : UInt8
  /-- The HTLC keys' length byte. -/
  dh : UInt8
  /-- The fixed keys' length byte. -/
  dx : UInt8

/-- Spends through ECC leaves. -/
def eccSetup : Setup := ⟨false, 20, 20, 7, 1⟩

/-- Spends through hybrid leaves with stateful signatures. -/
def statefulSetup : Setup := ⟨true, 20, 20, 7, 1⟩

/-- Spends through hybrid leaves with stateless signatures. -/
def statelessSetup : Setup := ⟨true, 0, 0, 0, 0⟩

namespace Setup

variable (s : Setup)

/-- The index of the first or second leaf of a two-leaf tree. -/
def pairLeaf : Nat := if s.hybrid then 1 else 0

/-- A wallet coin. -/
def coin (n : Nat) : Coin :=
  ⟨⟨OfNat.ofNat n, 0⟩, 60000, (wallet s.dx).output, s.pairLeaf, 0xfffffffd, mat [] []⟩

/-- The output a wallet coin spends. -/
def coinOut : TxOut := txOut rule (wallet s.dx).output 60000

/-- The funding transaction: two wallet inputs, the funding output and
change. -/
def funding : Option Tx :=
  fundingTx rule 2 0 [s.coin 1, s.coin 2] (fkeys s.d1 s.d2) 100000 [payOut]

/-- The pending HTLCs and PTLCs: an offered and a received HTLC, an offered
and a received PTLC, and an HTLC below the dust limit. -/
def entries : List Entry :=
  [⟨true, .hash (digest preimage), 5000, ⟨500000, by decide⟩⟩,
    ⟨false, .hash (digest preimage), 3000, ⟨500010, by decide⟩⟩,
    ⟨true, .point, 4000, ⟨500020, by decide⟩⟩,
    ⟨false, .point, 2000, ⟨500030, by decide⟩⟩,
    ⟨true, .hash (digest preimage), 300, ⟨500040, by decide⟩⟩]

/-- The commitment state. -/
def commitment (entries : List Entry) : Option Commitment := do
  let f ← s.funding
  pure {
    keys := ckeys s.dh s.dx
    fundingKeys := fkeys s.d1 s.d2
    funding := ⟨f.txid, 0⟩
    fundingValue := 100000
    toLocal := 50000
    toRemote := 35700
    dustLimit := 546
    entries := entries
    obscured := 0x123456789abc }

/-- The commitment transaction. -/
def commitTx (entries : List Entry) : Option Tx := do
  (← s.commitment entries).tx rule s.pairLeaf (mat [] [])

/-- The outpoint and the output of the commitment with a role. -/
def commitOut (role : Role) : Option (OutPoint × TxOut) := do
  let c ← s.commitment entries
  let t ← s.commitTx entries
  let i ← c.indexOf rule role
  let out ← t.body.outputs.val[i]?
  pure (⟨t.txid, UInt32.ofNat i⟩, out)

/-- The keys of the commitment. -/
def k : CommitKeys := ckeys s.dh s.dx

/-- The keys the remote node signs a second-level transaction with. -/
def remoteHtlcKeys : List (List UInt8) := [s.k.remoteHtlc.1, s.k.remotePqHtlc.1]

/-- The second-level transaction of the entry at an index, and the output
it spends. -/
def second (index : Nat) : Option (Tx × TxOut) := do
  let e ← entries[index]?
  let (prevout, out) ← s.commitOut (.entry index)
  let t ← secondLevelTx rule s.k e prevout s.hybrid (mat s.remoteHtlcKeys [preimage])
  pure (t, out)

/-- The PTLC-claim transaction of the offered PTLC, and the output it
spends. The owner's P-521 signature is `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`
(PT13). -/
def claim : Option (Tx × TxOut) := do
  let (prevout, out) ← s.commitOut (.entry 2)
  let t ← ptlcClaimTx rule s.k 4000 prevout s.hybrid (mat [s.k.localHtlc.1] [])
  pure (t, out)

/-- A transaction with one input, which spends an output of the commitment
through a leaf, and one output. -/
def sweep (role : Role) (tree : Output) (leaf : Nat) (lockTime sequence : UInt32)
    (preimages : List (List UInt8)) : Option (Tx × TxOut) := do
  let (prevout, out) ← s.commitOut role
  let t ← spendTx rule 2 lockTime [⟨prevout, out.value, tree, leaf, sequence, mat [] preimages⟩]
    [payOut]
  pure (t, out)

/-- The index of a leaf of a four-leaf or six-leaf tree, from its index in
the ECC half and the size of a half. -/
def half (i size : Nat) : Nat := if s.hybrid then i + size else i

/-- The sweep of `to_local` after the delay. -/
def toLocalDelay : Option (Tx × TxOut) := do
  let (prevout, out) ← s.commitOut .toLocal
  let t ← toLocalSweep rule 2 0 s.k prevout out.value s.hybrid (mat [] []) payOut
  pure (t, out)

/-- The sweep of `to_remote`. -/
def toRemote : Option (Tx × TxOut) := do
  let (prevout, out) ← s.commitOut .toRemote
  let t ← toRemoteSweep rule 2 0 0xfffffffd s.k.toRemote prevout out.value s.hybrid (mat [] [])
    payOut
  pure (t, out)

/-- The fee-paying child, with the two outputs it spends. -/
def child : Option (Tx × List TxOut) := do
  let (prevout, out) ← s.commitOut .anchor
  let t ← feeChild rule 0 prevout out.value (s.coin 3) payOut
  pure (t, [out, s.coinOut])

/-- The cooperative closing transaction, with two outputs. -/
def close : Option Tx := do
  let c ← s.commitment []
  closingTx rule 2 0 0xfffffffd c.fundingKeys c.funding c.fundingValue s.pairLeaf (mat [] [])
    [payOut, payOut]

/-- The funding output. -/
def fundingOutput : TxOut := fundingOut rule (fkeys s.d1 s.d2) 100000

/-- Whether a one-input transaction is accepted for the output it spends. -/
def good (r : Option (Tx × TxOut)) : Bool :=
  match r with
  | some (t, out) => accepts rule [out] 0 t
  | none => false

/-- **Every intended spend is accepted.** The funding transaction's two
inputs, the commitment, the closing transaction, the four second-level
transactions, the PTLC-claim transaction, the remote node's success spend
of the offered HTLC and timeout spends of the received HTLC and PTLC, the
sweeps of `to_local` and `to_remote`, the three revocation spends, the
sweep and the revocation of a second-level output, and the fee-paying
child. -/
def allAccepted : Bool :=
  let k := s.k
  (match s.funding with
    | some t => accepts rule [s.coinOut, s.coinOut] 0 t && accepts rule [s.coinOut, s.coinOut] 1 t
    | none => false) &&
  (match s.commitTx entries with
    | some t => accepts rule [s.fundingOutput] 0 t
    | none => false) &&
  (match s.close with
    | some t => accepts rule [s.fundingOutput] 0 t
    | none => false) &&
  good (s.second 0) && good (s.second 1) && good (s.second 2) && good (s.second 3) &&
  good s.claim &&
  good (s.sweep (.entry 0) (k.offeredHtlc (digest preimage)) (s.half 2 3) 0 0 [preimage]) &&
  good (s.sweep (.entry 1) (k.receivedHtlc (digest preimage) ⟨500010, by decide⟩) (s.half 1 3)
    500010 0 []) &&
  good (s.sweep (.entry 3) (k.receivedPtlc ⟨500030, by decide⟩) (s.half 1 3) 500030 0 []) &&
  good s.toLocalDelay && good s.toRemote &&
  good (s.sweep .toLocal k.toLocalOutput (s.half 1 2) 0 0xfffffffd [secret]) &&
  good (s.sweep (.entry 0) (k.offeredHtlc (digest preimage)) (s.half 0 3) 0 0xfffffffd
    [secret]) &&
  good (s.sweep (.entry 2) k.offeredPtlc (s.half 0 3) 0 0xfffffffd [secret]) &&
  (match s.second 0 with
    | some (t, _) =>
      let out := txOut rule k.secondLevel 5000
      (match toLocalSweep rule 2 0 k ⟨t.txid, 0⟩ 5000 s.hybrid (mat [] []) payOut with
        | some t' => t.body.outputs.val == [out] && accepts rule [out] 0 t'
        | none => false) &&
      (match spendTx rule 2 0 [⟨⟨t.txid, 0⟩, 5000, k.secondLevel, s.half 1 2, 0xfffffffd,
          mat [] [secret]⟩] [payOut] with
        | some t' => accepts rule [out] 0 t'
        | none => false)
    | none => false) &&
  (match s.child with
    | some (t, spent) => accepts rule spent 0 t && accepts rule spent 1 t
    | none => false)

end Setup

#guard eccSetup.allAccepted
#guard statefulSetup.allAccepted
#guard statelessSetup.allAccepted

/-! ## The commitment's fields and outputs -/

-- The commitment has seven outputs: `to_local`, `to_remote`, the four
-- untrimmed entries and the anchor. The trimmed HTLC has none (CT4).
#guard (eccSetup.commitment Setup.entries).map (fun c => (c.outputs rule).length) == some 7
#guard (eccSetup.commitment Setup.entries).map (fun c => c.indexOf rule (.entry 4)) == some none

-- The anchor holds the trimmed 300 satoshis capped at 240 (CT9), and
-- nothing when no entry is trimmed.
#guard (eccSetup.commitment Setup.entries).map (·.anchorValue) == some 240
#guard (eccSetup.commitment []).map (·.anchorValue) == some 0

-- The outputs are in order of amount (CT3): the anchor, the received PTLC,
-- the received HTLC, the offered PTLC, the offered HTLC, `to_remote` and
-- `to_local`.
#guard (eccSetup.commitment Setup.entries).map (fun c => (c.ordered rule).map (·.role)) ==
  some [.anchor, .entry 3, .entry 1, .entry 2, .entry 0, .toRemote, .toLocal]

-- Version 3 (CT1), and the obscured commitment number 0x123456789abc split
-- between the sequence and the lock time (CT2).
#guard (eccSetup.commitTx Setup.entries).map
    (fun t => (t.body.version, t.body.lockTime, t.body.inputs.val.map (·.sequence))) ==
  some (3, 0x20789abc, [0x80123456])

-- An HTLC-timeout transaction is version 3 with lock time `cltv_expiry` and
-- sequence 0, and an HTLC-success transaction has lock time 0 (HT4).
#guard (eccSetup.second 0).map
    (fun r => (r.1.body.version, r.1.body.lockTime, r.1.body.inputs.val.map (·.sequence))) ==
  some (3, 500000, [0])
#guard (eccSetup.second 1).map (fun r => r.1.body.lockTime) == some 0

-- Two outputs of equal amount and script are ordered by expiry.
#guard
  let a : Candidate := ⟨.entry 0, payOut, 7⟩
  let b : Candidate := ⟨.entry 1, payOut, 9⟩
  a.le b && !b.le a

-- The obscuring factor is 48 bits.
#guard obscuringFactor [1] [2] < 2 ^ 48

/-! ## Wrong spends are refused -/

/-- Runs the rules on a hand-made witness for leaf `i` of a tree, in a
transaction with one input and one output. `items` makes the stack items, in
witness order, for the spend. -/
def tryLeaf (rule : Rule) (d : Output) (i : Nat) (lockTime sequence : UInt32)
    (items : SpendContext → Leaf → Option (List (List UInt8))) : Option Bool := do
  let (l, proof) ← (d.proofs rule)[i]?
  let spent := txOut rule d 10000
  let body ← unsignedBody 3 lockTime [⟨⟨1, 0⟩, sequence, spent, fun _ => none⟩] [payOut]
  let tx ← Tx.legacy? body
  let ctx : SpendContext := ⟨[spent], 0, tx⟩
  let its ← items ctx l
  pure (ok (Script.Pq.verifyScript rule Flags.all ctx [] spent.scriptPubKey.code.val
    (its ++ [l.script, proof])))

/-- Signature items for keys, in the given order, with `SIGHASH_DEFAULT`. -/
def sigs (keys : List (List UInt8)) (ctx : SpendContext) (l : Leaf) :
    Option (List (List UInt8)) :=
  keys.mapM ((ring []).item rule ctx l)

/-- Signature items followed by a secret. -/
def sigsThen (keys : List (List UInt8)) (x : List UInt8) (ctx : SpendContext) (l : Leaf) :
    Option (List (List UInt8)) :=
  (sigs keys ctx l).map (· ++ [x])

/-- A secret followed by signature items. -/
def thenSigs (x : List UInt8) (keys : List (List UInt8)) (ctx : SpendContext) (l : Leaf) :
    Option (List (List UInt8)) :=
  (sigs keys ctx l).map (x :: ·)

/-- The keys of the checks below. -/
def k : CommitKeys := ckeys 7 1

/-- The expiry of the checks below. -/
def expiry : LockValue := ⟨500000, by decide⟩

/-- The offered HTLC output. -/
def offered : Output := k.offeredHtlc (digest preimage)

/-- The received HTLC output. -/
def received : Output := k.receivedHtlc (digest preimage) expiry

-- A missing signature. The timeout leaf needs the remote node's signature
-- and the owner's. With both it is accepted, with one it is refused, and
-- with an empty item in place of the other it is refused.
#guard tryLeaf rule offered 1 500000 0 (sigs [k.remoteHtlc.1, k.localHtlc.1]) == some true
#guard tryLeaf rule offered 1 500000 0 (sigs [k.localHtlc.1]) == some false
#guard tryLeaf rule offered 1 500000 0 (thenSigs [] [k.localHtlc.1]) == some false
#guard tryLeaf rule offered 1 500000 0 (sigs []) == some false

-- A signature by another key in place of the remote node's.
#guard tryLeaf rule offered 1 500000 0 (fun ctx l => do
  let a ← (ring []).item rule ctx l k.localHtlc.1
  pure [a, a]) == some false

-- The hybrid timeout leaf needs all four signatures.
#guard tryLeaf rule offered 4 500000 0
  (sigs [k.remotePqHtlc.1, k.remoteHtlc.1, k.localPqHtlc.1, k.localHtlc.1]) == some true
#guard tryLeaf rule offered 4 500000 0
  (sigs [k.remoteHtlc.1, k.localPqHtlc.1, k.localHtlc.1]) == some false
#guard tryLeaf rule offered 4 500000 0
  (thenSigs [] [k.remoteHtlc.1, k.localPqHtlc.1, k.localHtlc.1]) == some false

-- A wrong preimage. The remote node's success spend of the offered HTLC is
-- accepted with the preimage and refused with another 32-byte string, with
-- a string of another length, and with no preimage.
#guard tryLeaf rule offered 2 0 0 (thenSigs preimage [k.remoteHtlc.1]) == some true
#guard tryLeaf rule offered 2 0 0 (thenSigs wrongPreimage [k.remoteHtlc.1]) == some false
#guard tryLeaf rule offered 2 0 0 (thenSigs (preimage ++ [0]) [k.remoteHtlc.1]) == some false
#guard tryLeaf rule offered 2 0 0 (sigs [k.remoteHtlc.1]) == some false
#guard tryLeaf rule offered 5 0 0
  (thenSigs preimage [k.remotePqPayment.1, k.remoteHtlc.1]) == some true
#guard tryLeaf rule offered 5 0 0
  (thenSigs wrongPreimage [k.remotePqPayment.1, k.remoteHtlc.1]) == some false

-- The owner's success spend of the received HTLC.
#guard tryLeaf rule received 2 0 0
  (sigsThen [k.remoteHtlc.1, k.localHtlc.1] preimage) == some true
#guard tryLeaf rule received 2 0 0
  (sigsThen [k.remoteHtlc.1, k.localHtlc.1] wrongPreimage) == some false

-- An early timeout. The remote node's timeout spend of the received HTLC
-- is accepted at the expiry and refused one block before it, and refused
-- when the input's sequence is final, which turns the lock time off.
#guard tryLeaf rule received 1 500000 0 (sigs [k.remoteHtlc.1]) == some true
#guard tryLeaf rule received 1 499999 0 (sigs [k.remoteHtlc.1]) == some false
#guard tryLeaf rule received 1 500000 0xffffffff (sigs [k.remoteHtlc.1]) == some false
#guard tryLeaf rule received 4 500000 0
  (sigs [k.remotePqPayment.1, k.remoteHtlc.1]) == some true
#guard tryLeaf rule received 4 499999 0
  (sigs [k.remotePqPayment.1, k.remoteHtlc.1]) == some false

-- A wrong `P_agg`. The hybrid funding leaf holds only the SHA-256 of
-- `P_agg`, and the witness supplies the key. It is accepted with `P_agg` and
-- its signature. It is refused with another key and a signature valid under
-- that key, which the leaf over that other key accepts, so what refuses the
-- witness is the hash. It is refused with `P_agg` above another key's
-- signature, with no key, and with an empty one.
/-- The funding keys with another aggregate key. -/
def otherAgg : FundingKeys := { fkeys 20 20 with pAgg := pk 9 }

/-- `<pq_sig_2> <pq_sig_1> <sig> <key>` for the hybrid funding leaf, with
the P-521 item signed for `signer`. -/
def hybridItems (signer key : List UInt8) :=
  sigsThen [(fkeys 20 20).pq2.1, (fkeys 20 20).pq1.1, signer] key

#guard tryLeaf rule (fkeys 20 20).output 1 0 0
  (hybridItems (fkeys 20 20).pAgg.1 (fkeys 20 20).pAgg.1) == some true
#guard tryLeaf rule (fkeys 20 20).output 1 0 0
  (hybridItems otherAgg.pAgg.1 otherAgg.pAgg.1) == some false
#guard tryLeaf rule otherAgg.output 1 0 0
  (hybridItems otherAgg.pAgg.1 otherAgg.pAgg.1) == some true
#guard tryLeaf rule (fkeys 20 20).output 1 0 0
  (hybridItems otherAgg.pAgg.1 (fkeys 20 20).pAgg.1) == some false
#guard tryLeaf rule (fkeys 20 20).output 1 0 0
  (sigs [(fkeys 20 20).pq2.1, (fkeys 20 20).pq1.1, (fkeys 20 20).pAgg.1]) == some false
#guard tryLeaf rule (fkeys 20 20).output 1 0 0
  (hybridItems (fkeys 20 20).pAgg.1 []) == some false

-- A delay not yet served. `to_local` is accepted when the input's sequence
-- is `to_self_delay` and refused one block short.
#guard tryLeaf rule k.toLocalOutput 0 0 144 (sigs [k.localDelayed.1]) == some true
#guard tryLeaf rule k.toLocalOutput 0 0 143 (sigs [k.localDelayed.1]) == some false

-- A revocation through the hybrid leaf needs the per-commitment secret.
#guard tryLeaf rule offered 3 0 0
  (fun ctx l => do
    let a ← (ring []).item rule ctx l k.remotePqRevocation.1
    let b ← (ring []).item rule ctx l k.revocation.1
    pure [a, secret, b]) == some true
#guard tryLeaf rule offered 3 0 0
  (fun ctx l => do
    let a ← (ring []).item rule ctx l k.remotePqRevocation.1
    let b ← (ring []).item rule ctx l k.revocation.1
    pure [a, wrongPreimage, b]) == some false

-- An ECC leaf once ECC leaves are disabled. The same witnesses that the
-- rule accepts are refused by the rule with ECC leaves disabled, and the
-- hybrid leaves are still accepted.
#guard tryLeaf ruleOff offered 1 500000 0 (sigs [k.remoteHtlc.1, k.localHtlc.1]) == some false
#guard tryLeaf ruleOff offered 2 0 0 (thenSigs preimage [k.remoteHtlc.1]) == some false
#guard tryLeaf ruleOff k.toLocalOutput 0 0 144 (sigs [k.localDelayed.1]) == some false
#guard tryLeaf ruleOff (fkeys 20 20).output 0 0 0 (sigs [(fkeys 20 20).pAgg.1]) == some false
#guard tryLeaf rule (fkeys 20 20).output 0 0 0 (sigs [(fkeys 20 20).pAgg.1]) == some true
#guard tryLeaf ruleOff offered 4 500000 0
  (sigs [k.remotePqHtlc.1, k.remoteHtlc.1, k.localPqHtlc.1, k.localHtlc.1]) == some true
#guard tryLeaf ruleOff (fkeys 20 20).output 1 0 0
  (sigsThen [(fkeys 20 20).pq2.1, (fkeys 20 20).pq1.1, (fkeys 20 20).pAgg.1]
    (fkeys 20 20).pAgg.1) == some true

-- The builder refuses as well: with ECC leaves disabled it returns no
-- witness for an ECC leaf.
#guard (leafWitness ruleOff offered 0 (mat [] []) ⟨[], 0, .empty 3 0⟩).isNone

/-! ## Witness sizes of the transactions built above -/

/-- The witness size of the one input of a transaction. -/
def w (r : Option (Tx × TxOut)) : Option Nat := r.map fun p => wsize p.1 0

open Size PqChain.Script.Model in
-- Through ECC leaves: the funding spend, the second-level transactions of
-- the offered HTLC, the received HTLC, the offered PTLC and the received
-- PTLC, the PTLC claim, and the two sweeps.
#guard (eccSetup.commitTx Setup.entries).map (wsize · 0) == some (fundingEcc p521Sig) &&
  w (eccSetup.second 0) == some (timeoutEcc p521Flagged p521Sig) &&
  w (eccSetup.second 1) == some (receivedSuccessEcc p521Flagged p521Sig) &&
  w (eccSetup.second 2) == some (timeoutEcc p521Flagged p521Sig) &&
  w (eccSetup.second 3) == some (timeoutEcc p521Flagged p521Sig) &&
  w eccSetup.claim == some (claimEcc p521Sig p521Flagged) &&
  w eccSetup.toLocalDelay == some (delayEcc p521Sig) &&
  w eccSetup.toRemote == some (toRemoteEcc p521Sig)

open Size PqChain.Script.Model in
-- Through hybrid leaves with stateful signatures.
#guard
  let s := statefulSetup
  (s.commitTx Setup.entries).map (wsize · 0) ==
      some (fundingHybrid (item shrincsFunding) (item shrincsFunding) p521Sig) &&
  w (s.second 0) == some (timeoutHybrid (item shrincsHtlc) (item shrincsHtlc) p521Flagged
    p521Sig) &&
  w (s.second 1) == some (receivedSuccessHybrid (item shrincsHtlc) (item shrincsHtlc)
    p521Flagged p521Sig) &&
  w (s.second 2) == some (timeoutHybrid (item shrincsHtlc) (item shrincsHtlc) p521Flagged
    p521Sig) &&
  w (s.second 3) == some (timeoutHybrid (item shrincsHtlc) (item shrincsHtlc) p521Flagged
    p521Sig) &&
  w s.claim == some (claimHybrid (item shrincsFixed) p521Sig p521Flagged) &&
  w s.toLocalDelay == some (delayHybrid (item shrincsFixed) p521Sig) &&
  w s.toRemote == some (toRemoteHybrid (item shrincsFixed) p521Sig) &&
  w (s.sweep (.entry 0) (s.k.offeredHtlc (digest preimage)) 5 0 0 [preimage]) ==
    some (offeredSuccessHybrid (item shrincsFixed) p521Sig) &&
  w (s.sweep (.entry 1) (s.k.receivedHtlc (digest preimage) ⟨500010, by decide⟩) 4 500010 0
    []) == some (receivedTimeoutHybrid (item shrincsFixed) p521Sig) &&
  w (s.sweep .toLocal s.k.toLocalOutput 3 0 0xfffffffd [secret]) ==
    some (revokeHybrid (item shrincsFixed) p521Sig)

/-! ## Transaction sizes -/

/-- The virtual sizes of the six transactions of appendix A, section 3,
built by the functions of `PqChain.Tx.Channel` and serialized by btclean. -/
def built (s : Setup) : Option Table := do
  let funding ← s.funding
  let close ← s.close
  let commitment ← s.commitTx []
  let (child, _) ← s.child
  let (toLocal, _) ← s.toLocalDelay
  let (toRemote, _) ← s.toRemote
  pure ⟨vsize funding, vsize close, vsize commitment, vsize child, vsize toLocal,
    vsize toRemote⟩

#guard built eccSetup == some Model.ecc
#guard built statefulSetup == some Model.stateful
#guard built statelessSetup == some Model.stateless

-- A cooperative close in which one node signs statelessly.
#guard (Setup.close ⟨true, 20, 0, 7, 1⟩).map vsize == some Model.mixedClose

-- The weight is that of BIP 141: the stripped size three times and the
-- full size once.
#guard (eccSetup.commitTx []).map weight == some (3 * 150 + 150 + 2 + 237)

end PqChain.Tx.Tests
