import PqChain.Props.Built
import PqChain.Tx.Tests

/-!
  # The properties on the built transactions and the toy channel

  **The base layer is a proposal with no BIP text.** The signature schemes
  of the toy channel are toys: a signature is a hash of the key and the
  message, so anyone can make one. Nothing here says anything about a
  signature scheme, and nothing says the channel is secure.

  Two kinds of check tie the properties of `PqChain.Props` to the
  transactions of `PqChain.Tx`.

  **Theorems about every built transaction.** The builder spends through
  the leaf at an index it chose, and `PqChain.Props.Built` recovers that
  leaf from the builder's definition. So each theorem names the one path
  the built transaction takes, with no binding hypothesis and no
  disjunction over the output's other paths:

  * `secondLevelTx_offeredHtlc_twoKey`: an HTLC-timeout transaction, as
    built, is a spend through a two-key leaf.
  * `ptlcClaimTx_reveals`: a PTLC-claim transaction, as built, is a claim,
    and its `local_htlcsig`, the first witness item, verifies under
    `local_htlcpubkey`.
  * `toLocalSweep_delay`: a sweep of `to_local`, as built, is the owner's
    delayed spend and satisfies the relative lock.

  **Evaluation on the toy channel** of `PqChain.Tx.Tests`, with spends
  through ECC leaves and through hybrid leaves:

  * the remote node's success spend of the offered HTLC, and the owner's
    HTLC-success transaction, have the payment preimage in the witness, and
    the HTLC-timeout transaction does not;
  * the sweep of `to_local` satisfies the relative lock of 144 blocks, and
    the revocation spend of `to_local`, which is accepted, does not;
  * the remote node's timeout spend of the received HTLC satisfies the
    absolute lock, and the HTLC-timeout transaction has the lock time
    `cltv_expiry`;
  * an HTLC-timeout transaction with a fee-paying input and a change output
    added has the view of the one-input transaction, both of its inputs are
    accepted, the remote node's signature items are byte for byte those of
    the one-input transaction, and the owner's, which sign the whole
    transaction, are not;
  * the owner's signature on the PTLC-claim transaction is the first
    witness item and has hash type `0x83`;
  * every item of the witness of that transaction satisfies `OnlySigned`
    for `remote_htlcpubkey` against the one-input transaction, for both
    two-key leaves, and one item does verify under that key with hash type
    `0x83`, so the hypothesis of `TwoKey.presigned` holds there and not
    vacuously;
  * the adaptor interface has a model, a degenerate one in which a
    pre-signature is the scalar itself.

  `reveals32_iff`, `checkSequence_iff` and `checkLockTime_iff` say that the
  functions evaluated are the propositions of the theorems.
-/

namespace PqChain.Props.Tests

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChain.Tx.Tests

/-! ## Theorems about every built transaction -/

/-- **An HTLC-timeout transaction, as built, is a spend through a two-key
leaf.** The input of the second-level transaction of an offered HTLC is a
spend through `htlc_timeout_ecc`, or `htlc_timeout_hybrid` when the builder
is asked for the hybrid leaf, with the signatures that leaf checks.

Hypothesis: the builder returned a transaction. The leaf comes from the
builder's choice of index, so no binding hypothesis is needed. -/
theorem secondLevelTx_offeredHtlc_twoKey {rule : Rule} {k : CommitKeys} {hash : Digest}
    {amount : UInt64} {expiry : LockTime} {prevout : OutPoint} {hybrid : Bool} {material : Mat}
    {t : Tx}
    (h : secondLevelTx rule k ⟨true, .hash hash, amount, expiry⟩ prevout hybrid material =
      some t) :
    TwoKey k rule ⟨[txOut rule (k.offeredHtlc hash) amount], 0, t⟩ (k.offeredHtlc hash)
      (t.inputWitness 0) := by
  obtain ⟨l, proof, hget, hen, hsp⟩ :=
    assemble_spends h (d := k.offeredHtlc hash) (i := 0) (by simp) rfl
  cases hybrid
  · obtain rfl := offeredHtlc_leaf (hybrid := false) hget
    obtain ⟨r, l, hvia, hl, hr⟩ := CommitKeys.timeoutEcc_spends.mp hsp
    exact .inl ⟨Bool.eq_false_iff.mpr fun hd => hen ⟨rfl, hd⟩,
      SignedThrough.intro hvia (by simp) hl, SignedThrough.intro hvia (by simp) hr⟩
  · obtain rfl := offeredHtlc_leaf (hybrid := true) hget
    obtain ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ := CommitKeys.timeoutHybrid_spends.mp hsp
    exact .inr ⟨SignedThrough.intro hvia (by simp) hl, SignedThrough.intro hvia (by simp) hpl,
      SignedThrough.intro hvia (by simp) hr, SignedThrough.intro hvia (by simp) hpr⟩

/-- **A PTLC-claim transaction, as built, is a claim.** Its input is a
spend through `offered_ptlc_claim_ecc`, or `offered_ptlc_claim_hybrid` when
the builder is asked for the hybrid leaf. The first witness item is
`local_htlcsig` and verifies under `local_htlcpubkey` on the transaction's
message for that leaf, which by `revealsScalar_iff` is what `ClaimReveals`
says of it.

Hypotheses: the builder returned a transaction, and an adaptor interface.
The theorem does not say that the item has hash type `0x83` or completes a
pre-signature: the builder signs with whatever material it is given. -/
theorem ptlcClaimTx_reveals {rule : Rule} (A : Adaptor rule.schemes) {k : CommitKeys}
    {amount : UInt64} {prevout : OutPoint} {hybrid : Bool} {material : Mat} {t : Tx}
    (h : ptlcClaimTx rule k amount prevout hybrid material = some t) :
    Claim k rule ⟨[txOut rule k.offeredPtlc amount], 0, t⟩ k.offeredPtlc (t.inputWitness 0) ∧
      ClaimReveals A k ⟨[txOut rule k.offeredPtlc amount], 0, t⟩ k.offeredPtlc
        (t.inputWitness 0) := by
  obtain ⟨l, proof, hget, hen, hsp⟩ :=
    assemble_spends h (d := k.offeredPtlc) (i := 0) (by simp) rfl
  cases hybrid
  · obtain rfl := offeredPtlc_leaf (hybrid := false) hget
    have hoff : rule.eccDisabled = false := Bool.eq_false_iff.mpr fun hd => hen ⟨rfl, hd⟩
    obtain ⟨l, r, hvia, hr, hl⟩ := CommitKeys.claimEcc_spends.mp hsp
    exact ⟨.inl ⟨hoff, SignedThrough.intro hvia (by simp) hr,
      SignedThrough.intro hvia (by simp) hl⟩, .inl ⟨hoff, claimEcc_reveals A hsp⟩⟩
  · obtain rfl := offeredPtlc_leaf (hybrid := true) hget
    obtain ⟨l, pr, r, hvia, hr, hpr, hl⟩ := CommitKeys.claimHybrid_spends.mp hsp
    exact ⟨.inr ⟨SignedThrough.intro hvia (by simp) hr, SignedThrough.intro hvia (by simp) hpr,
      SignedThrough.intro hvia (by simp) hl⟩, .inr (claimHybrid_reveals A hsp)⟩

/-- **A sweep of `to_local`, as built, is the owner's delayed spend.** Its
input goes through `to_local_delay_ecc`, or `to_local_delay_hybrid` when
the builder is asked for the hybrid leaf, carries the owner's delayed key's
signature, and the transaction satisfies the relative lock `to_self_delay`.

Hypothesis: the builder returned a transaction. -/
theorem toLocalSweep_delay {rule : Rule} {version lockTime : UInt32} {k : CommitKeys}
    {prevout : OutPoint} {value : UInt64} {hybrid : Bool} {material : Mat} {out : TxOut} {t : Tx}
    (h : toLocalSweep rule version lockTime k prevout value hybrid material out = some t) :
    Delayed k rule ⟨[txOut rule k.toLocalOutput value], 0, t⟩ k.toLocalOutput
      (t.inputWitness 0) := by
  obtain ⟨l, proof, hget, hen, stack, hev, hvia⟩ :=
    assemble_spends h (d := k.toLocalOutput) (i := 0) (by simp) rfl
  cases hybrid
  · obtain rfl := toLocal_leaf (hybrid := false) hget
    obtain ⟨sig, rfl, hne, hok, hd, hseq⟩ :=
      (LeanScript.Examples.ToLocal.delayEcc_eval k.toLocal).mp hev
    exact ⟨.inl ⟨Bool.eq_false_iff.mpr fun hd => hen ⟨rfl, hd⟩,
      SignedThrough.intro hvia (by simp) ⟨hne, hok⟩⟩, hd, (sequenceOk_iff rule _ _ _).mp hseq⟩
  · obtain rfl := toLocal_leaf (hybrid := true) hget
    obtain ⟨s0, s1, rfl, n0, k0, n1, k1, hd, hseq⟩ :=
      (LeanScript.Examples.ToLocal.delayHybrid_eval k.toLocal).mp hev
    exact ⟨.inr ⟨SignedThrough.intro hvia (by simp) ⟨n0, k0⟩,
      SignedThrough.intro hvia (by simp) ⟨n1, k1⟩⟩, hd, (sequenceOk_iff rule _ _ _).mp hseq⟩

/-! ## Evaluation on the toy channel -/

/-- Whether an item of the witness is a 32-byte SHA-256 preimage of the
hash. -/
def reveals32 (wit : List (List UInt8)) (hash : List UInt8) : Bool :=
  wit.any fun x => x.length == 32 && Sha256.sha256 x == hash

/-- `reveals32` decides `RevealsPreimage32`. -/
theorem reveals32_iff (wit : List (List UInt8)) (hash : List UInt8) :
    reveals32 wit hash = true ↔ RevealsPreimage32 wit hash := by
  simp [reveals32, RevealsPreimage32]

/-- The spend of the one input of a transaction built on the toy channel. -/
def ctxOf (r : Tx × TxOut) : SpendContext := ⟨[r.2], 0, r.1⟩

/-- The witness of the one input of a transaction built on the toy
channel. -/
def witOf (r : Tx × TxOut) : List (List UInt8) := r.1.inputWitness 0

/-- The payment hash of the toy channel. -/
def paymentHash : List UInt8 := (digest preimage).1

namespace Toy

open PqChain.Tx.Tests.Setup

variable (s : PqChain.Tx.Tests.Setup)

/-- The remote node's success spend of the offered HTLC. -/
def remoteSuccess : Option (Tx × TxOut) :=
  s.sweep (.entry 0) (s.k.offeredHtlc (digest preimage)) (s.half 1 3) 0 0 [preimage]

/-- The remote node's timeout spend of the received HTLC, with a lock
time. -/
def remoteTimeout (lockTime : UInt32) : Option (Tx × TxOut) :=
  s.sweep (.entry 1) (s.k.receivedHtlc (digest preimage) ⟨500010, by decide⟩) (s.half 0 3)
    lockTime 0 []

/-- The revocation spend of `to_local`. -/
def revokeToLocal : Option (Tx × TxOut) :=
  s.sweep .toLocal s.k.toLocalOutput (s.half 1 2) 0 0xfffffffd [secret]

/-- The HTLC-timeout transaction of the offered HTLC with a fee-paying
wallet input and a change output added, and the outputs its inputs spend. -/
def bumped : Option (Tx × List TxOut) := do
  let e ← entries[0]?
  let (prevout, out) ← s.commitOut (.entry 0)
  let t ← spendTx rule 3 (UInt32.ofNat e.expiry.1)
    [⟨prevout, out.value, e.tree s.k, secondLevelLeaf e s.hybrid, 0,
      mat s.remoteHtlcKeys [preimage]⟩, s.coin 9]
    [txOut rule s.k.secondLevel e.amount, payOut]
  pure (t, [out, s.coinOut])

/-- **The preimage is in the witness of a success spend**, and not in the
witness of the HTLC-timeout transaction. -/
def preimageShown : Bool :=
  (remoteSuccess s).map (fun r => reveals32 (witOf r) paymentHash) == some true &&
  (s.second 1).map (fun r => reveals32 (witOf r) paymentHash) == some true &&
  (s.second 0).map (fun r => reveals32 (witOf r) paymentHash) == some false

/-- **The delay.** The sweep of `to_local` satisfies the relative lock of
144 blocks. The revocation spend of `to_local` is accepted and does not. -/
def delayServed : Bool :=
  s.toLocalDelay.map (fun r => (ctxOf r).checkSequence 144) == some true &&
  good (revokeToLocal s) &&
  (revokeToLocal s).map (fun r => (ctxOf r).checkSequence 144) == some false

/-- **The expiry.** The remote node's timeout spend of the received HTLC
satisfies the absolute lock at the expiry and is accepted, for a
transaction with a lock time one block earlier the builder finds no
witness, and the HTLC-timeout transaction of the offered HTLC has the lock
time `cltv_expiry`. -/
def expiryServed : Bool :=
  (remoteTimeout s 500010).map (fun r => (ctxOf r).checkLockTime 500010) == some true &&
  good (remoteTimeout s 500010) &&
  (remoteTimeout s 500009).isNone &&
  (s.second 0).map (fun r => r.1.body.lockTime) == some 500000

/-- **Second-level binding.** The HTLC-timeout transaction with a
fee-paying input and a change output has the view of the one-input
transaction, and both of its inputs are accepted. The remote node's
signature items, the first `shared` items of the witness, are those of the
one-input transaction. The owner's, which sign the whole transaction, are
not. -/
def bumpedBound : Bool :=
  let shared := if s.hybrid then 2 else 1
  match bumped s, s.second 0 with
  | some (t, spent), some (t₀, out) =>
    accepts rule spent 0 t && accepts rule spent 1 t &&
    (singleAcpView ⟨spent, 0, t⟩).isSome &&
    decide (singleAcpView ⟨spent, 0, t⟩ = singleAcpView ⟨[out], 0, t₀⟩) &&
    t.body.outputs.val.length == 2 && t₀.body.outputs.val.length == 1 &&
    (t.inputWitness 0).take shared == (t₀.inputWitness 0).take shared &&
    (t.inputWitness 0).drop shared != (t₀.inputWitness 0).drop shared
  | _, _ => false

/-- Whether a witness item is a P-521 signature item of hash type `0x83`
whose body verifies under the key on the message of the spend through the
leaf. -/
def verifies83 (ctx : SpendContext) (l : Leaf) (key item : List UInt8) : Bool :=
  match sigItem .p521 item with
  | none => false
  | some (hashType, body) =>
    hashType == singleAcp &&
      match leafMessage rule ctx l hashType with
      | none => false
      | some m => rule.schemes.verifyP521 key m.bytes body

/-- **The hypothesis of second-level binding holds on the toy channel.**
For the HTLC-timeout transaction with a fee-paying input and a change
output, against the one-input transaction: every item of the witness
satisfies `OnlySigned` for `remote_htlcpubkey`, for the ECC and for the
hybrid two-key leaf, by `onlySigned_iff`. That is the hypothesis `honly` of
`TwoKey.presigned`. It does not hold vacuously: one item of the witness
verifies under `remote_htlcpubkey` with hash type `0x83` in the leaf the
transaction spends through. The owner's items are in the same witness and
satisfy it because they do not verify under the remote node's key. The
check is not constant: against the HTLC-success transaction of the other
HTLC, which is not the transaction that was signed, it fails. -/
def presignedOnly : Bool :=
  match bumped s, s.second 0, s.second 1 with
  | some (t, spent), some (t₀, out), some (t₁, out₁) =>
    let ctx : SpendContext := ⟨spent, 0, t⟩
    let ctx₀ : SpendContext := ⟨[out], 0, t₀⟩
    let used := if s.hybrid then s.k.timeoutHybrid else s.k.timeoutEcc
    [s.k.timeoutEcc, s.k.timeoutHybrid].all (fun l =>
      (t.inputWitness 0).all (onlySigned rule ctx ctx₀ l s.k.remoteHtlc.1)) &&
    (t.inputWitness 0).any (verifies83 ctx used s.k.remoteHtlc.1) &&
    !(t.inputWitness 0).all (onlySigned rule ctx ⟨[out₁], 0, t₁⟩ used s.k.remoteHtlc.1)
  | _, _, _ => false

/-- **The PTLC-claim transaction.** The first witness item is a P-521
signature item of hash type `0x83`, 133 bytes: the owner's signature, which
in the protocol is a completed pre-signature (PT13). -/
def claimSigned : Bool :=
  s.claim.map (fun r => ((witOf r)[0]?.bind (sigItem .p521)).map (·.1)) == some (some singleAcp) &&
  s.claim.map (fun r => (witOf r)[0]?.map List.length) == some (some 133)

end Toy

#guard Toy.preimageShown eccSetup
#guard Toy.preimageShown statefulSetup
#guard Toy.delayServed eccSetup
#guard Toy.delayServed statefulSetup
#guard Toy.expiryServed eccSetup
#guard Toy.expiryServed statefulSetup
#guard Toy.bumpedBound eccSetup
#guard Toy.bumpedBound statefulSetup
#guard Toy.presignedOnly eccSetup
#guard Toy.presignedOnly statefulSetup
#guard Toy.claimSigned eccSetup
#guard Toy.claimSigned statefulSetup

/-! ## The adaptor interface has a model -/

/-- **A model of the adaptor interface**, over the toy schemes with a P-521
verification that accepts everything. It is degenerate: a pre-signature is
the scalar itself, so it shows only that the interface's fields can hold
together with a `preVerify` that is not constantly false. It is no adaptor
signature scheme. -/
def degenerate : Adaptor ⟨fun _ _ _ => true, fun _ _ _ => true⟩ where
  Scalar := Int
  Point := Int
  base := AddMonoidHom.id Int
  PreSig := Int
  preVerify _ _ T pre := decide (pre = T)
  adapt _ _ := []
  extract pre _ := pre
  Completes _ _ := True
  adapt_completes _ _ := trivial
  adapt_equation _ _ _ _ _ := rfl
  extract_equation _ _ T pre _ h _ _ := by simpa using h

end PqChain.Props.Tests
