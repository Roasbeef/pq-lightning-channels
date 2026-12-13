import PqChain.Props.Disabled

/-!
  # What a `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` signature fixes

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The remote node signs each second-level transaction in advance with
  `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` (HT6), hash type `0x83`, and the
  pre-signatures of a PTLC use the same hash type (PT13). The transaction
  pays no fee, so its broadcaster adds an input and usually an output. This
  module states what such a signature fixes of the transaction it ends up
  in, with btclean's definition of the BIP341 signature message.

  ## What the message reads

  `singleAcpView ctx` is the part of a spend that the message reads under
  that hash type: the transaction's version and lock time, the outpoint and
  the sequence of the input under verification, the output that input
  spends (its amount and script), and the transaction's output at the
  input's own index. The index itself is not in the message.

  * `preimage_singleAcp`: the bytes hashed are a function of that view, the
    hash type and the leaf.
  * `sigMessage_singleAcp_eq`, `leafMessage_singleAcp_eq`: two spends with
    the same view have the same message. So a signature for the one-input,
    one-output second-level transaction verifies in any transaction that
    has the same version and lock time, the same input with the same
    sequence anywhere among its inputs, and the same output at that input's
    index. Every other input and output is free. This direction has no
    cryptographic hypothesis.

  ## What a signature binds

  The other direction is what a node relies on: a transaction accepted with
  the remote node's signature has the output, the lock time and the
  sequence of the transaction the remote node signed. It cannot be proved
  outright, because two different views could hash to the same message. It
  is proved under two hypotheses, each a statement that one hash has no
  collision at the two inputs at hand, in the way btclean states
  `Output.Binding`:

  * `SighashBinding`: the two spends' `TapSighash` preimages do not collide.
  * `OutputHashBinding`: the two outputs' SHA-256 preimages do not collide.

  * `singleAcpView_eq_of_sigMessage_eq`: under those, two spends with the
    same message under hash type `0x83` have the same view.
  * `VerifiesP521.presigned`: if a witness item verifies under a key on
    the spend's message, and that item, whenever it verifies under the key,
    has hash type `0x83` and verifies on the `0x83` message of a
    transaction `ctx₀` (the hypothesis `OnlySigned`, about that item), then
    the spend has the view of `ctx₀`.
  * `TwoKey.presigned`, `TwoKey.lockTime_of_presigned`,
    `TwoKey.output_of_presigned`: a spend through a two-key leaf, every
    witness item of which satisfies `OnlySigned` for `remote_htlcpubkey`,
    has the lock time of the pre-signed second-level transaction, and at
    the input's index its output: the amount and the second-level tree.
  * `VerifiesP521.reveals_presigned`: a witness item of hash type `0x83`
    that verifies in a spend with the view of `ctx₀`, and that carries the
    nonce of a pre-signature which pre-verifies under a point `T` on the
    `0x83` message of `ctx₀`, gives a scalar of `T` by `extract`.

  btclean has the lemma for `SIGHASH_ANYONECANPAY` with all outputs equal
  (`Sighash.Taproot.taproot_anyoneCanPay_eq`) and none for
  `SIGHASH_SINGLE`, and it has no lemma in the binding direction for any
  hash type. Both are proved here from btclean's definitions.

  ## What a reader must add

  `OnlySigned` is where unforgeability enters, and it is a hypothesis
  about the items of the witness at hand: an item that verifies under
  `remote_htlcpubkey` in this spend is of hash type `0x83` and verifies on
  the message of the pre-signed transaction. It does not follow from
  anything here. A reader argues for it from two things outside this
  package: the remote node signed only that message under that key, for
  that leaf (HT6, HT7), and P-521 Schnorr signatures are unforgeable, so
  that whoever built the witness had no other signature under the key to
  put in it. The hypothesis is not about which signatures exist. For a
  Schnorr scheme a signature exists for every message under every key, so a
  hypothesis that no signature on another message verifies would be false
  of the real scheme, and a theorem under it would say nothing.
  `PqChain.Props.Tests` evaluates `OnlySigned` on the toy channel and finds
  it true of a second-level transaction with a fee-paying input added. The
  two binding hypotheses stand for collision resistance of SHA-256. That a
  transaction with lock time `cltv_expiry` cannot confirm before it is the
  consensus rule for lock times, which this package does not connect to.

  With ECC leaves disabled the same binding is needed of the SHRINCS
  signature, and whether the base layer gives SHRINCS signatures this hash
  type is open (rule BL6, open point 1). The theorems here are about the
  P-521 signature.
-/

namespace PqChain.Props

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq BtcLean.Script.Sighash
  BtcLean.Script.Sighash.Taproot LeanScript LeanScript.Pq PqChain.Script

/-- `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`. -/
def singleAcp : UInt8 := 0x83

/-- The hash type `0x83` is one BIP341 defines. -/
theorem singleAcp_valid : isValidHashType singleAcp = true := by decide

/-- The hash type `0x83` carries `SIGHASH_ANYONECANPAY`. -/
theorem singleAcp_anyoneCanPay : anyoneCanPay singleAcp = true := by decide

/-- The hash type `0x83` has output type `SIGHASH_SINGLE`. -/
theorem singleAcp_isSingle : isSingle singleAcp = true := by decide

/-- What a `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` signature message reads of
a spend. -/
structure SingleAcpView where
  /-- The transaction's version. -/
  version : UInt32
  /-- The transaction's lock time. -/
  lockTime : UInt32
  /-- The outpoint of the input under verification. -/
  prevout : OutPoint
  /-- The sequence of the input under verification. -/
  sequence : UInt32
  /-- The output that input spends: its amount and its script. -/
  spent : TxOut
  /-- The transaction's output at the input's index: its amount and its
  script. -/
  output : TxOut
  deriving DecidableEq

/-- The view of a spend, if the transaction has an input, a spent output
and an output at the index under verification. -/
def singleAcpView (ctx : SpendContext) : Option SingleAcpView :=
  match ctx.tx.body.inputs.val[ctx.index]?, ctx.spentOutputs[ctx.index]?,
    ctx.tx.body.outputs.val[ctx.index]? with
  | some input, some spent, some output =>
    some ⟨ctx.tx.body.version, ctx.tx.body.lockTime, input.prevout, input.sequence, spent, output⟩
  | _, _, _ => none

/-- The bytes of the signature message after the hash type, as a function
of the view. -/
def singleAcpFields (v : SingleAcpView) : List UInt8 :=
  Codec.encode v.version ++ (Codec.encode v.lockTime ++ 2 :: (Codec.encode v.prevout ++
    (Codec.encode v.spent.value ++ (Codec.encode v.spent.scriptPubKey ++
      (Codec.encode v.sequence ++ Sha256.sha256 (Codec.encode v.output))))))

/-- **The bytes a `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` signature hashes.**
For a hash type with both flags, the `TapSighash` preimage of a spend in a
leaf is defined exactly when the hash type is valid, there is one spent
output for each input and the spend has a view, and then it is the epoch
byte, the hash type, the fields of the view and the leaf's extension. -/
theorem preimage_singleAcp (ctx : SpendContext) {hashType : UInt8}
    (hacp : anyoneCanPay hashType = true) (hsingle : isSingle hashType = true)
    (ext : ScriptPathExtension) :
    Taproot.preimage ctx.tx ctx.index ctx.spentOutputs hashType none (some ext) =
      if isValidHashType hashType = true ∧
          ctx.spentOutputs.length = ctx.tx.body.inputs.val.length then
        (singleAcpView ctx).map fun v => 0x00 :: (hashType :: singleAcpFields v ++ ext.encode)
      else none := by
  unfold Taproot.preimage Taproot.sigMsg Taproot.MessageDefined singleAcpView
  rw [inputCommitments_getElem?]
  by_cases hv : isValidHashType hashType = true ∧
      ctx.spentOutputs.length = ctx.tx.body.inputs.val.length
  · obtain ⟨hv₁, hv₂⟩ := hv
    cases hout : ctx.tx.body.outputs.val[ctx.index]? with
    | none =>
      have : ¬ ctx.index < ctx.tx.body.outputs.val.length := by
        simpa using List.getElem?_eq_none_iff.mp hout
      cases ctx.tx.body.inputs.val[ctx.index]? <;> cases ctx.spentOutputs[ctx.index]? <;>
        simp [hv₁, hv₂, hsingle, this]
    | some output =>
      have : ctx.index < ctx.tx.body.outputs.val.length := by
        by_contra hlt
        rw [List.getElem?_eq_none (by omega)] at hout
        cases hout
      have hget : ctx.tx.body.outputs.val[ctx.index] = output := by
        simpa [List.getElem?_eq_getElem this] using hout
      cases ctx.tx.body.inputs.val[ctx.index]? <;> cases ctx.spentOutputs[ctx.index]? <;>
        simp [hv₁, hv₂, hsingle, hacp, this, sigMsgFields, shaSingleOutput, hget,
          singleAcpFields]
  · simp only [hv, ↓reduceIte]
    have : ¬ (isValidHashType hashType = true ∧
        ctx.spentOutputs.length = ctx.tx.body.inputs.val.length ∧
        (isSingle hashType = true → ctx.index < ctx.tx.body.outputs.val.length)) :=
      fun h => hv ⟨h.1, h.2.1⟩
    simp [this]

/-- The signature message of a spend in a leaf is the tagged hash of its
preimage. -/
theorem sigMessage_eq_some_iff {ctx : SpendContext} {leaf : Hash256} {hashType : UInt8}
    {position : UInt32} {m : Hash256} :
    sigMessage ctx leaf hashType position = some m ↔
      ∃ bytes, Taproot.preimage ctx.tx ctx.index ctx.spentOutputs hashType none
          (some { tapleafHash := leaf, codeSeparatorPosition := position }) = some bytes ∧
        m.bytes = Secp256k1.taggedHash "TapSighash" bytes := by
  unfold sigMessage Sighash.taproot
  cases Taproot.preimage ctx.tx ctx.index ctx.spentOutputs hashType none
      (some { tapleafHash := leaf, codeSeparatorPosition := position }) with
  | none => simp
  | some bytes =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    constructor
    · rintro rfl; rfl
    · intro h; exact Subtype.ext h.symm

/-! ## Two spends with the same view have the same message -/

/-- **Equal views give equal messages.** For a hash type with
`SIGHASH_SINGLE` and `SIGHASH_ANYONECANPAY`, two spends, each with one spent
output for each input, that have the same view have the same signature
message in the same leaf. Their other inputs and outputs, and the index of
the input, may differ. -/
theorem sigMessage_singleAcp_eq {ctx₁ ctx₂ : SpendContext} {hashType : UInt8}
    (hacp : anyoneCanPay hashType = true) (hsingle : isSingle hashType = true)
    (hlen₁ : ctx₁.spentOutputs.length = ctx₁.tx.body.inputs.val.length)
    (hlen₂ : ctx₂.spentOutputs.length = ctx₂.tx.body.inputs.val.length)
    (hview : singleAcpView ctx₁ = singleAcpView ctx₂) (leaf : Hash256) (position : UInt32) :
    sigMessage ctx₁ leaf hashType position = sigMessage ctx₂ leaf hashType position := by
  unfold sigMessage Sighash.taproot
  rw [preimage_singleAcp ctx₁ hacp hsingle, preimage_singleAcp ctx₂ hacp hsingle, hview]
  simp [hlen₁, hlen₂]

/-- **Equal views give equal messages, in a leaf of an output.** The form
of `sigMessage_singleAcp_eq` for hash type `0x83` and the message of a
spend through a leaf. A pre-signature or a signature over the one-input
second-level, PTLC-success or PTLC-claim transaction is one for the message
of any transaction with the same view. -/
theorem leafMessage_singleAcp_eq (rule : Rule) {ctx₁ ctx₂ : SpendContext} (l : Leaf)
    (hlen₁ : ctx₁.spentOutputs.length = ctx₁.tx.body.inputs.val.length)
    (hlen₂ : ctx₂.spentOutputs.length = ctx₂.tx.body.inputs.val.length)
    (hview : singleAcpView ctx₁ = singleAcpView ctx₂) :
    leafMessage rule ctx₁ l singleAcp = leafMessage rule ctx₂ l singleAcp :=
  sigMessage_singleAcp_eq singleAcp_anyoneCanPay singleAcp_isSingle hlen₁ hlen₂ hview _ _

/-! ## Two spends with the same message have the same view -/

/-- The `TapSighash` preimages of two spends do not collide: if both are
defined and have the same tagged hash, they are the same bytes. A
hypothesis about SHA-256 at these two inputs, not proved. -/
def SighashBinding (ctx₁ ctx₂ : SpendContext) (leaf₁ leaf₂ : Hash256) (hashType : UInt8)
    (position₁ position₂ : UInt32) : Prop :=
  ∀ b₁ b₂,
    Taproot.preimage ctx₁.tx ctx₁.index ctx₁.spentOutputs hashType none
      (some { tapleafHash := leaf₁, codeSeparatorPosition := position₁ }) = some b₁ →
    Taproot.preimage ctx₂.tx ctx₂.index ctx₂.spentOutputs hashType none
      (some { tapleafHash := leaf₂, codeSeparatorPosition := position₂ }) = some b₂ →
    Secp256k1.taggedHash "TapSighash" b₁ = Secp256k1.taggedHash "TapSighash" b₂ → b₁ = b₂

/-- The serializations of the two spends' outputs at their indices do not
collide under SHA-256. A hypothesis about SHA-256 at these two inputs, not
proved. -/
def OutputHashBinding (ctx₁ ctx₂ : SpendContext) : Prop :=
  ∀ o₁ o₂, ctx₁.tx.body.outputs.val[ctx₁.index]? = some o₁ →
    ctx₂.tx.body.outputs.val[ctx₂.index]? = some o₂ →
    Sha256.sha256 (Codec.encode o₁) = Sha256.sha256 (Codec.encode o₂) →
    (Codec.encode o₁ : List UInt8) = Codec.encode o₂

/-- Two encodings followed by tails are equal only if the values and the
tails are. -/
theorem encode_append_inj {α : Type} [Codec α] {a b : α} {r s : List UInt8}
    (h : Codec.encode a ++ r = Codec.encode b ++ s) : a = b ∧ r = s := by
  have ha := Codec.decode_encode a r
  rw [h, Codec.decode_encode] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  exact ⟨ha.1.symm, ha.2.symm⟩

/-- The view of a spend, written out. -/
theorem singleAcpView_eq_some {ctx : SpendContext} {v : SingleAcpView}
    (h : singleAcpView ctx = some v) :
    v.version = ctx.tx.body.version ∧ v.lockTime = ctx.tx.body.lockTime ∧
      (∃ input, ctx.tx.body.inputs.val[ctx.index]? = some input ∧ v.prevout = input.prevout ∧
        v.sequence = input.sequence) ∧
      ctx.spentOutputs[ctx.index]? = some v.spent ∧
      ctx.tx.body.outputs.val[ctx.index]? = some v.output := by
  unfold singleAcpView at h
  split at h
  · rename_i input spent output hin hsp hout
    cases h
    exact ⟨rfl, rfl, ⟨input, hin, rfl, rfl⟩, hsp, hout⟩
  · cases h

/-- **Equal messages give equal views.** For a hash type with
`SIGHASH_SINGLE` and `SIGHASH_ANYONECANPAY`, if two spends have the same
signature message, each in a leaf, and neither the two `TapSighash`
preimages nor the two outputs' SHA-256 preimages collide, then the two
spends have the same view: the same version, lock time, signed input with
its sequence, spent output, and output at the input's index.

Hypotheses: `SighashBinding` and `OutputHashBinding`, which stand for
collision resistance of SHA-256 at these inputs. -/
theorem singleAcpView_eq_of_sigMessage_eq {ctx₁ ctx₂ : SpendContext} {leaf₁ leaf₂ : Hash256}
    {hashType : UInt8} {position₁ position₂ : UInt32} {m : Hash256}
    (hacp : anyoneCanPay hashType = true) (hsingle : isSingle hashType = true)
    (hsighash : SighashBinding ctx₁ ctx₂ leaf₁ leaf₂ hashType position₁ position₂)
    (hout : OutputHashBinding ctx₁ ctx₂)
    (h₁ : sigMessage ctx₁ leaf₁ hashType position₁ = some m)
    (h₂ : sigMessage ctx₂ leaf₂ hashType position₂ = some m) :
    ∃ v, singleAcpView ctx₁ = some v ∧ singleAcpView ctx₂ = some v := by
  obtain ⟨b₁, hb₁, hm₁⟩ := sigMessage_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, hm₂⟩ := sigMessage_eq_some_iff.mp h₂
  have hb := hsighash b₁ b₂ hb₁ hb₂ (hm₁.symm.trans hm₂)
  rw [preimage_singleAcp ctx₁ hacp hsingle] at hb₁
  rw [preimage_singleAcp ctx₂ hacp hsingle] at hb₂
  split at hb₁
  swap
  · cases hb₁
  split at hb₂
  swap
  · cases hb₂
  cases hv₁ : singleAcpView ctx₁ with
  | none => rw [hv₁] at hb₁; cases hb₁
  | some v₁ =>
    cases hv₂ : singleAcpView ctx₂ with
    | none => rw [hv₂] at hb₂; cases hb₂
    | some v₂ =>
      rw [hv₁] at hb₁
      rw [hv₂] at hb₂
      simp only [Option.map_some, Option.some.injEq] at hb₁ hb₂
      rw [← hb₁, ← hb₂] at hb
      simp only [List.cons.injEq, true_and, singleAcpFields, List.append_assoc,
        List.cons_append] at hb
      obtain ⟨hversion, hb⟩ := encode_append_inj hb
      obtain ⟨hlock, hb⟩ := encode_append_inj hb
      simp only [List.cons.injEq, true_and] at hb
      obtain ⟨hprev, hb⟩ := encode_append_inj hb
      obtain ⟨hvalue, hb⟩ := encode_append_inj hb
      obtain ⟨hscript, hb⟩ := encode_append_inj hb
      obtain ⟨hseq, hb⟩ := encode_append_inj hb
      have hsha := (List.append_inj hb (by simp [Sha256.sha256_length])).1
      have ho₁ := (singleAcpView_eq_some hv₁).2.2.2.2
      have ho₂ := (singleAcpView_eq_some hv₂).2.2.2.2
      have houtput : v₁.output = v₂.output := encode_injective (hout _ _ ho₁ ho₂ hsha)
      refine ⟨v₁, rfl, ?_⟩
      congr 1
      obtain ⟨_, _, _, _, ⟨_, _⟩, _⟩ := v₁
      obtain ⟨_, _, _, _, ⟨_, _⟩, _⟩ := v₂
      simp_all

/-! ## A signature made in advance -/

variable {k : CommitKeys} {rule : Rule} {ctx ctx₀ : SpendContext} {d : Output}
  {wit : List (List UInt8)} {l : Leaf} {item key : List UInt8}

/-- **The witness item is the signature made in advance.** If the item is
a P-521 signature item that verifies under the key on the message of the
spend `ctx` through leaf `l`, then its hash type is `0x83` and that message
is the `0x83` message of the spend `ctx₀` through the same leaf.

This is a hypothesis about one item of a witness, and it is where
unforgeability enters. It is not proved and does not follow from anything
in this package. A reader argues for it from two facts: the holder of the
key signed, for this leaf, only the `0x83` message of the transaction of
`ctx₀`, and signatures under the key are unforgeable, so the builder of the
witness had no other signature under the key to use.

It is stated about the item and not about the key, on purpose. The form
"every message of this spend on which some signature verifies under the key
is the `0x83` message of `ctx₀`" is false of any Schnorr scheme: a valid
signature exists for every message, unforgeability says only that it is
hard to find, and the message of hash type `0x03` is defined whenever the
one of hash type `0x83` is. So that form contradicts the existence of a
signature on every message as soon as one item verifies, and a theorem
under it is vacuous. `onlySigned_iff` gives a function that decides the
present form, and `PqChain.Props.Tests` evaluates it to true on the toy
channel. -/
def OnlySigned (rule : Rule) (ctx ctx₀ : SpendContext) (l : Leaf) (key item : List UInt8) :
    Prop :=
  ∀ hashType body m, sigItem .p521 item = some (hashType, body) →
    leafMessage rule ctx l hashType = some m →
    rule.schemes.verifyP521 key m.bytes body = true →
    hashType = singleAcp ∧ leafMessage rule ctx₀ l singleAcp = some m

/-- Decides `OnlySigned` for an item: it is no P-521 signature item, or the
spend has no message for its hash type, or its body does not verify under
the key, or its hash type is `0x83` and the message is that of `ctx₀`. -/
def onlySigned (rule : Rule) (ctx ctx₀ : SpendContext) (l : Leaf) (key item : List UInt8) :
    Bool :=
  match sigItem .p521 item with
  | none => true
  | some (hashType, body) =>
    match leafMessage rule ctx l hashType with
    | none => true
    | some m =>
      !rule.schemes.verifyP521 key m.bytes body ||
        (decide (hashType = singleAcp) && decide (leafMessage rule ctx₀ l singleAcp = some m))

/-- `onlySigned` decides `OnlySigned`. -/
theorem onlySigned_iff :
    onlySigned rule ctx ctx₀ l key item = true ↔ OnlySigned rule ctx ctx₀ l key item := by
  unfold onlySigned OnlySigned
  split
  · rename_i hi
    simp [hi]
  · rename_i hashType body hi
    split
    · rename_i hm
      simp only [true_iff]
      intro _ _ _ hi' hm'
      rw [hi] at hi'
      cases hi'
      rw [hm] at hm'
      cases hm'
    · rename_i m hm
      simp only [hi, Option.some.injEq, Prod.mk.injEq, and_imp, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro h _ _ _ rfl rfl hm' hv
        rw [hm] at hm'
        cases hm'
        rcases h with h | h
        · rw [h] at hv
          cases hv
        · exact h
      · intro h
        by_cases hv : rule.schemes.verifyP521 key m.bytes body = true
        · exact .inr (h _ _ _ rfl rfl hm hv)
        · exact .inl (by simpa using hv)

/-- The two binding hypotheses for a spend and a transaction signed in
advance, in a leaf of an output. -/
def PresignedBinding (rule : Rule) (ctx ctx₀ : SpendContext) (l : Leaf) : Prop :=
  SighashBinding ctx ctx₀ (tapleafHash (rule.leafVersion l.kind) l.script)
      (tapleafHash (rule.leafVersion l.kind) l.script) singleAcp 0xFFFFFFFF 0xFFFFFFFF ∧
    OutputHashBinding ctx ctx₀

/-- **A spend with a signature made in advance has the transaction's
view.** If a witness item verifies under a key on the message of the spend
`ctx` through a leaf, and that item is the signature made in advance over
`ctx₀` (`OnlySigned`), then under the two binding hypotheses `ctx` and
`ctx₀` have the same view.

Hypotheses: `OnlySigned` for the item, and `PresignedBinding`. -/
theorem VerifiesP521.presigned (h : VerifiesP521 rule ctx l item key)
    (honly : OnlySigned rule ctx ctx₀ l key item) (hbind : PresignedBinding rule ctx ctx₀ l) :
    ∃ v, singleAcpView ctx = some v ∧ singleAcpView ctx₀ = some v := by
  obtain ⟨hashType, body, m, hi, hm, hv⟩ := h
  obtain ⟨rfl, hm₀⟩ := honly hashType body m hi hm hv
  exact singleAcpView_eq_of_sigMessage_eq singleAcp_anyoneCanPay singleAcp_isSingle hbind.1
    hbind.2 hm hm₀

/-- **Second-level binding.** A spend through a two-key leaf, every
witness item of which that verifies under `remote_htlcpubkey` is the
signature the remote node made in advance over the transaction of `ctx₀`
for that leaf, has the view of `ctx₀`: the same version and lock time, the
same input with the same sequence, and at the input's index the same
output.

Hypotheses: for the ECC and the hybrid two-key leaf, `OnlySigned` for every
item of the witness, and `PresignedBinding`. -/
theorem TwoKey.presigned (h : TwoKey k rule ctx d wit)
    (honly : ∀ l, l = k.timeoutEcc ∨ l = k.timeoutHybrid →
      ∀ item ∈ wit, OnlySigned rule ctx ctx₀ l k.remoteHtlc.1 item)
    (hbind : ∀ l, l = k.timeoutEcc ∨ l = k.timeoutHybrid → PresignedBinding rule ctx ctx₀ l) :
    ∃ v, singleAcpView ctx = some v ∧ singleAcpView ctx₀ = some v := by
  rcases h with ⟨-, -, hr⟩ | ⟨-, -, hr, -⟩
  · obtain ⟨item, hmem, hv⟩ := hr.p521 k.remoteHtlc.2
    exact hv.presigned (honly _ (.inl rfl) item hmem) (hbind _ (.inl rfl))
  · obtain ⟨item, hmem, hv⟩ := hr.p521 k.remoteHtlc.2
    exact hv.presigned (honly _ (.inr rfl) item hmem) (hbind _ (.inr rfl))

/-- **The lock time of a second-level spend.** Under the hypotheses of
`TwoKey.presigned`, the spending transaction has the lock time and the
version of the transaction the remote node signed. For an HTLC-timeout or
PTLC-timeout transaction that lock time is `cltv_expiry` (HT4). So a spend
through a two-key leaf whose witness items under `remote_htlcpubkey` are
the signatures made in advance has the lock time `cltv_expiry`. It does not
say that no other spend through the leaf is accepted: one with another
signature under that key is, and that such a signature cannot be made is
unforgeability, which is not stated here. -/
theorem TwoKey.lockTime_of_presigned (h : TwoKey k rule ctx d wit)
    (honly : ∀ l, l = k.timeoutEcc ∨ l = k.timeoutHybrid →
      ∀ item ∈ wit, OnlySigned rule ctx ctx₀ l k.remoteHtlc.1 item)
    (hbind : ∀ l, l = k.timeoutEcc ∨ l = k.timeoutHybrid → PresignedBinding rule ctx ctx₀ l) :
    ctx.tx.body.lockTime = ctx₀.tx.body.lockTime ∧
      ctx.tx.body.version = ctx₀.tx.body.version := by
  obtain ⟨v, hv, hv₀⟩ := h.presigned honly hbind
  obtain ⟨h₁, h₂, -⟩ := singleAcpView_eq_some hv
  obtain ⟨h₃, h₄, -⟩ := singleAcpView_eq_some hv₀
  exact ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩

/-- **The output of a second-level spend.** Under the hypotheses of
`TwoKey.presigned`, the spending transaction's output at the index of the
input is the output of the transaction the remote node signed, at that
transaction's index: the same amount and the same script, which for a
second-level transaction is the second-level tree (HT5). -/
theorem TwoKey.output_of_presigned (h : TwoKey k rule ctx d wit)
    (honly : ∀ l, l = k.timeoutEcc ∨ l = k.timeoutHybrid →
      ∀ item ∈ wit, OnlySigned rule ctx ctx₀ l k.remoteHtlc.1 item)
    (hbind : ∀ l, l = k.timeoutEcc ∨ l = k.timeoutHybrid → PresignedBinding rule ctx ctx₀ l) :
    ∃ output, ctx.tx.body.outputs.val[ctx.index]? = some output ∧
      ctx₀.tx.body.outputs.val[ctx₀.index]? = some output := by
  obtain ⟨v, hv, hv₀⟩ := h.presigned honly hbind
  exact ⟨v.output, (singleAcpView_eq_some hv).2.2.2.2, (singleAcpView_eq_some hv₀).2.2.2.2⟩

/-! ## A pre-signature and the point it is under -/

/-- **A completed pre-signature of the pre-signed transaction reveals the
scalar of its point.** Let a witness item of hash type `0x83` verify under
a key in the spend `ctx` through a leaf, let `ctx` have the view of a spend
`ctx₀`, and let `pre` be a pre-signature that pre-verifies for that key
under a point `T` on the `0x83` message of `ctx₀` through the same leaf. If
the item's body carries the nonce of `pre`, then `extract` applied to `pre`
and the body is a scalar of `T`.

Unlike `VerifiesP521.reveals`, this names the hash type, the transaction
the pre-signature was made over and the point. The message of the spend is
the message of `ctx₀` by `leafMessage_singleAcp_eq`, with no cryptographic
hypothesis, so the pre-signature made over the one-input transaction
(PT13) is for the message of the transaction with a fee-paying input added.

Hypotheses: the adaptor interface with its laws; one spent output for each
input of both transactions; equal views; `preVerify` on the message of
`ctx₀`; and `Completes`. That the item in the witness does complete the
other node's pre-signature is not proved: it needs unforgeability under
the key and that its holder made no other signature on that message. -/
theorem VerifiesP521.reveals_presigned (A : Adaptor rule.schemes) {body : List UInt8}
    {m₀ : Hash256} {T : A.Point} {pre : A.PreSig} (h : VerifiesP521 rule ctx l item key)
    (hitem : sigItem .p521 item = some (singleAcp, body))
    (hlen : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (hlen₀ : ctx₀.spentOutputs.length = ctx₀.tx.body.inputs.val.length)
    (hview : singleAcpView ctx = singleAcpView ctx₀)
    (hm₀ : leafMessage rule ctx₀ l singleAcp = some m₀)
    (hpre : A.preVerify key m₀.bytes T pre = true) (hc : A.Completes pre body) :
    A.base (A.extract pre body) = T := by
  obtain ⟨hashType, body', m, hi, hm, hv⟩ := h
  rw [hitem] at hi
  cases hi
  rw [leafMessage_singleAcp_eq rule l hlen hlen₀ hview, hm₀] at hm
  cases hm
  exact A.extract_equation key _ T pre body hpre hv hc

end PqChain.Props
