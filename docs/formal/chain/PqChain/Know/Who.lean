import PqChain.Know.Exists

/-!
  # Which party has a step for each output

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. P-521 is not post-quantum, and nothing here
  assumes that any problem is hard.

  `PqChain.Know.Exists` says a step exists when its leaf is ready. This
  module says whose view makes it ready: for every output of a published
  commitment, the party that holds the keys the leaf names, under the
  condition the leaf states, has a step that spends it, and the base-layer
  rule accepts its witness. The material is `View.material`, computed from
  the party's view with libp521's P-521 signer and the reference SHRINCS
  signer, under a rule whose verification is those schemes' (`Real`).

  | Theorem | Output | Who | Condition |
  |---|---|---|---|
  | `toLocal_owner` | `to_local`, second-level | owner | the input's sequence is `to_self_delay`, version 2 or more |
  | `toLocal_revoked` | `to_local`, second-level | remote | the owner's per-commitment secret is revealed |
  | `toRemote_remote` | `to_remote`, PTLC claim | remote | none |
  | `entry_revoked` | HTLC or PTLC | remote | the owner's per-commitment secret is revealed |
  | `offeredHtlc_remote` | offered HTLC | remote | the payment preimage is known |
  | `receivedEntry_remote` | received HTLC or PTLC | remote | the lock time has reached `cltv_expiry` |
  | `secondLevel_owner` | HTLC or PTLC | owner | the counterparty's second-level signatures are held; for a received HTLC, the preimage is known |
  | `offeredPtlc_remote` | offered PTLC | remote | the owner's signature is held: the owner's pre-signature completed with the adaptor secret |

  Each theorem concludes `Steps`: the machine takes the step from any
  published state in which the output is unspent and its outpoint was not
  spent before, and the rule accepts the step's witness for the output.
  The anchor is not in the table: `bump_exists` in `PqChain.Know.Exists`
  says only that `step` returns a move when the wallet coin's leaf is
  ready, and the anchor has no tree for the rule to check.

  ## What a party holds

  `HoldsP521 key M` says the view holds a P-521 secret whose public key is
  `key`, and `HoldsShrincs key M` a SHRINCS secret whose key is `key`. Each
  carries the hypothesis that its signer returns a signature on the
  messages `M` admits (`SignsP521`, `SignsShrincs`). Every theorem below
  takes `M` to be `StepSighash`, the one signature hash of the step's own
  spend. Each signer can refuse a message (libp521's on a zero nonce
  hash, SHRINCS's when grinding finds no counter), so a key need not sign
  every message; that is argued here, not proved. The revocation key of a
  revoked commitment is held by the remote node exactly when it holds its own
  revocation basepoint secret and has received the owner's per-commitment
  secret: `holdsP521_revocation`.

  What a party has from its counterparty is `Countersigned`: on every
  spend the builder signs, the material can sign for the counterparty's
  key. `countersigned_received` gives it from a received signature the
  checker accepts, and `countersigned_adaptor` from a received
  pre-signature completed with a held adaptor scalar.

  ## What these do not say

  * **They say a step exists, not that only this party has it.** That
    another party has no accepted witness for the same leaf needs that
    signatures cannot be forged; `PqChain.Know.Exclusive` states that part
    under named hypotheses tied to the VCVio games.
  * **The conditions are on the spending transaction.** That the chain
    has reached the lock time or the delay is the chain's rule, and is
    not modelled.
  * **The commitment must still be published and the output unspent.**
    The outpoint not being spent before is a hypothesis of every theorem
    (`fire` checks it), because a run does not prove transaction ids
    unique.
-/

namespace PqChain.Know

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
  PqChain.Script PqChain.Tx PqChain.Flow PqChain.Props

/-- **The rule's verification is the real schemes'**: libp521's P-521
Schnorr verification, and the reference SHRINCS verification under the
context string `cs`. -/
structure Real (rule : Rule) (cs : List UInt8) : Prop where
  /-- P-521 verification is libp521's. -/
  p521 : rule.schemes.verifyP521 = Ecc.verify
  /-- SHRINCS verification is the reference's under `cs`. -/
  shrincs : rule.schemes.verifyShrincs = Shrincs.shrincsVerifier cs

/-- **The machine takes a step for a channel output**: the step fires from
the state, spends that output, and the base-layer rule accepts its input's
witness for the output's tree. -/
def Steps (rule : Rule) (s : State) (a : Action) (slot : Slot) : Prop :=
  ∃ m, fire rule s a = some m ∧ m.spends = [slot] ∧ ∃ t, m.tx = some t ∧
    ∀ flags, Active rule flags → ∀ d, slot.kind.tree = some d →
      verifyOutput rule flags ⟨[slot.kind.txOut rule], 0, t⟩ (t.inputWitness 0)
        (d.root rule) = .ok ()

/-- A row of the table that spends one channel output with no wallet coin
is a step of the machine from a published state whose outpoint is
fresh. -/
theorem steps_of {rule : Rule} {s : State} {unspent : List Slot}
    (hs : s.phase = .published unspent) {a : Action} {slot : Slot}
    (h : ∃ m, step rule (.published unspent) a = some m ∧ m.spends = [slot] ∧ m.wallet = [] ∧
      m.tx.isSome)
    (hfresh : slot.outpoint ∉ s.spent) : Steps rule s a slot := by
  obtain ⟨m, hstep, hsp, hw, htx⟩ := h
  obtain ⟨hfire, hacc⟩ := fire_one hs hstep hsp hw htx hfresh
  exact ⟨m, hfire, hsp, hacc⟩

namespace View

variable {H : Ecc.HashToScalar} {cs : List UInt8} {rule : Rule} {v : View}

/-- **The view holds a P-521 key for the messages `M`**: a secret whose
public key it is, on which libp521's signer returns a signature for every
message `M` admits. The theorems below take `M` to be `StepSighash`, the
one signature hash of the step's own spend, because libp521's checked
signer refuses a message whose nonce hash is zero, so a key need not sign
every message. -/
def HoldsP521 (H : Ecc.HashToScalar) (v : View) (key : List UInt8)
    (M : List UInt8 → Prop) : Prop :=
  ∃ s ∈ v.p521Secrets H, Ecc.publicKey s = some key ∧ ∀ msg, M msg → SignsP521 v.holds.aux s msg

/-- **The view holds a SHRINCS key for the messages `M`**: a secret that
generates it, on which the reference signer returns a signature for every
message `M` admits. The signer can refuse a message on the stateful path
when grinding finds no counter that fits, so here too `M` is the step's
own signature hash. -/
def HoldsShrincs (cs : List UInt8) (v : View) (key : List UInt8) (M : List UInt8 → Prop) :
    Prop :=
  ∃ s ∈ v.holds.shrincs, ∃ k, s.key = some k ∧ k.pubkey = key ∧
    ∀ msg, M msg → SignsShrincs cs k s.ctr msg

/-- A held P-521 key signs on a leaf whose signature hash it signs. -/
theorem HoldsP521.able {ctx : SpendContext} {l : Leaf} {key : List UInt8} {h : Hash256}
    {M : List UInt8 → Prop} (hr : Real rule cs) (hk : HoldsP521 H v key M)
    (hkey : key.length = 66) (hh : Output.leafSighash rule ctx l = some h) (hm : M h.bytes) :
    Able (Output.leafEnv rule ctx l) (v.material H cs rule ctx l) key := by
  obtain ⟨s, hs, hpub, hsign⟩ := hk
  exact able_p521 hr.p521 hs hpub hkey hh (hsign _ hm)

/-- A held SHRINCS key signs on a PQC leaf whose signature hash it
signs. -/
theorem HoldsShrincs.able {ctx : SpendContext} {l : Leaf} {key : List UInt8} {h : Hash256}
    {M : List UInt8 → Prop} (hr : Real rule cs) (hk : HoldsShrincs cs v key M)
    (hkey : key.length = 48) (hkind : l.kind = .pqc)
    (hh : Output.leafSighash rule ctx l = some h) (hm : M h.bytes) :
    Able (Output.leafEnv rule ctx l) (v.material H cs rule ctx l) key := by
  obtain ⟨s, hs, k, hk, hpub, hsign⟩ := hk
  exact able_shrincs hr.shrincs hs hk hpub hkey hkind hh (hsign _ hm)

/-- **The remote node holds the revocation key of a revoked commitment**
when it holds its revocation basepoint secret `rb` and has received the
owner's per-commitment secret: the revocation private key is computed from
the two (KY1). -/
theorem holdsP521_revocation {rb : Nat} {secret : List UInt8} {M : List UInt8 → Prop}
    (hrb : rb ∈ v.holds.revocationBases) (hrbn : rb < P521.Spec.n)
    (hsec : secret ∈ v.received.secrets)
    (h0 : 0 < Ecc.revocationPriv H rb (Ecc.commitScalar H secret))
    (hsign : ∀ msg, M msg → SignsP521 v.holds.aux
      (P521.Spec.be 66 (Ecc.revocationPriv H rb (Ecc.commitScalar H secret))).toList msg) :
    HoldsP521 H v (Ecc.xonly (Ecc.revocationPub H (rb • P521.Spec.generator)
      (Ecc.commitPoint H secret))) M := by
  have hn : Ecc.revocationPriv H rb (Ecc.commitScalar H secret) < P521.Spec.n :=
    Nat.mod_lt _ P521.Spec.prime_n.pos
  have hpub := Ecc.publicKey_be h0 hn
  rw [Ecc.revocation_of_secret] at hpub
  refine ⟨_, ?_, hpub, hsign⟩
  simp only [p521Secrets, List.mem_append, List.mem_flatMap, List.mem_map]
  right
  refine ⟨rb, hrb, secret, hsec, ?_⟩
  rw [Ecc.revocationPrivJ_eq H hrbn (Nat.mod_lt _ P521.Spec.prime_n.pos)]
  rfl

/-- **The signature hash a one-input step signs**: the leaf's signature
hash on a spend the builder signs. The sighash reads no witness, so this
is one message for a given plan, outputs and leaf. -/
def StepSighash (rule : Rule) (version lockTime : UInt32) (p : InputPlan) (outputs : List TxOut)
    (l : Leaf) (msg : List UInt8) : Prop :=
  ∃ ctx h, OneSpend version lockTime p outputs ctx ∧ Output.leafSighash rule ctx l = some h ∧
    msg = h.bytes

/-- **The material can sign for a key on every spend a one-input builder
signs**: what a party has from its counterparty. -/
def Countersigned (rule : Rule) (version lockTime : UInt32) (p : InputPlan)
    (outputs : List TxOut) (l : Leaf) (m : Mat) (key : List UInt8) : Prop :=
  ∀ ctx, OneSpend version lockTime p outputs ctx → Able (Output.leafEnv rule ctx l) (m ctx l) key

/-- A received signature that the checker accepts on every spend the
builder signs is a countersignature. -/
theorem countersigned_received {version lockTime : UInt32} {p : InputPlan}
    {outputs : List TxOut} {l : Leaf} {key item : List UInt8}
    (hmem : (key, item) ∈ v.received.sigs) (hne : item ≠ []) (hshort : Short item)
    (hok : ∀ ctx, OneSpend version lockTime p outputs ctx →
      (Output.leafEnv rule ctx l).sigOk item key = true) :
    Countersigned rule version lockTime p outputs l (v.material H cs rule) key :=
  fun ctx hctx => able_received hmem hne (hok ctx hctx) hshort

/-- A received pre-signature that pre-verifies on the leaf's signature hash
of every spend the builder signs, under the adaptor point of a scalar the
view holds, is a countersignature once completed. -/
theorem countersigned_adaptor {version lockTime : UInt32} {p : InputPlan}
    {outputs : List TxOut} {l : Leaf} {key : List UInt8} {pre tp : P521.Bytes}
    {t : P521.Spec.SchnorrCurve.Scalar} (hr : Real rule cs)
    (hmem : (key, pre) ∈ v.received.preSigs) (ht : t.val ∈ v.holds.scalars)
    (hkey : key.length = 66) (hc : Ecc.compress (t • P521.Spec.generator) = some tp)
    (hpre : ∀ ctx h, OneSpend version lockTime p outputs ctx →
      Output.leafSighash rule ctx l = some h →
      P521.Spec.preVerify P521.Spec.shake key.toArray h.bytes.toArray tp pre = true) :
    Countersigned rule version lockTime p outputs l (v.material H cs rule) key := by
  intro ctx hctx
  obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) l
  exact able_adaptor hr.p521 hmem ht hkey hh hc (hpre ctx h hctx hh)

/-- A key the view holds is one it can sign for on every spend. -/
theorem HoldsP521.countersigned {version lockTime : UInt32} {p : InputPlan}
    {outputs : List TxOut} {l : Leaf} {key : List UInt8} (hr : Real rule cs)
    (hk : HoldsP521 H v key (StepSighash rule version lockTime p outputs l))
    (hkey : key.length = 66) :
    Countersigned rule version lockTime p outputs l (v.material H cs rule) key := by
  intro ctx hctx
  obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) l
  exact hk.able hr hkey hh ⟨ctx, h, hctx, hh, rfl⟩

/-- A SHRINCS key the view holds is one it can sign for on every spend
through a PQC leaf. -/
theorem HoldsShrincs.countersigned {version lockTime : UInt32} {p : InputPlan}
    {outputs : List TxOut} {l : Leaf} {key : List UInt8} (hr : Real rule cs)
    (hk : HoldsShrincs cs v key (StepSighash rule version lockTime p outputs l))
    (hkey : key.length = 48) (hkind : l.kind = .pqc) :
    Countersigned rule version lockTime p outputs l (v.material H cs rule) key := by
  intro ctx hctx
  obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) l
  exact hk.able hr hkey hkind hh ⟨ctx, h, hctx, hh, rfl⟩

end View

/-! ## The outputs, one by one -/

open View

variable {H : Ecc.HashToScalar} {cs : List UInt8} {rule : Rule} {v : View} {s : State}
  {unspent : List Slot} {i : Nat} {prevout : OutPoint} {version lockTime sequence : UInt32}
  {hybrid : Bool} {out : TxOut}

/-- The sequence an input is built with, read back as a number. -/
theorem ofNat_toNat {n : Nat} (hn : n < 2 ^ 31) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- A secret a view has received opens its hash lock in the form the
hybrid revocation leaf asks. -/
theorem secret_of_received {ctx : SpendContext} {l : Leaf} {digest : List UInt8}
    (h : ∃ x ∈ v.received.secrets, x.length = 32 ∧ Sha256.sha256 x = digest) :
    ∃ x ∈ (v.material H cs rule ctx l).preimages, Sha256.sha256 x = digest := by
  obtain ⟨x, hx, hlen, rfl⟩ := h
  obtain ⟨y, hy, -, hyx⟩ := opens_of_mem (H := H) (cs := cs) (rule := rule) (ctx := ctx) (l := l)
    (v := v) (.inr (.inl hx)) hlen
  exact ⟨y, hy, hyx⟩

/-- **`to_local` and second-level outputs: the owner sweeps after the
delay.** The owner, holding `local_delayedpubkey`'s secret and for a
hybrid spend its SHRINCS delayed key, has a step that spends the output
through the delay leaf, in a transaction of version 2 or more whose input
waits `to_self_delay`. -/
theorem toLocal_owner {k : CommitKeys} {value : UInt64} (hr : Real rule cs)
    (hs : s.phase = .published unspent) (hslot : unspent[i]? = some ⟨prevout, .toLocal k value⟩)
    (hfresh : prevout ∉ s.spent) (hout : out.value ≤ value)
    (hen : hybrid = false → rule.eccDisabled = false) (hv : 2 ≤ version)
    (h0 : k.toSelfDelay.1 ≠ 0) (hk : v.HoldsP521 H k.localDelayed.1 (StepSighash rule version lockTime
      (spendPlan rule k.toLocalOutput (if hybrid then 2 else 0) prevout
        (UInt32.ofNat k.toSelfDelay.1) value (v.material H cs rule)) [out]
      (if hybrid then k.toLocal.delayHybrid else k.toLocal.delayEcc)))
    (hq : hybrid = true → v.HoldsShrincs cs k.localPqDelayed.1 (StepSighash rule version lockTime
      (spendPlan rule k.toLocalOutput (if hybrid then 2 else 0) prevout
        (UInt32.ofNat k.toSelfDelay.1) value (v.material H cs rule)) [out]
      (if hybrid then k.toLocal.delayHybrid else k.toLocal.delayEcc))) :
    Steps rule s (.sweepLocal i version lockTime hybrid (v.material H cs rule) out)
      ⟨prevout, .toLocal k value⟩ := by
  refine steps_of hs (sweepLocal_exists hslot hout hen ?_) hfresh
  intro ctx hctx
  have hseq : ∀ l, (Output.leafEnv rule ctx l).sequenceOk k.toSelfDelay.1 = true := fun l =>
    (sequenceOk_iff ..).mpr (sequenceMet_self hctx.input (by rw [hctx.2.2.1]; exact hv)
      (by simp [InputPlan.txIn, spendPlan, ofNat_toNat k.toSelfDelay.2]) k.toSelfDelay.2)
  cases hybrid
  · obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) k.toLocal.delayEcc
    exact CommitKeys.delayEcc_ready k (hk.able hr k.localDelayed.2 hh ⟨ctx, _, hctx, hh, rfl⟩) (hseq _) h0
  · obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) k.toLocal.delayHybrid
    exact CommitKeys.delayHybrid_ready k (hk.able hr k.localDelayed.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
      ((hq rfl).able hr k.localPqDelayed.2 rfl hh ⟨ctx, _, hctx, hh, rfl⟩) (hseq _) h0

/-- **`to_local` and second-level outputs of a revoked commitment: the
remote node punishes.** The remote node, holding the revocation key of
the commitment, and for a hybrid spend its SHRINCS revocation key and the
owner's revealed per-commitment secret, has a step that spends the output
through the revocation leaf, at any time. -/
theorem toLocal_revoked {k : CommitKeys} {value : UInt64} (hr : Real rule cs)
    (hs : s.phase = .published unspent) (hslot : unspent[i]? = some ⟨prevout, .toLocal k value⟩)
    (hfresh : prevout ∉ s.spent) (hout : out.value ≤ value)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hk : v.HoldsP521 H k.revocation.1 (StepSighash rule version lockTime
      (spendPlan rule k.toLocalOutput (if hybrid then 3 else 1) prevout sequence value (v.material H cs rule))
      [out] (if hybrid then k.revokeHybrid else k.revokeEcc)))
    (hq : hybrid = true → v.HoldsShrincs cs k.remotePqRevocation.1 (StepSighash rule version lockTime
      (spendPlan rule k.toLocalOutput (if hybrid then 3 else 1) prevout sequence value (v.material H cs rule))
      [out] (if hybrid then k.revokeHybrid else k.revokeEcc)) ∧
      ∃ x ∈ v.received.secrets, x.length = 32 ∧ Sha256.sha256 x = k.perCommitmentHash.1) :
    Steps rule s (.punish i version lockTime sequence hybrid (v.material H cs rule) out)
      ⟨prevout, .toLocal k value⟩ := by
  refine steps_of hs (punishLocal_exists hslot hout hen ?_) hfresh
  intro ctx hctx
  cases hybrid
  · obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) k.revokeEcc
    exact CommitKeys.revokeEcc_ready k (hk.able hr k.revocation.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
  · obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) k.revokeHybrid
    obtain ⟨hpq, hsec⟩ := hq rfl
    exact CommitKeys.revokeHybrid_ready k small (hk.able hr k.revocation.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
      (secret_of_received hsec) (hpq.able hr k.remotePqRevocation.2 rfl hh ⟨ctx, _, hctx, hh, rfl⟩)

/-- **`to_remote` and PTLC-claim outputs: the remote node sweeps.** The
remote node, holding the P-521 payment key and for a hybrid spend the
SHRINCS payment key, has a step that spends the output, at any time. -/
theorem toRemote_remote {p : PaymentKeys} {value : UInt64} (hr : Real rule cs)
    (hs : s.phase = .published unspent) (hslot : unspent[i]? = some ⟨prevout, .toRemote p value⟩)
    (hfresh : prevout ∉ s.spent) (hout : out.value ≤ value)
    (hen : hybrid = false → rule.eccDisabled = false) (hk : v.HoldsP521 H p.key.1 (StepSighash rule version lockTime
      (spendPlan rule p.output (if hybrid then 1 else 0) prevout sequence value (v.material H cs rule)) [out]
      (if hybrid then p.hybrid else p.ecc)))
    (hq : hybrid = true → v.HoldsShrincs cs p.pqKey.1 (StepSighash rule version lockTime
      (spendPlan rule p.output (if hybrid then 1 else 0) prevout sequence value (v.material H cs rule)) [out]
      (if hybrid then p.hybrid else p.ecc))) :
    Steps rule s (.sweepRemote i version lockTime sequence hybrid (v.material H cs rule) out)
      ⟨prevout, .toRemote p value⟩ := by
  refine steps_of hs (sweepRemote_exists hslot hout hen ?_) hfresh
  intro ctx hctx
  cases hybrid
  · obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) p.ecc
    exact PaymentKeys.ecc_ready p (hk.able hr p.key.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
  · obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) p.hybrid
    exact PaymentKeys.hybrid_ready p (hk.able hr p.key.2 hh ⟨ctx, _, hctx, hh, rfl⟩) ((hq rfl).able hr p.pqKey.2 rfl hh ⟨ctx, _, hctx, hh, rfl⟩)

/-- **HTLC and PTLC outputs of a revoked commitment: the remote node
punishes**, as for `to_local`. -/
theorem entry_revoked {k : CommitKeys} {e : Entry} (hr : Real rule cs)
    (hs : s.phase = .published unspent) (hslot : unspent[i]? = some ⟨prevout, .entry k e⟩)
    (hfresh : prevout ∉ s.spent) (hout : out.value ≤ e.amount)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hk : v.HoldsP521 H k.revocation.1 (StepSighash rule version lockTime
      (spendPlan rule (e.tree k) (if hybrid then 3 else 0) prevout sequence e.amount (v.material H cs rule))
      [out] (if hybrid then k.revokeHybrid else k.revokeEcc)))
    (hq : hybrid = true → v.HoldsShrincs cs k.remotePqRevocation.1 (StepSighash rule version lockTime
      (spendPlan rule (e.tree k) (if hybrid then 3 else 0) prevout sequence e.amount (v.material H cs rule))
      [out] (if hybrid then k.revokeHybrid else k.revokeEcc)) ∧
      ∃ x ∈ v.received.secrets, x.length = 32 ∧ Sha256.sha256 x = k.perCommitmentHash.1) :
    Steps rule s (.punish i version lockTime sequence hybrid (v.material H cs rule) out)
      ⟨prevout, .entry k e⟩ := by
  refine steps_of hs (punishEntry_exists hslot hout hen ?_) hfresh
  intro ctx hctx
  cases hybrid
  · obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) k.revokeEcc
    exact CommitKeys.revokeEcc_ready k (hk.able hr k.revocation.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
  · obtain ⟨h, hh⟩ := hctx.sighash (rule := rule) k.revokeHybrid
    obtain ⟨hpq, hsec⟩ := hq rfl
    exact CommitKeys.revokeHybrid_ready k small (hk.able hr k.revocation.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
      (secret_of_received hsec) (hpq.able hr k.remotePqRevocation.2 rfl hh ⟨ctx, _, hctx, hh, rfl⟩)

/-- **Offered HTLC outputs: the remote node takes them with the
preimage.** The remote node, holding `remote_htlcpubkey`'s secret, for a
hybrid spend its SHRINCS payment key, and the payment preimage, has a step
that spends the output through the success leaf, at any time. -/
theorem offeredHtlc_remote {k : CommitKeys} {h : Hash256} {amount : UInt64} {expiry : LockValue}
    (hr : Real rule cs) (hs : s.phase = .published unspent)
    (hslot : unspent[i]? = some ⟨prevout, .entry k ⟨true, .hash h, amount, expiry⟩⟩)
    (hfresh : prevout ∉ s.spent) (hout : out.value ≤ amount)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hk : v.HoldsP521 H k.remoteHtlc.1 (StepSighash rule version lockTime
      (spendPlan rule (k.offeredHtlc h) (if hybrid then 5 else 2) prevout sequence amount (v.material H cs rule))
      [out] (if hybrid then k.offeredSuccessHybrid h else k.offeredSuccessEcc h)))
    (hq : hybrid = true → v.HoldsShrincs cs k.remotePqPayment.1 (StepSighash rule version lockTime
      (spendPlan rule (k.offeredHtlc h) (if hybrid then 5 else 2) prevout sequence amount (v.material H cs rule))
      [out] (if hybrid then k.offeredSuccessHybrid h else k.offeredSuccessEcc h)))
    (hpre : ∃ x, (x ∈ v.holds.preimages ∨ x ∈ v.received.preimages) ∧ x.length = 32 ∧
      Sha256.sha256 x = h.1) :
    Steps rule s (.remoteSuccess i version lockTime sequence hybrid (v.material H cs rule) out)
      ⟨prevout, .entry k ⟨true, .hash h, amount, expiry⟩⟩ := by
  refine steps_of hs (remoteSuccess_exists hslot hout hen ?_) hfresh
  intro ctx hctx
  obtain ⟨x, hx, hlen, hsha⟩ := hpre
  have hopen : ∀ l, Opens (v.material H cs rule ctx l) h.1 := fun l => by
    rw [← hsha]
    exact opens_of_mem (by rcases hx with hx | hx <;> simp [hx]) hlen
  cases hybrid
  · obtain ⟨g, hh⟩ := hctx.sighash (rule := rule) (k.offeredSuccessEcc h)
    exact CommitKeys.offeredSuccessEcc_ready k h (hk.able hr k.remoteHtlc.2 hh ⟨ctx, _, hctx, hh, rfl⟩) (hopen _)
  · obtain ⟨g, hh⟩ := hctx.sighash (rule := rule) (k.offeredSuccessHybrid h)
    exact CommitKeys.offeredSuccessHybrid_ready k h (hk.able hr k.remoteHtlc.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
      ((hq rfl).able hr k.remotePqPayment.2 rfl hh ⟨ctx, _, hctx, hh, rfl⟩) (hopen _)

/-- **Received HTLC and PTLC outputs: the remote node takes them back
after the expiry.** The remote node, holding `remote_htlcpubkey`'s secret
and for a hybrid spend its SHRINCS payment key, has a step that spends the
output through the timeout leaf in a transaction whose lock time is of the
type of `cltv_expiry` and not before it, at an input that is not final. -/
theorem receivedEntry_remote {k : CommitKeys} {lock : Lock} {amount : UInt64}
    {expiry : LockValue} (hr : Real rule cs) (hs : s.phase = .published unspent)
    (hslot : unspent[i]? = some ⟨prevout, .entry k ⟨false, lock, amount, expiry⟩⟩)
    (hfresh : prevout ∉ s.spent) (hout : out.value ≤ amount)
    (hen : hybrid = false → rule.eccDisabled = false)
    (hk : v.HoldsP521 H k.remoteHtlc.1 (StepSighash rule version lockTime
      (spendPlan rule (Entry.tree k ⟨false, lock, amount, expiry⟩) (if hybrid then 4 else 1)
        prevout sequence amount (v.material H cs rule))
      [out] (if hybrid then k.receivedTimeoutHybrid expiry else k.receivedTimeoutEcc expiry)))
    (hq : hybrid = true → v.HoldsShrincs cs k.remotePqPayment.1 (StepSighash rule version lockTime
      (spendPlan rule (Entry.tree k ⟨false, lock, amount, expiry⟩) (if hybrid then 4 else 1)
        prevout sequence amount (v.material H cs rule))
      [out] (if hybrid then k.receivedTimeoutHybrid expiry else k.receivedTimeoutEcc expiry)))
    (hfin : sequence ≠ 0xffffffff)
    (htype : (lockTime.toNat < 500000000 ∧ expiry.1 < 500000000) ∨
      (500000000 ≤ lockTime.toNat ∧ 500000000 ≤ expiry.1))
    (hle : expiry.1 ≤ lockTime.toNat) (h0 : expiry.1 ≠ 0) :
    Steps rule s (.remoteTimeout i version lockTime sequence hybrid (v.material H cs rule) out)
      ⟨prevout, .entry k ⟨false, lock, amount, expiry⟩⟩ := by
  refine steps_of hs (remoteTimeout_exists hslot hout hen ?_) hfresh
  intro ctx hctx
  have hlt : ctx.tx.body.lockTime = lockTime := hctx.2.2.2.1
  have hlock : ∀ l, (Output.leafEnv rule ctx l).lockTimeOk expiry.1 = true := fun l =>
    (lockTimeOk_iff ..).mpr (lockTimeMet_of hctx.input (by simpa [InputPlan.txIn, spendPlan] using hfin)
      (by rw [hlt]; exact htype) (by rw [hlt]; exact hle))
  cases hybrid
  · obtain ⟨g, hh⟩ := hctx.sighash (rule := rule) (k.receivedTimeoutEcc expiry)
    exact CommitKeys.receivedTimeoutEcc_ready k expiry (hk.able hr k.remoteHtlc.2 hh ⟨ctx, _, hctx, hh, rfl⟩) (hlock _) h0
  · obtain ⟨g, hh⟩ := hctx.sighash (rule := rule) (k.receivedTimeoutHybrid expiry)
    exact CommitKeys.receivedTimeoutHybrid_ready k expiry (hk.able hr k.remoteHtlc.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
      ((hq rfl).able hr k.remotePqPayment.2 rfl hh ⟨ctx, _, hctx, hh, rfl⟩) (hlock _) h0

/-- **HTLC and PTLC outputs: the owner's second-level transaction.** The
owner, holding `local_htlcpubkey`'s secret and for a hybrid spend its
SHRINCS HTLC key, and holding the counterparty's signatures for the
second-level transaction (`Countersigned`: the signatures that came with
`commitment_signed`, or for a received PTLC the counterparty's
pre-signature completed with the payment's adaptor secret), has a step
that spends the output through the two-key leaf; for a received HTLC it
also needs the payment preimage, and spends through the success leaf. An
offered entry's transaction has lock time `cltv_expiry`; whether the
chain accepts it before that height is the chain's rule. -/
theorem secondLevel_owner {k : CommitKeys} {e : Entry} (hr : Real rule cs)
    (hs : s.phase = .published unspent) (hslot : unspent[i]? = some ⟨prevout, .entry k e⟩)
    (hfresh : prevout ∉ s.spent) (hen : hybrid = false → rule.eccDisabled = false)
    (hk : v.HoldsP521 H k.localHtlc.1 (StepSighash rule 3 (if e.offered then UInt32.ofNat e.expiry.1 else 0)
      (spendPlan rule (e.tree k) (secondLevelLeaf e hybrid) prevout 0 e.amount (v.material H cs rule))
      [txOut rule k.secondLevel e.amount] (secondLeaf k e hybrid)))
    (hq : hybrid = true → v.HoldsShrincs cs k.localPqHtlc.1 (StepSighash rule 3 (if e.offered then UInt32.ofNat e.expiry.1 else 0)
      (spendPlan rule (e.tree k) (secondLevelLeaf e hybrid) prevout 0 e.amount (v.material H cs rule))
      [txOut rule k.secondLevel e.amount] (secondLeaf k e hybrid)))
    (hc : Countersigned rule 3 (if e.offered then UInt32.ofNat e.expiry.1 else 0)
      (spendPlan rule (e.tree k) (secondLevelLeaf e hybrid) prevout 0 e.amount
        (v.material H cs rule))
      [txOut rule k.secondLevel e.amount] (secondLeaf k e hybrid) (v.material H cs rule)
      k.remoteHtlc.1)
    (hcq : hybrid = true → Countersigned rule 3 (if e.offered then UInt32.ofNat e.expiry.1 else 0)
      (spendPlan rule (e.tree k) (secondLevelLeaf e hybrid) prevout 0 e.amount
        (v.material H cs rule))
      [txOut rule k.secondLevel e.amount] (secondLeaf k e hybrid) (v.material H cs rule)
      k.remotePqHtlc.1)
    (hpre : ∀ h, e.offered = false → e.lock = .hash h →
      ∃ x, (x ∈ v.holds.preimages ∨ x ∈ v.received.preimages) ∧ x.length = 32 ∧
        Sha256.sha256 x = h.1) :
    Steps rule s (.secondLevel i hybrid (v.material H cs rule)) ⟨prevout, .entry k e⟩ := by
  refine steps_of hs (secondLevel_exists hslot hen ?_) hfresh
  intro ctx hctx
  have hrem := hc ctx hctx
  have hremq := fun h => hcq h ctx hctx
  obtain ⟨g, hh⟩ := hctx.sighash (rule := rule) (secondLeaf k e hybrid)
  have hloc := hk.able hr k.localHtlc.2 hh ⟨ctx, _, hctx, hh, rfl⟩
  have hlocq := fun h => (hq h).able (H := H) hr k.localPqHtlc.2 (by rw [secondLeaf_kind, h]; rfl)
    hh ⟨ctx, _, hctx, hh, rfl⟩
  obtain ⟨offered, lock, amount, expiry⟩ := e
  cases lock with
  | hash h =>
    cases offered
    · obtain ⟨x, hx, hlen, hsha⟩ := hpre h rfl rfl
      have hopen : Opens (v.material H cs rule ctx (secondLeaf k ⟨false, .hash h, amount, expiry⟩
          hybrid)) h.1 := by
        rw [← hsha]
        exact opens_of_mem (by rcases hx with hx | hx <;> simp [hx]) hlen
      cases hybrid
      · exact CommitKeys.receivedSuccessEcc_ready k h hopen hloc hrem
      · exact CommitKeys.receivedSuccessHybrid_ready k h hopen hloc (hlocq rfl) hrem (hremq rfl)
    · cases hybrid
      · exact CommitKeys.timeoutEcc_ready k hloc hrem
      · exact CommitKeys.timeoutHybrid_ready k hloc (hlocq rfl) hrem (hremq rfl)
  | point =>
    cases offered <;> cases hybrid
    · exact CommitKeys.timeoutEcc_ready k hloc hrem
    · exact CommitKeys.timeoutHybrid_ready k hloc (hlocq rfl) hrem (hremq rfl)
    · exact CommitKeys.timeoutEcc_ready k hloc hrem
    · exact CommitKeys.timeoutHybrid_ready k hloc (hlocq rfl) hrem (hremq rfl)

/-- **Offered PTLC outputs: the remote node claims them.** The remote
node, holding `remote_htlcpubkey`'s secret and for a hybrid spend its
SHRINCS payment key, and holding a signature for the owner's
`local_htlcpubkey` (`Countersigned`: the owner's pre-signature, completed
with the adaptor secret the remote node learnt), has a step that spends
the output through the claim leaf, at any time. -/
theorem offeredPtlc_remote {k : CommitKeys} {amount : UInt64} {expiry : LockValue}
    (hr : Real rule cs) (hs : s.phase = .published unspent)
    (hslot : unspent[i]? = some ⟨prevout, .entry k ⟨true, .point, amount, expiry⟩⟩)
    (hfresh : prevout ∉ s.spent) (hen : hybrid = false → rule.eccDisabled = false)
    (hk : v.HoldsP521 H k.remoteHtlc.1 (StepSighash rule 3 0
      (spendPlan rule k.offeredPtlc (if hybrid then 5 else 2) prevout 0 amount (v.material H cs rule))
      [txOut rule k.toRemote.output amount] (if hybrid then k.claimHybrid else k.claimEcc)))
    (hq : hybrid = true → v.HoldsShrincs cs k.remotePqPayment.1 (StepSighash rule 3 0
      (spendPlan rule k.offeredPtlc (if hybrid then 5 else 2) prevout 0 amount (v.material H cs rule))
      [txOut rule k.toRemote.output amount] (if hybrid then k.claimHybrid else k.claimEcc)))
    (hc : Countersigned rule 3 0
      (spendPlan rule k.offeredPtlc (if hybrid then 5 else 2) prevout 0 amount
        (v.material H cs rule))
      [txOut rule k.toRemote.output amount] (if hybrid then k.claimHybrid else k.claimEcc)
      (v.material H cs rule) k.localHtlc.1) :
    Steps rule s (.ptlcClaim i hybrid (v.material H cs rule))
      ⟨prevout, .entry k ⟨true, .point, amount, expiry⟩⟩ := by
  refine steps_of hs (ptlcClaim_exists hslot hen ?_) hfresh
  intro ctx hctx
  have hown := hc ctx hctx
  cases hybrid
  · obtain ⟨g, hh⟩ := hctx.sighash (rule := rule) k.claimEcc
    exact CommitKeys.claimEcc_ready k (hk.able hr k.remoteHtlc.2 hh ⟨ctx, _, hctx, hh, rfl⟩) hown
  · obtain ⟨g, hh⟩ := hctx.sighash (rule := rule) k.claimHybrid
    exact CommitKeys.claimHybrid_ready k (hk.able hr k.remoteHtlc.2 hh ⟨ctx, _, hctx, hh, rfl⟩)
      ((hq rfl).able hr k.remotePqPayment.2 rfl hh ⟨ctx, _, hctx, hh, rfl⟩) hown

end PqChain.Know
