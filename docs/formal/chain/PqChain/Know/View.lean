import PqChain.Know.Build
import PqChain.Shrincs.Schemes
import PqChain.Ecc.Derive
import PqChain.Ecc.Adaptor

/-!
  # What a party knows

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. P-521 is not post-quantum, and nothing here
  assumes that any problem is hard.

  `PqChain.Flow` moves outputs with signing material given as a function,
  `Mat`, and says nothing about where the material comes from. This module
  says where: a party's view is what it holds and what it has received, and
  the material of a view is computed from it with the real schemes, libp521's
  P-521 Schnorr signer and the reference SHRINCS signer of btclean.

  | Name | What it is |
  |---|---|
  | `ShrincsSecret` | a SHRINCS secret: the 48-byte seed, the layout and mode it was generated with, and the counter the next signature uses (`none` for stateless) |
  | `Holds` | a party's secrets: P-521 secret scalars, auxiliary randomness, SHRINCS secrets, its revocation basepoint secrets, preimages and adaptor scalars |
  | `Received` | what it was sent: signatures by key, adaptor pre-signatures by key, the counterparty's revealed per-commitment secrets, and preimages learnt from the chain |
  | `View` | the two together |
  | `View.p521Secrets` | the P-521 secrets held, and one revocation private key for each revocation basepoint secret held and each per-commitment secret received |
  | `View.candidates` | the items the party can put forward for a key on a leaf: its own P-521 and SHRINCS signatures on the leaf's signature hash, the signatures received for the key, and the pre-signatures for the key completed with each held adaptor scalar |
  | `View.material` | the signing material of the view: for each key, the first candidate the leaf's checker accepts and that fits a witness; as secrets, the 32-byte ones held or received |

  The material looks up candidates under the checker of the spend, so a
  candidate the checker refuses is never offered. That makes the material
  a function of the view and the spend alone, as `Mat` asks.

  ## What is proved

  | Name | What it says |
  |---|---|
  | `able_of_candidate` | a non-empty candidate the checker accepts and that fits a witness makes the material able to sign for its key |
  | `able_p521` | a P-521 secret held whose public key is the key signs on the leaf when libp521's signer returns a signature |
  | `able_shrincs` | a SHRINCS secret held whose public key is the key signs on a PQC leaf when the reference signer returns a signature |
  | `able_received` | a received signature the checker accepts is put forward |
  | `able_adaptor` | a received pre-signature that pre-verifies under the adaptor point of a held scalar, completed with the scalar, signs |
  | `able_revocation` | a revocation basepoint secret held and the counterparty's per-commitment secret received sign for the revocation key of that commitment, when libp521's signer returns a signature |
  | `opens_of_mem`, `small` | a 32-byte secret held or received opens its hash lock; every secret of the material fits a witness |

  The two signers can refuse. libp521's checked signer returns `none` when
  its nonce hash is zero, and the SHRINCS signer refuses when its mode
  disables the path, its counter selects no leaf, or grinding on the
  stateful path finds no counter that fits. Both depend on the message, so
  the theorems take the signer's answer on the one message they sign as a
  hypothesis, named in each statement, rather than assume it:
  `SignsP521` and `SignsShrincs`.
-/

namespace PqChain.Know

open BtcLean BtcLean.Shrincs BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
  PqChain.Script PqChain.Tx

/-! ## Views -/

/-- A SHRINCS secret: the seed, layout and mode the key is generated from,
and the counter of the next signature (`none` signs statelessly). -/
structure ShrincsSecret where
  /-- The 48-byte seed. -/
  seed : List UInt8
  /-- The layout of the stateful tree. -/
  layout : Layout
  /-- The signing modes the key allows. -/
  mode : Mode
  /-- The counter of the next signature, or `none` for a stateless one. -/
  ctr : Option Nat

/-- The key a SHRINCS secret generates, if its seed and layout are valid. -/
def ShrincsSecret.key (s : ShrincsSecret) : Option LayoutKey :=
  LayoutKey.generate s.seed s.layout s.mode

/-- **What a party holds**: its own secrets. -/
structure Holds where
  /-- P-521 secret scalars, as 66-byte big-endian strings. -/
  p521 : List (List UInt8)
  /-- The 32 bytes of auxiliary randomness its P-521 signer uses. -/
  aux : List UInt8
  /-- SHRINCS secrets. -/
  shrincs : List ShrincsSecret
  /-- Revocation basepoint secrets, as scalars. -/
  revocationBases : List Nat
  /-- Payment preimages. -/
  preimages : List (List UInt8)
  /-- Adaptor scalars. -/
  scalars : List Nat

/-- **What a party has received**: from its counterparty or from the chain. -/
structure Received where
  /-- Signatures, each with the key it is under. -/
  sigs : List (List UInt8 × List UInt8)
  /-- Adaptor pre-signatures, each with the key it is under. -/
  preSigs : List (List UInt8 × P521.Bytes)
  /-- The counterparty's revealed per-commitment secrets. -/
  secrets : List (List UInt8)
  /-- Preimages read from the chain. -/
  preimages : List (List UInt8)

/-- **A party's view**: what it holds and what it has received. -/
structure View where
  /-- Its secrets. -/
  holds : Holds
  /-- What it has received. -/
  received : Received

namespace View

variable (H : Ecc.HashToScalar) (cs : List UInt8) (rule : Rule) (v : View)

/-- The P-521 secrets of a view: those held, and the revocation private key
of each revocation basepoint secret held and each per-commitment secret
received, computed with libp521's group operations. -/
def p521Secrets : List (List UInt8) :=
  v.holds.p521 ++ v.holds.revocationBases.flatMap fun rb =>
    v.received.secrets.map fun s =>
      (P521.Spec.be 66 (Ecc.revocationPrivJ H rb (H.toScalar s % P521.Spec.n))).toList

/-- The party's own P-521 signatures for a key on a message: one for each
secret whose public key is the key, where libp521's signer returns one. -/
def ownP521 (key msg : List UInt8) : List (List UInt8) :=
  (v.p521Secrets H).filterMap fun s =>
    if Ecc.publicKey s = some key then Ecc.sign s msg v.holds.aux else none

/-- The party's own SHRINCS items for a key on a message: the signature and
the hash-type byte `0x00`, for each secret whose key is the key, where the
reference signer returns one. -/
def ownShrincs (key msg : List UInt8) : List (List UInt8) :=
  v.holds.shrincs.filterMap fun s =>
    match s.key with
    | some k =>
      if k.pubkey = key then
        match k.sign msg cs s.ctr with
        | .ok sig => some (sig ++ [0])
        | .error _ => none
      else none
    | none => none

/-- Pre-signatures received for a key, completed with each scalar held. -/
def completed (key : List UInt8) : List (List UInt8) :=
  (v.received.preSigs.filter fun p => p.1 = key).flatMap fun p =>
    v.holds.scalars.map fun t => (Ecc.adaptBytes p.2 t).toList

/-- Signatures received for a key. -/
def receivedFor (key : List UInt8) : List (List UInt8) :=
  (v.received.sigs.filter fun p => p.1 = key).map Prod.snd

/-- **The items a party can put forward for a key** on a leaf of a spend. -/
def candidates (ctx : SpendContext) (l : Leaf) (key : List UInt8) : List (List UInt8) :=
  (match Output.leafSighash rule ctx l with
    | some h => v.ownP521 H key h.bytes ++ v.ownShrincs cs key h.bytes
    | none => []) ++
  v.receivedFor key ++ v.completed key

/-- Whether an item is non-empty, accepted under a key and fits a witness. -/
def usable (env : Env) (key item : List UInt8) : Bool :=
  !item.isEmpty && env.sigOk item key && decide (item.length < 2 ^ 64)

/-- The secrets a view offers for hash locks: the 32-byte ones held or
received. -/
def secrets : List (List UInt8) :=
  (v.holds.preimages ++ v.received.secrets ++ v.received.preimages).filter
    fun x => x.length = 32

/-- **The signing material of a view**: for each key, the first candidate
the checker of the spend accepts and that fits a witness, and the 32-byte
secrets held or received. -/
def material : Mat := fun ctx l =>
  ⟨fun key => (v.candidates H cs rule ctx l key).find?
      (usable (Output.leafEnv rule ctx l) key),
    v.secrets⟩

/-! ## Signing -/

variable {H cs rule v}

/-- **A usable candidate makes the material able to sign.** -/
theorem able_of_candidate {ctx : SpendContext} {l : Leaf} {key item : List UInt8}
    (hmem : item ∈ v.candidates H cs rule ctx l key) (hne : item ≠ [])
    (hok : (Output.leafEnv rule ctx l).sigOk item key = true) (hshort : Short item) :
    Able (Output.leafEnv rule ctx l) (v.material H cs rule ctx l) key := by
  have hu : usable (Output.leafEnv rule ctx l) key item = true := by
    simp only [usable, hok, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq]
    exact ⟨hne, hshort⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨item, hmem, hu⟩)
  have hp := List.find?_some hx
  simp only [usable, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at hp
  exact ⟨x, hx, ⟨hp.1.1, hp.1.2⟩, hp.2⟩

/-- A signature libp521's verifier accepts is 132 bytes. -/
theorem verify_length {key msg sig : List UInt8} (h : Ecc.verify key msg sig = true) :
    sig.length = 132 := by
  unfold Ecc.verify P521.Spec.verify at h
  split at h
  · cases h
  · rename_i t ht
    by_contra hc
    simp [P521.Spec.equation, guard, hc] at ht

/-- A signature the reference SHRINCS verifier accepts is at most 5777
bytes: 5777 for a stateless one, at most 4619 for a stateful one. -/
theorem shrincsVerify_length_le {msg sig ctx key : List UInt8}
    (h : shrincsVerify msg sig ctx key = true) : sig.length ≤ 5777 := by
  unfold shrincsVerify at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  match sig, h with
  | [], h => cases h
  | indicator :: rest, h =>
    dsimp only at h
    split at h
    · unfold slhDsaVerify at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hlen
        have : rest.length = 5776 := by
          rw [← sphxSignatureSize_eq]; exact not_not.mp hlen
        simp [this]
    · unfold shrincsVerifyStateful at h
      split at h
      · cases h
      · rename_i hsize
        have := (not_not.mp hsize).2
        rw [shrincsSfSignatureSizeMax_eq] at this
        simp only [List.length_cons] at this ⊢
        omega

/-- **libp521's signer returns a signature** for a secret, a message and
the view's randomness. It returns none only when the nonce hash is zero,
the randomness is not 32 bytes, or the secret is out of range. -/
def SignsP521 (aux secret msg : List UInt8) : Prop := ∃ sig, Ecc.sign secret msg aux = some sig

/-- **The SHRINCS signer returns a signature** for a secret on a message.
It refuses when the context is too long, the mode disables the path, the
counter selects no leaf and stateless signing is disabled, or, on the
stateful path, grinding finds no counter that fits the message. -/
def SignsShrincs (cs : List UInt8) (k : LayoutKey) (ctr : Option Nat) (msg : List UInt8) :
    Prop :=
  ∃ sig, k.sign msg cs ctr = .ok sig

/-- **A P-521 secret held signs for its key.** Under a rule whose P-521
verification is libp521's, a secret of the view whose public key is a
66-byte key makes the material able to sign for the key on any leaf whose
signature hash is defined, when libp521's signer returns a signature. -/
theorem able_p521 {ctx : SpendContext} {l : Leaf} {key s : List UInt8} {h : Hash256}
    (hrule : rule.schemes.verifyP521 = Ecc.verify) (hs : s ∈ v.p521Secrets H)
    (hpub : Ecc.publicKey s = some key) (hkey : key.length = 66)
    (hh : Output.leafSighash rule ctx l = some h) (hsign : SignsP521 v.holds.aux s h.bytes) :
    Able (Output.leafEnv rule ctx l) (v.material H cs rule ctx l) key := by
  obtain ⟨sig, hsig⟩ := hsign
  obtain ⟨key', hpub', hv⟩ := Ecc.sign_verifies hsig
  rw [hpub] at hpub'
  cases hpub'
  have hlen := verify_length hv
  refine able_of_candidate (item := sig) ?_ ?_ ?_ ?_
  · simp only [candidates, hh, List.mem_append]
    left; left; left
    simp only [ownP521, List.mem_filterMap]
    exact ⟨s, hs, by simp [hpub, hsig]⟩
  · intro he; simp [he] at hlen
  · exact Output.sigOk_of_p521 hh hkey hlen (by rw [hrule]; exact hv)
  · show sig.length < 2 ^ 64; rw [hlen]; decide

/-- **A SHRINCS secret held signs for its key on a PQC leaf.** Under a rule
whose SHRINCS verification is the reference's under `cs`, a secret of the
view whose key is a 48-byte key makes the material able to sign for the
key on any PQC leaf whose signature hash is defined, when the reference
signer returns a signature. -/
theorem able_shrincs {ctx : SpendContext} {l : Leaf} {key : List UInt8} {h : Hash256}
    {s : ShrincsSecret} {k : LayoutKey}
    (hrule : rule.schemes.verifyShrincs = Shrincs.shrincsVerifier cs) (hs : s ∈ v.holds.shrincs)
    (hk : s.key = some k) (hpub : k.pubkey = key) (hkey : key.length = 48)
    (hkind : l.kind = .pqc) (hh : Output.leafSighash rule ctx l = some h)
    (hsign : SignsShrincs cs k s.ctr h.bytes) :
    Able (Output.leafEnv rule ctx l) (v.material H cs rule ctx l) key := by
  obtain ⟨sig, hsig⟩ := hsign
  have hv : shrincsVerify h.bytes sig cs k.pubkey = true := shrincsVerify_sign hk hsig
  have hle := shrincsVerify_length_le hv
  subst hpub
  refine able_of_candidate (item := sig ++ [0]) ?_ (by simp) ?_ ?_
  · simp only [candidates, hh, List.mem_append]
    left; left; right
    simp only [ownShrincs, List.mem_filterMap]
    exact ⟨s, hs, by simp [hk, hsig]⟩
  · exact Output.sigOk_of_shrincs hh hkind hkey (by rw [hrule]; exact hv)
  · show (sig ++ [0]).length < 2 ^ 64
    simp only [List.length_append, List.length_singleton]
    omega

/-- **A received signature the checker accepts is put forward.** -/
theorem able_received {ctx : SpendContext} {l : Leaf} {key item : List UInt8}
    (hmem : (key, item) ∈ v.received.sigs) (hne : item ≠ [])
    (hok : (Output.leafEnv rule ctx l).sigOk item key = true) (hshort : Short item) :
    Able (Output.leafEnv rule ctx l) (v.material H cs rule ctx l) key := by
  refine able_of_candidate ?_ hne hok hshort
  simp only [candidates, List.mem_append]
  left; right
  simp only [receivedFor, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨(key, item), ⟨hmem, rfl⟩, rfl⟩

/-- **A completed pre-signature signs.** Under a rule whose P-521
verification is libp521's, a pre-signature received for a 66-byte key that
pre-verifies on the leaf's signature hash under the adaptor point of a
scalar the view holds is completed by the view into a signature the
checker accepts. -/
theorem able_adaptor {ctx : SpendContext} {l : Leaf} {key : List UInt8} {h : Hash256}
    {pre tp : P521.Bytes} {t : P521.Spec.SchnorrCurve.Scalar}
    (hrule : rule.schemes.verifyP521 = Ecc.verify) (hmem : (key, pre) ∈ v.received.preSigs)
    (ht : t.val ∈ v.holds.scalars) (hkey : key.length = 66)
    (hh : Output.leafSighash rule ctx l = some h)
    (hc : Ecc.compress (t • P521.Spec.generator) = some tp)
    (hpre : P521.Spec.preVerify P521.Spec.shake key.toArray h.bytes.toArray tp pre = true) :
    Able (Output.leafEnv rule ctx l) (v.material H cs rule ctx l) key := by
  have hv0 := Ecc.adapt_verifies hc hpre
  have hv : Ecc.verify key h.bytes (Ecc.adaptBytes pre t.val).toList = true := by
    simpa [Ecc.verify] using hv0
  have hlen := verify_length hv
  refine able_of_candidate (item := (Ecc.adaptBytes pre t.val).toList) ?_ ?_ ?_ ?_
  · simp only [candidates, List.mem_append]
    right
    simp only [completed, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨(key, pre), ⟨hmem, rfl⟩, t.val, ht, rfl⟩
  · intro he; simp [he] at hlen
  · exact Output.sigOk_of_p521 hh hkey hlen (by rw [hrule]; exact hv)
  · show _ < 2 ^ 64; rw [hlen]; decide

/-- **A revealed per-commitment secret lets the counterparty sign for the
revocation key.** Under a rule whose P-521 verification is libp521's, a
view that holds the revocation basepoint secret `rb` and has received the
owner's per-commitment secret can sign for `revocation_pubkey` of the
commitment whose point is that secret's, on any leaf whose signature hash
is defined, when the revocation private key is not zero and libp521's
signer returns a signature. -/
theorem able_revocation {ctx : SpendContext} {l : Leaf} {rb : Nat} {secret : List UInt8}
    {h : Hash256} (hrule : rule.schemes.verifyP521 = Ecc.verify)
    (hrb : rb ∈ v.holds.revocationBases) (hrbn : rb < P521.Spec.n)
    (hsec : secret ∈ v.received.secrets)
    (h0 : 0 < Ecc.revocationPriv H rb (Ecc.commitScalar H secret))
    (hh : Output.leafSighash rule ctx l = some h)
    (hsign : SignsP521 v.holds.aux
      (P521.Spec.be 66 (Ecc.revocationPriv H rb (Ecc.commitScalar H secret))).toList h.bytes) :
    Able (Output.leafEnv rule ctx l) (v.material H cs rule ctx l)
      (Ecc.xonly (Ecc.revocationPub H (rb • P521.Spec.generator)
        (Ecc.commitPoint H secret))) := by
  have hn : Ecc.revocationPriv H rb (Ecc.commitScalar H secret) < P521.Spec.n :=
    Nat.mod_lt _ P521.Spec.prime_n.pos
  have hpub := Ecc.publicKey_be h0 hn
  rw [Ecc.revocation_of_secret] at hpub
  refine able_p521 hrule ?_ hpub (by simp [Ecc.xonly, P521.Spec.be]) hh hsign
  simp only [p521Secrets, List.mem_append, List.mem_flatMap, List.mem_map]
  right
  refine ⟨rb, hrb, secret, hsec, ?_⟩
  rw [Ecc.revocationPrivJ_eq H hrbn (Nat.mod_lt _ P521.Spec.prime_n.pos)]
  rfl

/-! ## Secrets -/

/-- **A 32-byte secret held or received opens its hash lock.** -/
theorem opens_of_mem {ctx : SpendContext} {l : Leaf} {x : List UInt8}
    (hx : x ∈ v.holds.preimages ∨ x ∈ v.received.secrets ∨ x ∈ v.received.preimages)
    (hlen : x.length = 32) :
    Opens (v.material H cs rule ctx l) (Sha256.sha256 x) := by
  refine ⟨x, ?_, hlen, rfl⟩
  simp only [material, secrets, List.mem_filter, List.mem_append, decide_eq_true_eq]
  exact ⟨by tauto, hlen⟩

/-- Every secret of a view's material fits a witness. -/
theorem small {ctx : SpendContext} {l : Leaf} : Small (v.material H cs rule ctx l) := by
  intro x hx
  simp only [material, secrets, List.mem_filter, decide_eq_true_eq] at hx
  show x.length < 2 ^ 64
  rw [hx.2]; decide

end View

end PqChain.Know
