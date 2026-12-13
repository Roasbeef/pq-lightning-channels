import PqChain.Props.Htlc
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic

/-!
  # A PTLC claim reveals the adaptor scalar

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. The adaptor signature is a libp521 draft with no
  security proof, and a PTLC is not post-quantum (rule PT1).

  No script of a PTLC output holds the payment point `T`. The script rule
  sees an adaptor signature as an ordinary P-521 signature, so the point
  lock is not a property of the trees. It is a property of the signature
  scheme, used with the trees: the node that claims a PTLC completes a
  pre-signature the other node made under `T`, and the completed signature
  in the witness, with the pre-signature, gives the other node the scalar
  of `T` (PT13, PT14).

  ## The interface

  `Adaptor schemes` is an abstract adaptor-signature scheme over the rule's
  P-521 verification `schemes.verifyP521`. It is a parameter of every
  theorem here. Nothing constructs one, and its two law fields are
  hypotheses about the scheme, not theorems of this package.

  | Field | Meaning | libp521 (`lean/AdaptorGroup.lean`, the adaptor draft) |
  |---|---|---|
  | `Scalar`, `Point`, `base` | the scalars, the points, and `t ↦ t*G` as a homomorphism of additive groups | scalars below `n` and curve points; `t • generator` |
  | `preVerify key m T pre` | the pre-signature verifies for the key, the message and the adaptor point | `PreVerify(pk, m, T, pre)` |
  | `adapt pre t` | the completed signature | `Adapt(pre, t)`, which is partial: it fails on a malformed pre-signature or secret |
  | `extract pre sig` | the scalar read off a pre-signature and a signature | `Extract(pre, sig, T)`, which is partial: it takes `T` and fails unless the result times `G` is `T` |
  | `Completes pre sig` | the signature carries the nonce of the pre-signature | the first 66 bytes of `sig` are `X(R)` from `pre`, which `Extract` checks |
  | `adapt_completes` | a completed signature carries the pre-signature's nonce | true by the definition of `Adapt`, which copies `X(R)`; not a theorem there |
  | `adapt_equation` | a pre-signature that pre-verifies under `t*G`, completed with `t`, verifies | `adapt_equation`: for `t < n`, the pre-verification equation `z*G - e*P = ±(R - t*G)` gives `((z ± t) mod n)*G - e*P = ±R`, the equation `Verify` checks |
  | `extract_equation` | from a pre-signature that pre-verifies under `T` and a signature that verifies under the same key and message and carries its nonce, `extract` returns a scalar whose multiple of `G` is `T` | `extract_equation`: for `z < n`, the pre-verification equation and `Verify`'s equation for the same key, challenge and nonce point give `(±(s - z) mod n)*G = t*G` |

  Where the fields differ from libp521's theorems:

  * libp521's two theorems are identities between group elements for a
    given challenge `e`. The fields here are stated for the byte-level
    functions `preVerify` and `verifyP521`. The step from the group
    equation to acceptance by `Verify`, and from "same key, message and
    nonce coordinate" to "same challenge", is argued in prose in libp521
    and is not machine checked there. The fields assume it.
  * libp521's side conditions `t < n` and `z < n` are part of what
    `preVerify` and the encodings check, and are absorbed into the abstract
    types.
  * Both conclude an equation between points, `extract(..)*G = T`, not an
    equation between scalars. That is what "the discrete logarithm of `T`"
    means here.

  ## What is proved

  * `VerifiesP521.reveals`: any witness item that verifies under a key on
    the spend's message reveals, with any pre-signature for that key and
    message whose nonce it carries, the scalar of the pre-signature's
    adaptor point.
  * `revealsScalar_iff`: `RevealsScalar` is equivalent to `VerifiesP521`,
    for every interface. So what the theorems below add to the spend
    theorems is which witness item verifies under which key, and the law
    is carried along. They do not tie the item to hash type `0x83` or to
    the PTLC's point. `VerifiesP521.reveals_presigned` in
    `PqChain.Props.Sighash` does.
  * `claimEcc_reveals`, `claimHybrid_reveals`: in a spend through a claim
    leaf of an offered PTLC the item in question is `local_htlcsig`, the
    first witness item, under `local_htlcpubkey`.
  * `successEcc_reveals`, `successHybrid_reveals`: in a spend through a
    success leaf of a received PTLC it is `remote_htlcsig`, the first
    witness item of the ECC leaf and the second of the hybrid leaf, under
    `remote_htlcpubkey`.
  * `offeredPtlc_claim_reveals`, `receivedPtlc_success_reveals`: every
    accepted spend of the output is a timeout, a revocation, or one of
    those.
  * `Adaptor.forward`: the forwarding step. With `T2 = T1 + y*G`, a scalar
    of `T2` less `y` is a scalar of `T1`.

  ## Which message

  `extract` is applied to the *body* of the witness item: the item without
  its hash-type byte. The pre-signature must pre-verify on the message the
  body verifies on, which is `leafMessage rule ctx l hashType`: the BIP341
  signature hash of the spending transaction for the claim or success leaf
  `l` under the item's hash type. The pre-signatures of PT13 use
  `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`, hash type `0x83`, so the item is
  133 bytes and the body 132. Under that hash type the message is the same
  for every transaction that agrees with the pre-signed one on version,
  lock time, the signed input with the output it spends, and the output at
  the input's index (`PqChain.Props.Sighash`, `leafMessage_singleAcp_eq`).
  So a pre-signature over the one-input PTLC-claim or PTLC-success
  transaction is a pre-signature for the message of that transaction with
  a fee-paying input added. The message differs by leaf, so there is one
  pre-signature for the ECC leaf and one for the hybrid leaf (PT13).

  ## What a reader must add

  The theorems say: *if* the signature in the witness carries the nonce of
  a pre-signature that pre-verifies for the same key and message, *then*
  `extract` gives a scalar of its adaptor point. To read that as "the node
  that sees the claim learns the scalar of `T`", a reader adds:

  * that the node holds such a pre-signature under `T`, which the protocol
    arranges (PT14, PT18, PT19);
  * that the signature in the witness is a completion of that
    pre-signature and not another signature under the same key on the same
    message. This needs unforgeability of P-521 Schnorr under the key, and
    that the key's holder made no other signature or pre-signature on that
    message;
  * that the adaptor scheme satisfies the two law fields, which libp521
    checks at the level of the group and argues at the level of bytes;
  * and, for the lock to mean anything, that the scalar of `T` cannot be
    computed from `T`: the hardness of discrete logarithms on P-521. This
    is why the lock is exactly as strong as P-521 whichever leaf carries
    it.
-/

namespace PqChain.Props

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

/-- An adaptor-signature scheme over a P-521 verification function, as an
interface. The law fields are hypotheses about the scheme. -/
structure Adaptor (schemes : SigSchemes) where
  /-- The scalars. -/
  Scalar : Type
  /-- The points. -/
  Point : Type
  /-- The scalars are an additive group. -/
  [scalarGroup : AddCommGroup Scalar]
  /-- The points are an additive group. -/
  [pointGroup : AddCommGroup Point]
  /-- `t ↦ t*G`, a homomorphism. -/
  base : Scalar →+ Point
  /-- Pre-signatures. -/
  PreSig : Type
  /-- Verification of a pre-signature for a key, a message and an adaptor
  point. -/
  preVerify : (key message : List UInt8) → Point → PreSig → Bool
  /-- Completion of a pre-signature with a scalar, to a signature body. -/
  adapt : PreSig → Scalar → List UInt8
  /-- The scalar read off a pre-signature and a signature body. -/
  extract : PreSig → List UInt8 → Scalar
  /-- The signature body carries the nonce of the pre-signature. -/
  Completes : PreSig → List UInt8 → Prop
  /-- A completed signature carries the nonce of its pre-signature. -/
  adapt_completes : ∀ pre t, Completes pre (adapt pre t)
  /-- A pre-signature that pre-verifies under `t*G`, completed with `t`,
  verifies under the same key on the same message. -/
  adapt_equation : ∀ key message pre t, preVerify key message (base t) pre = true →
    schemes.verifyP521 key message (adapt pre t) = true
  /-- From a pre-signature that pre-verifies under `T`, and a signature
  that verifies under the same key on the same message and carries the
  pre-signature's nonce, `extract` returns a scalar of `T`. -/
  extract_equation : ∀ key message T pre sig, preVerify key message T pre = true →
    schemes.verifyP521 key message sig = true → Completes pre sig → base (extract pre sig) = T

attribute [instance] Adaptor.scalarGroup Adaptor.pointGroup

namespace Adaptor

variable {schemes : SigSchemes} (A : Adaptor schemes)

/-- **Completing and then extracting returns a scalar of the adaptor
point.** For a pre-signature that pre-verifies under `t*G`, `extract` on
its completion with `t` is a scalar of `t*G`. This is the two law fields
together, and shows that they are used consistently. -/
theorem extract_adapt {key message : List UInt8} {pre : A.PreSig} {t : A.Scalar}
    (h : A.preVerify key message (A.base t) pre = true) :
    A.base (A.extract pre (A.adapt pre t)) = A.base t :=
  A.extract_equation key message _ pre _ h (A.adapt_equation key message pre t h)
    (A.adapt_completes pre t)

/-- **The forwarding step** (document 4, section 7). A forwarding node
receives the point `T1`, has the scalar `y`, and offers the next node the
point `T2 = T1 + y*G`. If `t2` is a scalar of `T2`, then `t2 - y` is a
scalar of `T1`.

This is an equation in the abstract group. It says nothing about how `y`
travels or whether the next node reveals `t2`. -/
theorem forward {t2 y : A.Scalar} {T1 T2 : A.Point} (hT : T2 = T1 + A.base y)
    (h : A.base t2 = T2) : A.base (t2 - y) = T1 := by
  rw [map_sub, h, hT, add_sub_cancel_right]

end Adaptor

variable {k : CommitKeys} {expiry : LockTime} {rule : Rule} {flags : Flags} {ctx : SpendContext}
  {d : Output} {wit : List (List UInt8)} {l : Leaf} {item key : List UInt8}

/-- **The witness item reveals the scalar.** The item is a P-521 signature
item whose body verifies under the key on the message of the spend through
the leaf, and for every pre-signature that pre-verifies for that key and
that message under a point `T`, and whose nonce the body carries, `extract`
applied to the pre-signature and the body is a scalar of `T`. -/
def RevealsScalar (A : Adaptor rule.schemes) (ctx : SpendContext) (l : Leaf)
    (item key : List UInt8) : Prop :=
  ∃ hashType body m, sigItem .p521 item = some (hashType, body) ∧
    leafMessage rule ctx l hashType = some m ∧
    rule.schemes.verifyP521 key m.bytes body = true ∧
    ∀ T pre, A.preVerify key m.bytes T pre = true → A.Completes pre body →
      A.base (A.extract pre body) = T

/-- **Any verifying P-521 item reveals the scalar of a pre-signature it
completes.** This is `extract_equation` at the message of the spend. -/
theorem VerifiesP521.reveals (A : Adaptor rule.schemes)
    (h : VerifiesP521 rule ctx l item key) : RevealsScalar A ctx l item key := by
  obtain ⟨hashType, body, m, hi, hm, hv⟩ := h
  exact ⟨hashType, body, m, hi, hm, hv, fun T pre hpre hc =>
    A.extract_equation key m.bytes T pre body hpre hv hc⟩

/-! ## The leaves, with the position of the signature -/

/-- **`RevealsScalar` is `VerifiesP521`, for every interface.** The
quantified clause of `RevealsScalar` is the law `extract_equation` and
holds of every verifying item, so it adds nothing that depends on the
witness. What a "reveals" theorem below says of a spend is therefore the
spend theorem with the position of the item in the witness and the key it
verifies under. Nothing in `RevealsScalar` ties the item to hash type
`0x83`, to a pre-signature the other node holds, or to the PTLC's point: an
interface with no pre-signature at all satisfies the laws over any scheme.
`VerifiesP521.reveals_presigned` in `PqChain.Props.Sighash` is the
statement that names the hash type, the pre-signed transaction and the
point. -/
theorem revealsScalar_iff (A : Adaptor rule.schemes) :
    RevealsScalar A ctx l item key ↔ VerifiesP521 rule ctx l item key :=
  ⟨fun ⟨hashType, body, m, hi, hm, hv, _⟩ => ⟨hashType, body, m, hi, hm, hv⟩, fun h => h.reveals A⟩

/-- **A claim of an offered PTLC through the ECC leaf reveals the scalar.**
The witness items are `<local_htlcsig> <remote_htlcsig>`, and the first,
the owner's signature, reveals the scalar of any pre-signature under
`local_htlcpubkey` that it completes. -/
theorem claimEcc_reveals (A : Adaptor rule.schemes)
    (h : SpendsLeaf rule ctx d wit k.claimEcc) :
    ∃ localSig remoteSig, Via rule d wit k.claimEcc [localSig, remoteSig] ∧
      RevealsScalar A ctx k.claimEcc localSig k.localHtlc.1 := by
  obtain ⟨localSig, remoteSig, hvia, -, hl⟩ := CommitKeys.claimEcc_spends.mp h
  exact ⟨localSig, remoteSig, hvia, ((signed_p521_iff k.localHtlc.2).mp hl).reveals A⟩

/-- **A claim of an offered PTLC through the hybrid leaf reveals the
scalar.** The witness items are `<local_htlcsig> <remote_pq_payment_sig>
<remote_htlcsig>`, and the first, the owner's P-521 signature, reveals the
scalar of any pre-signature under `local_htlcpubkey` that it completes. -/
theorem claimHybrid_reveals (A : Adaptor rule.schemes)
    (h : SpendsLeaf rule ctx d wit k.claimHybrid) :
    ∃ localSig remotePqSig remoteSig,
      Via rule d wit k.claimHybrid [localSig, remotePqSig, remoteSig] ∧
      RevealsScalar A ctx k.claimHybrid localSig k.localHtlc.1 := by
  obtain ⟨localSig, remotePqSig, remoteSig, hvia, -, -, hl⟩ :=
    CommitKeys.claimHybrid_spends.mp h
  exact ⟨localSig, remotePqSig, remoteSig, hvia,
    ((signed_p521_iff k.localHtlc.2).mp hl).reveals A⟩

/-- **A success spend of a received PTLC through the ECC leaf reveals the
scalar.** The leaf is the ECC two-key leaf. The witness items are
`<remote_htlcsig> <local_htlcsig>`, and the first, the remote node's
signature, reveals the scalar of any pre-signature under
`remote_htlcpubkey` that it completes. -/
theorem successEcc_reveals (A : Adaptor rule.schemes)
    (h : SpendsLeaf rule ctx d wit k.timeoutEcc) :
    ∃ remoteSig localSig, Via rule d wit k.timeoutEcc [remoteSig, localSig] ∧
      RevealsScalar A ctx k.timeoutEcc remoteSig k.remoteHtlc.1 := by
  obtain ⟨remoteSig, localSig, hvia, -, hr⟩ := CommitKeys.timeoutEcc_spends.mp h
  exact ⟨remoteSig, localSig, hvia, ((signed_p521_iff k.remoteHtlc.2).mp hr).reveals A⟩

/-- **A success spend of a received PTLC through the hybrid leaf reveals
the scalar.** The leaf is the hybrid two-key leaf. The witness items are
`<remote_pq_htlcsig> <remote_htlcsig> <local_pq_htlcsig> <local_htlcsig>`,
and the second, the remote node's P-521 signature, reveals the scalar of
any pre-signature under `remote_htlcpubkey` that it completes. -/
theorem successHybrid_reveals (A : Adaptor rule.schemes)
    (h : SpendsLeaf rule ctx d wit k.timeoutHybrid) :
    ∃ remotePqSig remoteSig localPqSig localSig,
      Via rule d wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
      RevealsScalar A ctx k.timeoutHybrid remoteSig k.remoteHtlc.1 := by
  obtain ⟨remotePqSig, remoteSig, localPqSig, localSig, hvia, -, -, hr, -⟩ :=
    CommitKeys.timeoutHybrid_spends.mp h
  exact ⟨remotePqSig, remoteSig, localPqSig, localSig, hvia,
    ((signed_p521_iff k.remoteHtlc.2).mp hr).reveals A⟩

/-! ## The outputs -/

/-- A claim of an offered PTLC output whose `local_htlcsig` reveals the
scalar: through the ECC claim leaf while ECC leaves are enabled, or through
the hybrid claim leaf. -/
def ClaimReveals (A : Adaptor rule.schemes) (k : CommitKeys) (ctx : SpendContext) (d : Output)
    (wit : List (List UInt8)) : Prop :=
  (rule.eccDisabled = false ∧ ∃ localSig remoteSig,
    Via rule d wit k.claimEcc [localSig, remoteSig] ∧
    RevealsScalar A ctx k.claimEcc localSig k.localHtlc.1) ∨
  (∃ localSig remotePqSig remoteSig,
    Via rule d wit k.claimHybrid [localSig, remotePqSig, remoteSig] ∧
    RevealsScalar A ctx k.claimHybrid localSig k.localHtlc.1)

/-- A success spend of a received PTLC output whose `remote_htlcsig`
reveals the scalar: through the ECC two-key leaf while ECC leaves are
enabled, or through the hybrid two-key leaf. -/
def SuccessReveals (A : Adaptor rule.schemes) (k : CommitKeys) (ctx : SpendContext) (d : Output)
    (wit : List (List UInt8)) : Prop :=
  (rule.eccDisabled = false ∧ ∃ remoteSig localSig,
    Via rule d wit k.timeoutEcc [remoteSig, localSig] ∧
    RevealsScalar A ctx k.timeoutEcc remoteSig k.remoteHtlc.1) ∨
  (∃ remotePqSig remoteSig localPqSig localSig,
    Via rule d wit k.timeoutHybrid [remotePqSig, remoteSig, localPqSig, localSig] ∧
    RevealsScalar A ctx k.timeoutHybrid remoteSig k.remoteHtlc.1)

/-- **A claim of an offered PTLC reveals the scalar.** Every accepted spend
of an offered PTLC output is a spend through a two-key leaf (the
PTLC-timeout transaction), a revocation spend, or a claim whose first
witness item, `local_htlcsig`, reveals the scalar of any pre-signature
under `local_htlcpubkey`, for the spend's message in the claim leaf, that
it completes.

Hypotheses: the tree's binding hypothesis, `Active`, and the adaptor
interface `A` with its two laws. The owner of the commitment made the
pre-signature (PT18) and reads the scalar. -/
theorem offeredPtlc_claim_reveals (A : Adaptor rule.schemes)
    (hbind : k.offeredPtlc.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.offeredPtlc) :
    TwoKey k rule ctx k.offeredPtlc wit ∨ Revocation k rule ctx k.offeredPtlc wit ∨
      ClaimReveals A k ctx k.offeredPtlc wit := by
  rcases (CommitKeys.offeredPtlc_spend_iff rule hbind hact ctx wit).mp h with
    ⟨hen, r, l, hvia, hl, hr⟩ | ⟨hen, l, r, hvia, hr, hl⟩ | ⟨hen, sig, hvia, hs⟩ |
    ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ | ⟨l, pr, r, hvia, hr, hpr, hl⟩ |
    ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl (.inl ⟨hen, .intro hvia (by simp) hl, .intro hvia (by simp) hr⟩)
  · exact .inr (.inr (.inl ⟨hen, l, r, hvia,
      ((signed_p521_iff k.localHtlc.2).mp hl).reveals A⟩))
  · exact .inr (.inl (.inl ⟨hen, .intro hvia (by simp) hs⟩))
  · exact .inl (.inr ⟨.intro hvia (by simp) hl, .intro hvia (by simp) hpl,
      .intro hvia (by simp) hr, .intro hvia (by simp) hpr⟩)
  · exact .inr (.inr (.inr ⟨l, pr, r, hvia, ((signed_p521_iff k.localHtlc.2).mp hl).reveals A⟩))
  · exact .inr (.inl (.inr ⟨.intro hvia (by simp) hs, .intro hvia (by simp) hpq, x,
      mem_of_via hvia (by simp), hx⟩))

/-- **A success spend of a received PTLC reveals the scalar.** Every
accepted spend of a received PTLC output is the remote node's timeout
spend, a revocation spend, or a spend through a two-key leaf (the
PTLC-success transaction) whose `remote_htlcsig` reveals the scalar of any
pre-signature under `remote_htlcpubkey`, for the spend's message in that
leaf, that it completes.

Hypotheses: the tree's binding hypothesis, `Active`, and the adaptor
interface `A` with its two laws. The remote node made the pre-signature
(PT17) and reads the scalar. -/
theorem receivedPtlc_success_reveals (A : Adaptor rule.schemes)
    (hbind : (k.receivedPtlc expiry).Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit (k.receivedPtlc expiry)) :
    RemoteTimeout k rule ctx (k.receivedPtlc expiry) wit expiry ∨
      Revocation k rule ctx (k.receivedPtlc expiry) wit ∨
      SuccessReveals A k ctx (k.receivedPtlc expiry) wit := by
  rcases (CommitKeys.receivedPtlc_spend_iff rule hbind hact ctx wit).mp h with
    ⟨hen, r, hvia, hr, hd, hok⟩ | ⟨hen, r, l, hvia, hl, hr⟩ | ⟨hen, sig, hvia, hs⟩ |
    ⟨pr, r, hvia, hr, hpr, hd, hok⟩ | ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ |
    ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl ⟨.inl ⟨hen, .intro hvia (by simp) hr⟩, hd, (lockTimeOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inr (.inl ⟨hen, r, l, hvia,
      ((signed_p521_iff k.remoteHtlc.2).mp hr).reveals A⟩))
  · exact .inr (.inl (.inl ⟨hen, .intro hvia (by simp) hs⟩))
  · exact .inl ⟨.inr ⟨.intro hvia (by simp) hr, .intro hvia (by simp) hpr⟩, hd,
      (lockTimeOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inr (.inr ⟨pr, r, pl, l, hvia,
      ((signed_p521_iff k.remoteHtlc.2).mp hr).reveals A⟩))
  · exact .inr (.inl (.inr ⟨.intro hvia (by simp) hs, .intro hvia (by simp) hpq, x,
      mem_of_via hvia (by simp), hx⟩))

end PqChain.Props
