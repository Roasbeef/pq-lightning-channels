import PqChain.Ecc.Adaptor
import PqChain.Props.Adaptor

/-!
  # The PTLC point lock under libp521's adaptor scheme

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain.Props.Adaptor` proves that a claim of an offered PTLC and a
  success spend of a received PTLC reveal the scalar of any pre-signature
  the witness item completes, for any adaptor scheme that satisfies two
  laws, which there are hypotheses. `PqChain.Ecc.adaptor` is libp521's
  scheme with the laws proved. This module states the PTLC theorems for it,
  so they hold for every rule whose P-521 verifier is libp521's, with no
  hypothesis about the adaptor scheme left.

  The point lock reaches as far as the scripts and witnesses carry it. No
  script holds the point (document 4, section 1): the lock is the
  pre-signature the owner made for the remote node, under its
  `local_htlcpubkey`, on the `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` message
  of the one-input claim transaction (PT13, PT18). What remains a
  hypothesis is the same as before: that the item in the witness does
  complete that pre-signature, which needs unforgeability under the key.

  | Theorem | What it says |
  |---|---|
  | `revealsScalar_iff` | what `RevealsScalar` says for libp521's scheme, in bytes |
  | `offeredPtlc_claim_reveals` | the offered PTLC theorem, with libp521's scheme |
  | `receivedPtlc_success_reveals` | the received PTLC theorem, with libp521's scheme |
  | `reveals_presigned` | a verifying `0x83` item that completes a pre-signature made over the one-input transaction gives a scalar of the point |
-/

namespace PqChain.Ecc.Ptlc

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script
open PqChain.Props
open P521.Spec (shake)

variable {k : CommitKeys} {expiry : LockTime} {rule : Rule} {flags : Flags}
  {ctx ctx₀ : SpendContext} {wit : List (List UInt8)} {l : Leaf} {item key : List UInt8}

/-- **What `RevealsScalar` says for libp521's scheme.** The item splits
into a hash type and a body, the body verifies under the key on the
message of the spend through the leaf, and for every nonzero point `T`
with compressed form `tp`, every 133-byte pre-signature that libp521's
`preVerify` accepts for the key, that message and `tp`, and whose nonce
the body's first 66 bytes carry, `extractScalar` of the pre-signature and
the body is a scalar of `T`. -/
theorem revealsScalar_iff (hS : rule.schemes.verifyP521 = verify) :
    RevealsScalar (adaptor rule.schemes hS) ctx l item key ↔
      ∃ hashType body m, sigItem .p521 item = some (hashType, body) ∧
        leafMessage rule ctx l hashType = some m ∧
        rule.schemes.verifyP521 key m.bytes body = true ∧
        ∀ (T : P521.Spec.curve.Point) (pre : List UInt8),
          (match compress T with
            | none => false
            | some tp => P521.Spec.preVerify shake key.toArray m.bytes.toArray tp pre.toArray) =
              true →
          (pre.length = 133 → body.toArray.extract 0 66 = pre.toArray.extract 1 67) →
          ((extractScalar pre.toArray body.toArray : P521.Spec.SchnorrCurve.Scalar) •
            P521.Spec.generator) = T :=
  Iff.rfl

/-- **A claim of an offered PTLC reveals the scalar**, under libp521's
adaptor scheme. `PqChain.Props.offeredPtlc_claim_reveals` with the
interface instantiated, so the only hypotheses are the tree's binding
hypothesis and `Active`. -/
theorem offeredPtlc_claim_reveals (hS : rule.schemes.verifyP521 = verify)
    (hbind : k.offeredPtlc.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.offeredPtlc) :
    TwoKey k rule ctx k.offeredPtlc wit ∨ Revocation k rule ctx k.offeredPtlc wit ∨
      ClaimReveals (adaptor rule.schemes hS) k ctx k.offeredPtlc wit :=
  PqChain.Props.offeredPtlc_claim_reveals _ hbind hact h

/-- **A success spend of a received PTLC reveals the scalar**, under
libp521's adaptor scheme. -/
theorem receivedPtlc_success_reveals (hS : rule.schemes.verifyP521 = verify)
    (hbind : (k.receivedPtlc expiry).Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit (k.receivedPtlc expiry)) :
    RemoteTimeout k rule ctx (k.receivedPtlc expiry) wit expiry ∨
      Revocation k rule ctx (k.receivedPtlc expiry) wit ∨
      SuccessReveals (adaptor rule.schemes hS) k ctx (k.receivedPtlc expiry) wit :=
  PqChain.Props.receivedPtlc_success_reveals _ hbind hact h

/-- **The scalar of a pre-signature made in advance**, under libp521's
scheme. A `0x83` P-521 item that verifies on the message of a spend, where
the spend has the same `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` view as the
one-input transaction `ctx₀` the pre-signature was made over, gives a
scalar of the pre-signature's point when it completes it. That the item
does complete it is the hypothesis `hc`, which is where unforgeability
would enter. -/
theorem reveals_presigned (hS : rule.schemes.verifyP521 = verify) {body : List UInt8}
    {m₀ : Hash256} {T : P521.Spec.curve.Point} {pre : List UInt8}
    (h : VerifiesP521 rule ctx l item key) (hitem : sigItem .p521 item = some (singleAcp, body))
    (hlen : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (hlen₀ : ctx₀.spentOutputs.length = ctx₀.tx.body.inputs.val.length)
    (hview : singleAcpView ctx = singleAcpView ctx₀)
    (hm₀ : leafMessage rule ctx₀ l singleAcp = some m₀)
    (hpre : (adaptor rule.schemes hS).preVerify key m₀.bytes T pre = true)
    (hc : pre.length = 133 → body.toArray.extract 0 66 = pre.toArray.extract 1 67) :
    ((extractScalar pre.toArray body.toArray : P521.Spec.SchnorrCurve.Scalar) •
      P521.Spec.generator) = T :=
  VerifiesP521.reveals_presigned (adaptor rule.schemes hS) h hitem hlen hlen₀ hview hm₀ hpre hc

end PqChain.Ecc.Ptlc
