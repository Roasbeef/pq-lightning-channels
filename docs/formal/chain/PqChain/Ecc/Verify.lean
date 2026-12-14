import SchnorrCurve
import BtcLean.Script.Pq.SigSchemes

/-!
  # P-521 Schnorr verification from libp521

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. libp521's Schnorr scheme is a draft with no
  security proof, and P-521 Schnorr is not post-quantum.

  btclean's base-layer rule takes P-521 verification as a parameter,
  `SigSchemes.verifyP521`, with no implementation. This module gives it
  one: libp521's executable verifier `P521.Spec.verify`, under libp521's
  SHAKE256 profile, read over btclean's byte lists. The SHRINCS half stays a
  parameter here; `PqChain.Shrincs` instantiates it with btclean's
  transcription of SHRINCS.

  The libp521 package is a Lake dependency of this package, pinned to a
  commit of libp521's `main` branch in `lakefile.toml`. Its `lean-toolchain`
  and mathlib revision are this package's, so it is built here unchanged.

  ## What is here

  | Name | What it is |
  |---|---|
  | `verify` | `P521.Spec.verify P521.Spec.shake`, on byte lists |
  | `schemes v` | btclean's `SigSchemes` with `verify` for P-521 and `v` for SHRINCS |
  | `publicKey`, `sign` | libp521's `publicX` and `signChecked`, the key of a 66-byte secret and its signature |
  | `sign_verifies` | a signature `sign` returns verifies under the key `publicKey` returns |
  | `verify_iff` | for a 66-byte key and a 132-byte signature, `verify` accepts exactly when the signature's scalar `z` and nonce point `R` satisfy `z*G = R + e*P`, with `e` libp521's challenge hash of the nonce, the key and the message, and `R` and `P` the points with even y of the two x coordinates |

  `verify_iff` is libp521's `SchnorrCurve.verify_parsed` restated for
  lists. It is the equation the scheme checks, with no claim about who can
  produce a signature that satisfies it.
-/

namespace PqChain.Ecc

open P521.Spec P521.Spec.SchnorrCurve BtcLean.Script.Pq

/-- libp521's verifier on byte lists: a 66-byte x-only key, a message of any
length and a 132-byte signature. -/
def verify (key message signature : List UInt8) : Bool :=
  P521.Spec.verify shake key.toArray message.toArray signature.toArray

/-- The rule's verification functions: libp521's P-521 Schnorr verifier and
a SHRINCS verifier `verifyShrincs`, which stays a parameter. -/
def schemes (verifyShrincs : List UInt8 → List UInt8 → List UInt8 → Bool) : SigSchemes :=
  ⟨verify, verifyShrincs⟩

@[simp] theorem schemes_verifyP521 (v : List UInt8 → List UInt8 → List UInt8 → Bool) :
    (schemes v).verifyP521 = verify := rfl

/-- The 66-byte x-only public key of a 66-byte big-endian secret scalar,
or `none` when the scalar is zero or not below the group order. -/
def publicKey (secret : List UInt8) : Option (List UInt8) :=
  (publicX secret.toArray).map Array.toList

/-- libp521's checked signer: a signature on a message by a 66-byte secret,
with 32 bytes of auxiliary randomness. It returns `none` when the secret is
out of range, the randomness is not 32 bytes, the nonce is zero, or the
signature does not verify. -/
def sign (secret message aux : List UInt8) : Option (List UInt8) :=
  (signChecked shake secret.toArray message.toArray aux.toArray).map Array.toList

/-- **A signature the signer returns verifies** under the key `publicKey`
returns for the same secret. This is the last guard of libp521's
`signChecked`. -/
theorem sign_verifies {secret message aux sig : List UInt8}
    (h : sign secret message aux = some sig) :
    ∃ key, publicKey secret = some key ∧ verify key message sig = true := by
  unfold sign at h
  unfold publicKey verify
  cases hs : signChecked shake secret.toArray message.toArray aux.toArray with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    unfold signChecked at hs
    cases hp : publicX secret.toArray with
    | none => simp [hp] at hs
    | some pk =>
      simp only [hp, Option.bind_eq_bind, Option.bind_some, guard, Option.pure_def] at hs
      split at hs <;> try cases hs
      split at hs <;> try cases hs
      split at hs <;> try cases hs
      rename_i hv
      refine ⟨pk.toList, by simp, ?_⟩
      simpa using hv

private theorem toArray_split (sig : List UInt8) :
    sig.toArray = (sig.take 66).toArray ++ (sig.drop 66).toArray := by
  simp

/-- **What the verifier checks.** For a 66-byte key and a 132-byte
signature, `verify` accepts exactly when the key and the signature's first
66 bytes are x coordinates of points with even y, `P` and `R`, and the last
66 bytes encode a scalar `z` with `z*G = R + e*P`, where `e` is libp521's
challenge hash of the nonce bytes, the key and the message. -/
theorem verify_iff (key message sig : List UInt8) (hk : key.length = 66)
    (hs : sig.length = 132) :
    verify key message sig = true ↔
      ∃ (P R : XOnly) (z : Scalar), P.val = key.toArray ∧ R.val = (sig.take 66).toArray ∧
        (sig.drop 66).toArray = be 66 z.val ∧
        z • generator = point R +
          challenge shake key.toArray message.toArray (sig.take 66).toArray • point P := by
  unfold verify
  rw [toArray_split sig]
  exact verify_parsed shake key.toArray message.toArray (sig.take 66).toArray
    (sig.drop 66).toArray (by simp [hk]) (by simp [hs]) (by simp [hs])

end PqChain.Ecc
