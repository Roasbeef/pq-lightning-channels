import PqChain.Script.Spend
import BtcLean.Crypto.Shrincs.Layout.Correct
/-!
  # The base-layer rule with SHRINCS verification

  btclean's base-layer rule takes SHRINCS verification as a parameter
  (`SigSchemes.verifyShrincs`), and the rule calls it as
  `verifyShrincs key sighash body`: the 48-byte key, the 32-byte signature
  hash and the signature without its hash-type byte. This module supplies
  btclean's transcription of the SHRINCS reference, `shrincsVerify`, as
  that parameter.

  The base layer does not say which SHRINCS context string a signature in a
  script is made under. `shrincsSchemes` takes it as an argument. The runs
  use `pqsig`'s context string, which `pqsig` marks a placeholder, so that
  the signatures the Go package would put in `commitment_signed` are the
  ones the rule checks. This is a choice of this package, not of the spec.
  P-521 verification stays a parameter here: its instantiation is separate
  work.

  Checked claims:
  - `shrincsVerify_length`: a signature `shrincsVerify` accepts is at least
    548 bytes: 5,777 on the stateless path, and at least the shortest
    stateful signature on the other.
  - `shrincsItemSize`: so the rule with this SHRINCS verification meets the
    spend theorems' standing hypothesis that every accepted SHRINCS
    signature is at least 49 bytes (`ShrincsItemSize`).
-/

namespace PqChain.Shrincs

open BtcLean BtcLean.Shrincs BtcLean.Script.Pq LeanScript.Pq

/-- SHRINCS verification under a context string, in the argument order the
rule's parameter takes: key, message, signature. -/
def shrincsVerifier (ctx : List UInt8) (key msg sig : List UInt8) : Bool :=
  shrincsVerify msg sig ctx key

/-- The verification parameters with the reference's SHRINCS verification
under `ctx`, and the given P-521 verification. -/
def shrincsSchemes (verifyP521 : List UInt8 → List UInt8 → List UInt8 → Bool)
    (ctx : List UInt8) : SigSchemes :=
  ⟨verifyP521, shrincsVerifier ctx⟩

/-- A signature `shrincsVerify` accepts is at least 548 bytes. -/
theorem shrincsVerify_length {msg sig ctx key : List UInt8}
    (h : shrincsVerify msg sig ctx key = true) : 548 ≤ sig.length := by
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
        have := (not_not.mp hsize).1
        rw [shrincsSfSignatureSizeMin_eq] at this
        exact this

/-- **The standing hypothesis holds.** A rule whose SHRINCS verification is
`shrincsVerifier ctx` accepts no SHRINCS signature under 49 bytes. -/
theorem shrincsItemSize {rule : Rule} {ctx : List UInt8}
    (h : rule.schemes.verifyShrincs = shrincsVerifier ctx) : ShrincsItemSize rule := by
  intro key msg sig hv
  rw [h] at hv
  have := shrincsVerify_length hv
  omega

end PqChain.Shrincs
