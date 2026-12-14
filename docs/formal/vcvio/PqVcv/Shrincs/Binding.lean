import PqVcv.Shrincs.Stateless

/-!
# Each path of SHRINCS binds the other path's root

A SHRINCS public key is `pk_seed ‖ sl_root ‖ sf_root`. The stateless path
signs `sf_root ‖ M` under `pk_seed ‖ sl_root`, and the stateful path signs a
message that carries `sl_root` (`0x00 ‖ len(ctx) ‖ ctx ‖ sl_root ‖ M`) under
`pk_seed ‖ sf_root`, with `sf_root` also in its message hash. Without this,
an attacker could pair an honest root with a root of its own: a public key
`pk_seed ‖ sl_root ‖ sf_root'` would accept every honest stateless
signature.

This module states the combined verifier (`verify`) and the facts that turn
a cross-root forgery into a forgery against one path:

* `verify_cases`: a signature `verify` accepts is a stateless signature that
  VCVio's SLH-DSA verifier accepts on `sf_root ‖ M`, or a stateful one that
  the GXMSS verifier accepts on `(sf_root, 0x00 ‖ len(ctx) ‖ ctx ‖ sl_root ‖ M)`.
* `statelessMsg_injective` and `statefulMsg_injective`: the two message
  encodings are injective, so each signed message determines the other
  path's root, the context and `M`.
* `stateless_fresh_of_root_ne` and `stateful_fresh_of_root_ne`: if the
  honest holder only ever signs with its own roots, any signature accepted
  under a public key with a different other-path root is on a message the
  holder never signed, so it is a forgery in the game of that path
  (`PqVcv.Shrincs.Stateless.stateless_bound` or
  `PqVcv.Shrincs.fxmss_bound`).

These are statements about byte strings and are proved outright; they need
no assumption on the hash.
-/

namespace PqVcv.Shrincs.Binding

open PqVcv.Shrincs PqVcv.Shrincs.Vectors PqVcv.Shrincs.Stateless

/-- SHRINCS verification for a key whose stateful path is a balanced tree of
depth `d`: a first byte of `255` selects the stateless path, any other the
stateful one. Public keys of another length and contexts over 255 bytes
reject. btclean: `shrincsVerify`, restricted to the balanced shape. -/
def verify (d : ℕ) (pk msg ctx sig : List UInt8) : Bool :=
  if pk.length ≠ 48 ∨ 255 < ctx.length then false
  else
    match sig with
    | [] => false
    | b :: _ => if b = 255 then verifyStateless pk msg ctx sig else verifyStateful d pk msg ctx sig

/-- What `verify` accepts is accepted by one of the two paths' verifiers. -/
theorem verify_cases {d : ℕ} {pk msg ctx sig : List UInt8} (h : verify d pk msg ctx sig = true) :
    verifyStateless pk msg ctx sig = true ∨ verifyStateful d pk msg ctx sig = true := by
  unfold verify at h
  split_ifs at h
  match sig, h with
  | b :: _, h =>
    simp only at h
    split_ifs at h
    · exact Or.inl h
    · exact Or.inr h

/-- The stateless message `sf_root ‖ M` determines the root and `M`. -/
theorem statelessMsg_injective {r r' : Node} {m m' : List UInt8}
    (h : r.toList ++ m = r'.toList ++ m') : r = r' ∧ m = m' := by
  have hl : r.toList.length = r'.toList.length := by simp
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  exact ⟨Vector.toList_inj.mp h1, h2⟩

/-- The domain prefix `0x00 ‖ len(ctx) ‖ ctx` is prefix-free for contexts of
at most 255 bytes: it determines the context and what follows it. -/
theorem contextPrefix_append_injective {c c' rest rest' : List UInt8}
    (hc : c.length ≤ 255) (hc' : c'.length ≤ 255)
    (h : contextPrefix c ++ rest = contextPrefix c' ++ rest') : c = c' ∧ rest = rest' := by
  simp only [contextPrefix, List.cons_append, List.nil_append,
    List.cons.injEq, true_and] at h
  obtain ⟨hlen, h⟩ := h
  have hl : c.length = c'.length := by
    have : c.length % 256 = c'.length % 256 := by
      simpa [UInt8.toNat_ofNat] using congrArg UInt8.toNat hlen
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  exact ⟨h1, h2⟩

/-- The stateful message `0x00 ‖ len(ctx) ‖ ctx ‖ sl_root ‖ M` determines the
context, the stateless root and `M`, for contexts of at most 255 bytes. -/
theorem statefulMsg_injective {c c' m m' : List UInt8} {s s' : Node}
    (hc : c.length ≤ 255) (hc' : c'.length ≤ 255)
    (h : contextPrefix c ++ s.toList ++ m = contextPrefix c' ++ s'.toList ++ m') :
    c = c' ∧ s = s' ∧ m = m' := by
  simp only [List.append_assoc] at h
  obtain ⟨hcc, hrest⟩ := contextPrefix_append_injective hc hc' h
  obtain ⟨hs, hm⟩ := statelessMsg_injective hrest
  exact ⟨hcc, hs, hm⟩

/-- **Stateless binding.** If every message the honest stateless signer
signed begins with its own stateful root `r`, then a stateless message under
another stateful root `r'` was never signed. A signature that `verify`
accepts under a public key whose stateful root is `r'` is then a forgery
against SLH-DSA on a fresh message. -/
theorem stateless_fresh_of_root_ne {r r' : Node} {signed : List (List UInt8)}
    (hsigned : ∀ x ∈ signed, ∃ m, x = r.toList ++ m) (hne : r' ≠ r) (m : List UInt8) :
    r'.toList ++ m ∉ signed := by
  intro hm
  obtain ⟨m₀, h⟩ := hsigned _ hm
  exact hne (statelessMsg_injective h).1

/-- **Stateful binding.** If every message the honest stateful signer signed
carries its own stateless root `s` (with contexts of at most 255 bytes),
then a stateful message carrying another stateless root `s'` was never
signed, whatever its context. -/
theorem stateful_fresh_of_root_ne {s s' : Node} {signed : List (List UInt8)}
    (hsigned : ∀ x ∈ signed, ∃ c m, c.length ≤ 255 ∧ x = contextPrefix c ++ s.toList ++ m)
    (hne : s' ≠ s) {c : List UInt8} (hc : c.length ≤ 255) (m : List UInt8) :
    contextPrefix c ++ s'.toList ++ m ∉ signed := by
  intro hm
  obtain ⟨c₀, m₀, hc₀, h⟩ := hsigned _ hm
  exact hne (statefulMsg_injective hc hc₀ h).2.1

/-! ## The combined verifier on the reference vectors -/

#guard let (pk, m, c, s) := b8First; verify 8 pk m c s
#guard let (pk, m, c, s) := b1Ctr1; verify 1 pk m c s
#guard let (pk, m, c, s) := statelessHedgedCtx; verify 8 pk m c s
#guard let (pk, m, c, s) := b8FallsBack; verify 8 pk m c s

-- Swapping in another stateful root rejects the honest stateless signature:
-- the public key `pk_seed ‖ sl_root ‖ sf_root'` with one bit of `sf_root` changed.
#guard let (pk, m, c, s) := statelessHedgedCtx; !verify 8 (mutateAt 40 pk) m c s

-- Swapping in another stateless root rejects the honest stateful signature.
#guard let (pk, m, c, s) := b8First; !verify 8 (mutateAt 20 pk) m c s

end PqVcv.Shrincs.Binding
