import PqChain.Props.Basic

/-!
  # The spending paths of a commitment's outputs

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  Each output of a commitment has a few *paths*, the conditions document 3
  and document 4 give it, and each path has an ECC leaf and a hybrid leaf.
  This module names the paths and proves, for each output, that every
  accepted spend is a spend along one of that output's paths. The theorems
  about the channel in the other modules of `PqChain.Props` are stated for
  the paths, so each is proved once and holds for every output that has the
  path.

  | Path | Leaves | What the witness holds |
  |---|---|---|
  | `Delayed` | `to_local_delay_ecc`, `to_local_delay_hybrid` | the owner's delayed key's signature, with its SHRINCS signature in the hybrid leaf; the relative lock `to_self_delay` is met |
  | `Revocation` | `to_local_revoke_ecc`, `to_local_revoke_hybrid`, which are also the HTLC revocation leaves | the revocation key's signature, and in the hybrid leaf a preimage of `per_commitment_hash` and the remote node's SHRINCS signature |
  | `TwoKey` | the two-key leaves that a second-level transaction spends | both nodes' HTLC signatures, with both per-commitment SHRINCS signatures in the hybrid leaf |
  | `RemoteSuccess` | `offered_success_ecc`, `offered_success_hybrid` | the remote node's HTLC signature and a 32-byte preimage of the payment hash, with the remote node's SHRINCS signature in the hybrid leaf |
  | `OwnerSuccess` | `received_success_ecc`, `received_success_hybrid` | both nodes' HTLC signatures and a 32-byte preimage of the payment hash, with both per-commitment SHRINCS signatures in the hybrid leaf |
  | `RemoteTimeout` | `received_timeout_ecc`, `received_timeout_hybrid` | the remote node's HTLC signature, with its SHRINCS signature in the hybrid leaf; the absolute lock `cltv_expiry` is met |
  | `Claim` | `offered_ptlc_claim_ecc`, `offered_ptlc_claim_hybrid` | both nodes' HTLC signatures, with the remote node's SHRINCS signature in the hybrid leaf |
  | `Payment` | `to_remote_ecc`, `to_remote_hybrid` | the payment key's signature, with its SHRINCS signature in the hybrid leaf |

  "Local" is the commitment's owner and "remote" is the node that signed
  the commitment, as in `PqChain.Script.CommitKeys`.

  | Output | Theorem | Paths |
  |---|---|---|
  | `to_local`, and the second-level output | `toLocal_paths` | `Delayed`, `Revocation` |
  | `to_remote`, a PTLC-claim output | `toRemote_paths` | `Payment` |
  | Offered HTLC | `offeredHtlc_paths` | `TwoKey`, `RemoteSuccess`, `Revocation` |
  | Received HTLC | `receivedHtlc_paths` | `RemoteTimeout`, `OwnerSuccess`, `Revocation` |
  | Offered PTLC | `offeredPtlc_paths` | `TwoKey`, `Claim`, `Revocation` |
  | Received PTLC | `receivedPtlc_paths` | `RemoteTimeout`, `TwoKey`, `Revocation` |

  Each `_paths` theorem is the forward half of the output's spend theorem.
  It takes the spend theorem's hypotheses: `Output.Binding` for the tree
  and `Active`. In each path the ECC leaf's case carries the fact that ECC
  leaves are enabled, so with ECC leaves disabled only the hybrid case is
  left (`PqChain.Props.Disabled`).

  `toLocal_spend_iff` restates btclean's `ToLocal.spend_iff` with `Via` and
  `Signed`, the vocabulary of the other spend theorems. It belongs with
  `CommitKeys.toLocal_disabled_spend_iff` in `PqChain.Script.Outputs`, and
  is here because this package of properties does not edit that module.
-/

namespace PqChain.Props

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

/-- An item of the witness is a preimage of the hash under SHA-256. -/
def RevealsPreimage (wit : List (List UInt8)) (hash : List UInt8) : Prop :=
  ∃ x ∈ wit, Sha256.sha256 x = hash

/-- An item of the witness is a 32-byte preimage of the hash under
SHA-256, the form of a payment preimage. -/
def RevealsPreimage32 (wit : List (List UInt8)) (hash : List UInt8) : Prop :=
  ∃ x ∈ wit, x.length = 32 ∧ Sha256.sha256 x = hash

section Paths

variable (k : CommitKeys) (rule : Rule) (ctx : SpendContext) (d : Output)
  (wit : List (List UInt8))

/-- **The owner's delayed spend** of output `d`: through
`to_local_delay_ecc` with the delayed key's signature, or through
`to_local_delay_hybrid` with that signature and the owner's SHRINCS
signature; and the relative lock `to_self_delay` is met. -/
def Delayed : Prop :=
  ((rule.eccDisabled = false ∧
      SignedThrough rule ctx d wit k.toLocal.delayEcc k.localDelayed.1) ∨
    (SignedThrough rule ctx d wit k.toLocal.delayHybrid k.localDelayed.1 ∧
      SignedThrough rule ctx d wit k.toLocal.delayHybrid k.localPqDelayed.1)) ∧
  k.toSelfDelay.1 ≠ 0 ∧ SequenceMet ctx k.toSelfDelay.1

/-- **A revocation spend** of output `d`: through the ECC revocation leaf
with the revocation key's signature, or through the hybrid revocation leaf
with that signature, the remote node's SHRINCS signature and a preimage of
`per_commitment_hash`. -/
def Revocation : Prop :=
  (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit k.revokeEcc k.revocation.1) ∨
  (SignedThrough rule ctx d wit k.revokeHybrid k.revocation.1 ∧
    SignedThrough rule ctx d wit k.revokeHybrid k.remotePqRevocation.1 ∧
    RevealsPreimage wit k.perCommitmentHash.1)

/-- **A spend through a two-key leaf**, the leaf a second-level
transaction spends (HT6, PT11): both nodes' HTLC signatures, and in the
hybrid leaf both per-commitment SHRINCS signatures as well. -/
def TwoKey : Prop :=
  (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit k.timeoutEcc k.localHtlc.1 ∧
    SignedThrough rule ctx d wit k.timeoutEcc k.remoteHtlc.1) ∨
  (SignedThrough rule ctx d wit k.timeoutHybrid k.localHtlc.1 ∧
    SignedThrough rule ctx d wit k.timeoutHybrid k.localPqHtlc.1 ∧
    SignedThrough rule ctx d wit k.timeoutHybrid k.remoteHtlc.1 ∧
    SignedThrough rule ctx d wit k.timeoutHybrid k.remotePqHtlc.1)

/-- **The remote node's success spend** of an offered HTLC: its HTLC
signature, in the hybrid leaf its SHRINCS signature under `pq_payment_key`
as well, and a 32-byte preimage of the payment hash. -/
def RemoteSuccess (hash : Digest) : Prop :=
  ((rule.eccDisabled = false ∧
      SignedThrough rule ctx d wit (k.offeredSuccessEcc hash) k.remoteHtlc.1) ∨
    (SignedThrough rule ctx d wit (k.offeredSuccessHybrid hash) k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit (k.offeredSuccessHybrid hash) k.remotePqPayment.1)) ∧
  RevealsPreimage32 wit hash.1

/-- **The owner's success spend** of a received HTLC, by the HTLC-success
transaction: both nodes' HTLC signatures, in the hybrid leaf both
per-commitment SHRINCS signatures as well, and a 32-byte preimage of the
payment hash. -/
def OwnerSuccess (hash : Digest) : Prop :=
  ((rule.eccDisabled = false ∧
      SignedThrough rule ctx d wit (k.receivedSuccessEcc hash) k.localHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedSuccessEcc hash) k.remoteHtlc.1) ∨
    (SignedThrough rule ctx d wit (k.receivedSuccessHybrid hash) k.localHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedSuccessHybrid hash) k.localPqHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedSuccessHybrid hash) k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedSuccessHybrid hash) k.remotePqHtlc.1)) ∧
  RevealsPreimage32 wit hash.1

/-- **The remote node's timeout spend** of a received HTLC or PTLC: its
HTLC signature, in the hybrid leaf its SHRINCS signature under
`pq_payment_key` as well; and the absolute lock `cltv_expiry` is met. -/
def RemoteTimeout (expiry : LockTime) : Prop :=
  ((rule.eccDisabled = false ∧
      SignedThrough rule ctx d wit (k.receivedTimeoutEcc expiry) k.remoteHtlc.1) ∨
    (SignedThrough rule ctx d wit (k.receivedTimeoutHybrid expiry) k.remoteHtlc.1 ∧
      SignedThrough rule ctx d wit (k.receivedTimeoutHybrid expiry) k.remotePqPayment.1)) ∧
  expiry.1 ≠ 0 ∧ LockTimeMet ctx expiry.1

/-- **The claim of an offered PTLC**, by the PTLC-claim transaction: both
nodes' HTLC signatures, and in the hybrid leaf the remote node's SHRINCS
signature under `pq_payment_key` as well. -/
def Claim : Prop :=
  (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit k.claimEcc k.remoteHtlc.1 ∧
    SignedThrough rule ctx d wit k.claimEcc k.localHtlc.1) ∨
  (SignedThrough rule ctx d wit k.claimHybrid k.remoteHtlc.1 ∧
    SignedThrough rule ctx d wit k.claimHybrid k.remotePqPayment.1 ∧
    SignedThrough rule ctx d wit k.claimHybrid k.localHtlc.1)

end Paths

/-- **A spend of a `to_remote` tree**: the payment key's signature, and in
the hybrid leaf the SHRINCS signature under the tree's SHRINCS key as
well. -/
def Payment (p : PaymentKeys) (rule : Rule) (ctx : SpendContext) (d : Output)
    (wit : List (List UInt8)) : Prop :=
  (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit p.ecc p.key.1) ∨
  (SignedThrough rule ctx d wit p.hybrid p.key.1 ∧ SignedThrough rule ctx d wit p.hybrid p.pqKey.1)

variable {k : CommitKeys} {hash : Digest} {expiry : LockTime} {rule : Rule} {flags : Flags}
  {ctx : SpendContext} {wit : List (List UInt8)}

/-- Builds `SignedThrough` from a spend through a leaf and an accepted
item of it. -/
local macro "through " hvia:term ", " hsig:term : term =>
  `(SignedThrough.intro $hvia (by simp) $hsig)

/-- Finds an item of a spend's items in the witness. -/
local macro "reveal " hvia:term : term => `(mem_of_via $hvia (by simp))

/-! ## `to_local` and the second-level output -/

/-- **The accepted spends of `to_local`**, in the vocabulary of the other spend
theorems. Under the output's binding hypothesis the base-layer rule accepts
a witness for the root exactly in four cases, each the items below, in
witness order, followed by that leaf's script and proof:

1. ECC leaves enabled, `to_local_delay_ecc`: `<local_delayedsig>`; the delay
   is not zero and the input's sequence satisfies it.
2. ECC leaves enabled, `to_local_revoke_ecc`: `<revocation_sig>`.
3. `to_local_delay_hybrid`: `<local_pq_delayed_sig> <local_delayedsig>`; the
   delay is not zero and the input's sequence satisfies it.
4. `to_local_revoke_hybrid`: `<remote_pq_revocation_sig>
   <per_commitment_secret> <revocation_sig>`.

This is btclean's `LeanScript.Examples.ToLocal.spend_iff` over the
commitment's keys. -/
theorem toLocal_spend_iff (k : CommitKeys) (rule : Rule) (hbind : k.toLocalOutput.Binding rule)
    {flags : Flags} (hact : Active rule flags) (ctx : SpendContext) (wit : List (List UInt8)) :
    Accepts rule flags ctx wit k.toLocalOutput ↔
      (rule.eccDisabled = false ∧ ∃ sig,
        Via rule k.toLocalOutput wit k.toLocal.delayEcc [sig] ∧
        Signed (Output.leafEnv rule ctx k.toLocal.delayEcc) sig k.localDelayed.1 ∧
        k.toSelfDelay.1 ≠ 0 ∧
        (Output.leafEnv rule ctx k.toLocal.delayEcc).sequenceOk k.toSelfDelay.1 = true) ∨
      (rule.eccDisabled = false ∧ ∃ revocationSig,
        Via rule k.toLocalOutput wit k.toLocal.revokeEcc [revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.toLocal.revokeEcc) revocationSig k.revocation.1) ∨
      (∃ pqSig sig,
        Via rule k.toLocalOutput wit k.toLocal.delayHybrid [pqSig, sig] ∧
        Signed (Output.leafEnv rule ctx k.toLocal.delayHybrid) sig k.localDelayed.1 ∧
        Signed (Output.leafEnv rule ctx k.toLocal.delayHybrid) pqSig k.localPqDelayed.1 ∧
        k.toSelfDelay.1 ≠ 0 ∧
        (Output.leafEnv rule ctx k.toLocal.delayHybrid).sequenceOk k.toSelfDelay.1 = true) ∨
      (∃ remotePqSig secret revocationSig,
        Via rule k.toLocalOutput wit k.toLocal.revokeHybrid
          [remotePqSig, secret, revocationSig] ∧
        Signed (Output.leafEnv rule ctx k.toLocal.revokeHybrid) revocationSig k.revocation.1 ∧
        Sha256.sha256 secret = k.perCommitmentHash.1 ∧
        Signed (Output.leafEnv rule ctx k.toLocal.revokeHybrid) remotePqSig
          k.remotePqRevocation.1) := by
  unfold Accepts
  rw [LeanScript.Examples.ToLocal.spend_iff k.toLocal rule hbind hact.cltv hact.csv
    hact.shrincsSize ctx wit]
  simp only [Via, Signed]
  constructor
  · rintro (⟨hen, proof, s0, hmem, rfl, n0, k0, hd, hok⟩ | ⟨hen, proof, s0, hmem, rfl, n0, k0⟩ |
      ⟨proof, s0, s1, hmem, rfl, n0, k0, n1, k1, hd, hok⟩ |
      ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩)
    · exact .inl ⟨hen, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, hd, hok⟩
    · exact .inr (.inl ⟨hen, s0, ⟨proof, hmem, rfl⟩, n0, k0⟩)
    · exact .inr (.inr (.inl ⟨s1, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, ⟨n1, k1⟩, hd, hok⟩))
    · exact .inr (.inr (.inr ⟨s1, x, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, hx, n1, k1⟩))
  · rintro (⟨hen, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, hd, hok⟩ |
      ⟨hen, s0, ⟨proof, hmem, rfl⟩, n0, k0⟩ |
      ⟨s1, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, ⟨n1, k1⟩, hd, hok⟩ |
      ⟨s1, x, s0, ⟨proof, hmem, rfl⟩, ⟨n0, k0⟩, hx, n1, k1⟩)
    · exact .inl ⟨hen, proof, s0, hmem, rfl, n0, k0, hd, hok⟩
    · exact .inr (.inl ⟨hen, proof, s0, hmem, rfl, n0, k0⟩)
    · exact .inr (.inr (.inl ⟨proof, s0, s1, hmem, rfl, n0, k0, n1, k1, hd, hok⟩))
    · exact .inr (.inr (.inr ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩))

/-- **The paths of `to_local` and of the second-level output.** Every
accepted spend is the owner's delayed spend or a revocation spend.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem toLocal_paths (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.toLocalOutput) :
    Delayed k rule ctx k.toLocalOutput wit ∨ Revocation k rule ctx k.toLocalOutput wit := by
  rcases (toLocal_spend_iff k rule hbind hact ctx wit).mp h with
    ⟨hen, sig, hvia, hs, hd, hok⟩ | ⟨hen, sig, hvia, hs⟩ | ⟨pq, sig, hvia, hs, hpq, hd, hok⟩ |
    ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl ⟨.inl ⟨hen, through hvia, hs⟩, hd, (sequenceOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inl ⟨hen, through hvia, hs⟩)
  · exact .inl ⟨.inr ⟨through hvia, hs, through hvia, hpq⟩, hd,
      (sequenceOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inr ⟨through hvia, hs, through hvia, hpq, x, reveal hvia, hx⟩)

/-! ## `to_remote` -/

/-- **The paths of a `to_remote` tree.** Every accepted spend carries the
payment key's signature, through the ECC leaf, or through the hybrid leaf
with the SHRINCS key's signature.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem toRemote_paths {p : PaymentKeys} (hbind : p.output.Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit p.output) :
    Payment p rule ctx p.output wit := by
  rcases (p.spend_iff rule hbind hact ctx wit).mp h with ⟨hen, sig, hvia, hs⟩ |
    ⟨pq, sig, hvia, hs, hpq⟩
  · exact .inl ⟨hen, through hvia, hs⟩
  · exact .inr ⟨through hvia, hs, through hvia, hpq⟩

/-! ## The HTLC and PTLC outputs -/

/-- **The paths of an offered HTLC output** (document 3, section 4.4).
Every accepted spend is a spend through a two-key leaf, the remote node's
success spend with the preimage, or a revocation spend.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem offeredHtlc_paths (hbind : (k.offeredHtlc hash).Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit (k.offeredHtlc hash)) :
    TwoKey k rule ctx (k.offeredHtlc hash) wit ∨
      RemoteSuccess k rule ctx (k.offeredHtlc hash) wit hash ∨
      Revocation k rule ctx (k.offeredHtlc hash) wit := by
  rcases (CommitKeys.offeredHtlc_spend_iff rule hbind hact ctx wit).mp h with
    ⟨hen, r, l, hvia, hl, hr⟩ | ⟨hen, x, r, hvia, hr, hlen, hx⟩ | ⟨hen, sig, hvia, hs⟩ |
    ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ | ⟨x, pr, r, hvia, hr, hpr, hlen, hx⟩ |
    ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl (.inl ⟨hen, through hvia, hl, through hvia, hr⟩)
  · exact .inr (.inl ⟨.inl ⟨hen, through hvia, hr⟩, x, reveal hvia, hlen, hx⟩)
  · exact .inr (.inr (.inl ⟨hen, through hvia, hs⟩))
  · exact .inl (.inr ⟨through hvia, hl, through hvia, hpl, through hvia, hr, through hvia, hpr⟩)
  · exact .inr (.inl ⟨.inr ⟨through hvia, hr, through hvia, hpr⟩, x, reveal hvia, hlen, hx⟩)
  · exact .inr (.inr (.inr ⟨through hvia, hs, through hvia, hpq, x, reveal hvia, hx⟩))

/-- **The paths of a received HTLC output** (document 3, section 4.5).
Every accepted spend is the remote node's timeout spend after the expiry,
the owner's success spend with the preimage, or a revocation spend.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem receivedHtlc_paths (hbind : (k.receivedHtlc hash expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedHtlc hash expiry)) :
    RemoteTimeout k rule ctx (k.receivedHtlc hash expiry) wit expiry ∨
      OwnerSuccess k rule ctx (k.receivedHtlc hash expiry) wit hash ∨
      Revocation k rule ctx (k.receivedHtlc hash expiry) wit := by
  rcases (CommitKeys.receivedHtlc_spend_iff rule hbind hact ctx wit).mp h with
    ⟨hen, r, hvia, hr, hd, hok⟩ | ⟨hen, r, l, x, hvia, hlen, hx, hl, hr⟩ |
    ⟨hen, sig, hvia, hs⟩ | ⟨pr, r, hvia, hr, hpr, hd, hok⟩ |
    ⟨pr, r, pl, l, x, hvia, hlen, hx, hl, hpl, hr, hpr⟩ | ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl ⟨.inl ⟨hen, through hvia, hr⟩, hd, (lockTimeOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inl ⟨.inl ⟨hen, through hvia, hl, through hvia, hr⟩, x, reveal hvia, hlen, hx⟩)
  · exact .inr (.inr (.inl ⟨hen, through hvia, hs⟩))
  · exact .inl ⟨.inr ⟨through hvia, hr, through hvia, hpr⟩, hd,
      (lockTimeOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inl ⟨.inr ⟨through hvia, hl, through hvia, hpl, through hvia, hr,
      through hvia, hpr⟩, x, reveal hvia, hlen, hx⟩)
  · exact .inr (.inr (.inr ⟨through hvia, hs, through hvia, hpq, x, reveal hvia, hx⟩))

/-- **The paths of an offered PTLC output** (document 4, section 5.1).
Every accepted spend is a spend through a two-key leaf, which the
PTLC-timeout transaction spends, a claim, or a revocation spend.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem offeredPtlc_paths (hbind : k.offeredPtlc.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.offeredPtlc) :
    TwoKey k rule ctx k.offeredPtlc wit ∨ Claim k rule ctx k.offeredPtlc wit ∨
      Revocation k rule ctx k.offeredPtlc wit := by
  rcases (CommitKeys.offeredPtlc_spend_iff rule hbind hact ctx wit).mp h with
    ⟨hen, r, l, hvia, hl, hr⟩ | ⟨hen, l, r, hvia, hr, hl⟩ | ⟨hen, sig, hvia, hs⟩ |
    ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ | ⟨l, pr, r, hvia, hr, hpr, hl⟩ |
    ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl (.inl ⟨hen, through hvia, hl, through hvia, hr⟩)
  · exact .inr (.inl (.inl ⟨hen, through hvia, hr, through hvia, hl⟩))
  · exact .inr (.inr (.inl ⟨hen, through hvia, hs⟩))
  · exact .inl (.inr ⟨through hvia, hl, through hvia, hpl, through hvia, hr, through hvia, hpr⟩)
  · exact .inr (.inl (.inr ⟨through hvia, hr, through hvia, hpr, through hvia, hl⟩))
  · exact .inr (.inr (.inr ⟨through hvia, hs, through hvia, hpq, x, reveal hvia, hx⟩))

/-- **The paths of a received PTLC output** (document 4, section 5.2).
Every accepted spend is the remote node's timeout spend after the expiry, a
spend through a two-key leaf, which the PTLC-success transaction spends, or
a revocation spend.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem receivedPtlc_paths (hbind : (k.receivedPtlc expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedPtlc expiry)) :
    RemoteTimeout k rule ctx (k.receivedPtlc expiry) wit expiry ∨
      TwoKey k rule ctx (k.receivedPtlc expiry) wit ∨
      Revocation k rule ctx (k.receivedPtlc expiry) wit := by
  rcases (CommitKeys.receivedPtlc_spend_iff rule hbind hact ctx wit).mp h with
    ⟨hen, r, hvia, hr, hd, hok⟩ | ⟨hen, r, l, hvia, hl, hr⟩ | ⟨hen, sig, hvia, hs⟩ |
    ⟨pr, r, hvia, hr, hpr, hd, hok⟩ | ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ |
    ⟨pq, x, sig, hvia, hs, hx, hpq⟩
  · exact .inl ⟨.inl ⟨hen, through hvia, hr⟩, hd, (lockTimeOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inl (.inl ⟨hen, through hvia, hl, through hvia, hr⟩))
  · exact .inr (.inr (.inl ⟨hen, through hvia, hs⟩))
  · exact .inl ⟨.inr ⟨through hvia, hr, through hvia, hpr⟩, hd,
      (lockTimeOk_iff rule ctx _ _).mp hok⟩
  · exact .inr (.inl (.inr ⟨through hvia, hl, through hvia, hpl, through hvia, hr,
      through hvia, hpr⟩))
  · exact .inr (.inr (.inr ⟨through hvia, hs, through hvia, hpq, x, reveal hvia, hx⟩))

end PqChain.Props
