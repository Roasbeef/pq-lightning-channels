import PqChain.Props.Delay

/-!
  # Revocation

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  Every output that pays the owner of a commitment, `to_local`, each HTLC
  and PTLC output and each second-level output, has the two revocation
  leaves (CT6, HT1, HT5, PT7, PT10). This module states what a revocation
  spend puts in the witness, and what follows if those things are not
  available.

  ## What a revocation spend holds

  * `Revocation.p521`: a revocation spend has a witness item that verifies
    under `revocation_pubkey` on the spending transaction's message.
  * `Revocation.hybrid`: with ECC leaves disabled it also has a preimage of
    `per_commitment_hash` and an item that verifies under the remote node's
    `remote_pq_revocation_key`.

  ## What the specification's revocation scheme needs, as hypotheses

  Key derivation is not modelled: a tree takes its keys as byte strings.
  The specification derives `revocation_pubkey` from the remote node's
  revocation basepoint and the owner's per-commitment point as BOLT 3 does
  (KY1), sets `per_commitment_hash = SHA256(per_commitment_secret)` (KY6),
  and has the owner release the per-commitment secret of a commitment when
  it revokes that commitment. The intended consequence is that, before the
  owner releases the secret of commitment `n`, nobody can make a signature
  under the revocation key of commitment `n` or show a preimage of its
  `per_commitment_hash`.

  That consequence is a statement about what a party can compute, and this
  package has no model of knowledge. It is stated here in its
  witness-content form, as two hypotheses on the witness of a spend:

  * `¬ Carries rule ctx d wit k.revocation.1`: no item of the witness is
    accepted under the revocation key in this spend.
  * `¬ RevealsPreimage wit k.perCommitmentHash.1`: no item of the witness
    is a preimage of `per_commitment_hash`.

  Under the first, no revocation spend is accepted, through either leaf
  (`not_revocation_of_not_carries`). Under the second, with ECC leaves
  disabled, none is accepted either (`not_revocation_of_not_reveals`): the
  hybrid leaf checks the preimage whatever the P-521 key's standing. The
  `_unrevoked` theorems give, for each output, the paths that remain.

  What a reader must add, to read these as "a commitment that was not
  revoked cannot be punished": the derivation of KY1 with the hash to a
  scalar that the specification leaves open (open point 3); that the
  discrete logarithm of `revocation_pubkey` is not computable without both
  the remote node's basepoint secret and the per-commitment secret, which
  rests on the hardness of discrete logarithms on P-521; unforgeability of
  P-521 Schnorr; and preimage resistance of SHA-256 at
  `per_commitment_hash`. With ECC leaves enabled the first hypothesis
  alone decides, and it is exactly as strong as P-521.
-/

namespace PqChain.Props

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

variable {k : CommitKeys} {hash : Digest} {expiry : LockTime} {rule : Rule} {flags : Flags}
  {ctx : SpendContext} {d : Output} {wit : List (List UInt8)}

/-! ## What a revocation spend holds -/

/-- **A revocation spend carries the revocation key's signature.** Some
item of the witness is a P-521 signature item that the rule's P-521
verification accepts under `revocation_pubkey`, on the message of the
spending transaction for the revocation leaf the spend goes through. -/
theorem Revocation.p521 (h : Revocation k rule ctx d wit) :
    ∃ l, (l = k.revokeEcc ∨ l = k.revokeHybrid) ∧
      ∃ item ∈ wit, VerifiesP521 rule ctx l item k.revocation.1 := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact ⟨_, .inl rfl, h.p521 k.revocation.2⟩
  · exact ⟨_, .inr rfl, h.p521 k.revocation.2⟩

/-- **A revocation spend with ECC leaves disabled.** The witness holds an
item that verifies under `revocation_pubkey`, an item that verifies under
the remote node's `remote_pq_revocation_key`, both on the message of the
spending transaction for the hybrid revocation leaf, and a preimage of
`per_commitment_hash`. -/
theorem Revocation.hybrid (hdis : rule.eccDisabled = true) (h : Revocation k rule ctx d wit) :
    (∃ item ∈ wit, VerifiesP521 rule ctx k.revokeHybrid item k.revocation.1) ∧
      (∃ item ∈ wit, VerifiesShrincs rule ctx k.revokeHybrid item k.remotePqRevocation.1) ∧
      RevealsPreimage wit k.perCommitmentHash.1 := by
  rcases h with ⟨hen, -⟩ | ⟨h, hpq, hx⟩
  · simp [hdis] at hen
  · exact ⟨h.p521 k.revocation.2, (hpq.shrincs k.remotePqRevocation.2).2, hx⟩

/-- **No preimage, no hybrid revocation.** With ECC leaves disabled, a
witness that holds no preimage of `per_commitment_hash` is not a revocation
spend. -/
theorem not_revocation_of_not_reveals (hdis : rule.eccDisabled = true)
    (h : ¬ RevealsPreimage wit k.perCommitmentHash.1) : ¬ Revocation k rule ctx d wit :=
  fun hr => h (hr.hybrid hdis).2.2

/-! ## The paths that remain for a commitment that is not revoked -/

/-- What stands for "the commitment is not revoked" in a spend of output
`d`: no item of the witness is accepted under the revocation key, or ECC
leaves are disabled and no item of the witness is a preimage of
`per_commitment_hash`. Either makes the revocation path unavailable. -/
def Unrevoked (k : CommitKeys) (rule : Rule) (ctx : SpendContext) (d : Output)
    (wit : List (List UInt8)) : Prop :=
  ¬ Carries rule ctx d wit k.revocation.1 ∨
    (rule.eccDisabled = true ∧ ¬ RevealsPreimage wit k.perCommitmentHash.1)

/-- **No revocation spend of an unrevoked commitment.** Under `Unrevoked`,
the witness is not a revocation spend of the output. -/
theorem Unrevoked.not_revocation (h : Unrevoked k rule ctx d wit) : ¬ Revocation k rule ctx d wit := by
  rcases h with h | ⟨hdis, h⟩
  · exact not_revocation_of_not_carries h
  · exact not_revocation_of_not_reveals hdis h

/-- **`to_local` and the second-level output, unrevoked.** Every accepted
spend is the owner's delayed spend, so it satisfies the relative lock `to_self_delay`.

Hypotheses: the tree's binding hypothesis, `Active`, and `Unrevoked`. -/
theorem toLocal_unrevoked (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (hun : Unrevoked k rule ctx k.toLocalOutput wit)
    (h : Accepts rule flags ctx wit k.toLocalOutput) : Delayed k rule ctx k.toLocalOutput wit :=
  (toLocal_paths hbind hact h).resolve_right hun.not_revocation

/-- **An offered HTLC output, unrevoked.** Every accepted spend is through
a two-key leaf or is the remote node's success spend.

Hypotheses: the tree's binding hypothesis, `Active`, and `Unrevoked`. -/
theorem offeredHtlc_unrevoked (hbind : (k.offeredHtlc hash).Binding rule)
    (hact : Active rule flags) (hun : Unrevoked k rule ctx (k.offeredHtlc hash) wit)
    (h : Accepts rule flags ctx wit (k.offeredHtlc hash)) :
    TwoKey k rule ctx (k.offeredHtlc hash) wit ∨
      RemoteSuccess k rule ctx (k.offeredHtlc hash) wit hash := by
  rcases offeredHtlc_paths hbind hact h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact absurd h hun.not_revocation

/-- **A received HTLC output, unrevoked.** Every accepted spend is the
remote node's timeout spend or the owner's success spend.

Hypotheses: the tree's binding hypothesis, `Active`, and `Unrevoked`. -/
theorem receivedHtlc_unrevoked (hbind : (k.receivedHtlc hash expiry).Binding rule)
    (hact : Active rule flags) (hun : Unrevoked k rule ctx (k.receivedHtlc hash expiry) wit)
    (h : Accepts rule flags ctx wit (k.receivedHtlc hash expiry)) :
    RemoteTimeout k rule ctx (k.receivedHtlc hash expiry) wit expiry ∨
      OwnerSuccess k rule ctx (k.receivedHtlc hash expiry) wit hash := by
  rcases receivedHtlc_paths hbind hact h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact absurd h hun.not_revocation

/-- **An offered PTLC output, unrevoked.** Every accepted spend is through
a two-key leaf or is a claim.

Hypotheses: the tree's binding hypothesis, `Active`, and `Unrevoked`. -/
theorem offeredPtlc_unrevoked (hbind : k.offeredPtlc.Binding rule) (hact : Active rule flags)
    (hun : Unrevoked k rule ctx k.offeredPtlc wit)
    (h : Accepts rule flags ctx wit k.offeredPtlc) :
    TwoKey k rule ctx k.offeredPtlc wit ∨ Claim k rule ctx k.offeredPtlc wit := by
  rcases offeredPtlc_paths hbind hact h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact absurd h hun.not_revocation

/-- **A received PTLC output, unrevoked.** Every accepted spend is the
remote node's timeout spend or is through a two-key leaf.

Hypotheses: the tree's binding hypothesis, `Active`, and `Unrevoked`. -/
theorem receivedPtlc_unrevoked (hbind : (k.receivedPtlc expiry).Binding rule)
    (hact : Active rule flags) (hun : Unrevoked k rule ctx (k.receivedPtlc expiry) wit)
    (h : Accepts rule flags ctx wit (k.receivedPtlc expiry)) :
    RemoteTimeout k rule ctx (k.receivedPtlc expiry) wit expiry ∨
      TwoKey k rule ctx (k.receivedPtlc expiry) wit := by
  rcases receivedPtlc_paths hbind hact h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact absurd h hun.not_revocation

end PqChain.Props
