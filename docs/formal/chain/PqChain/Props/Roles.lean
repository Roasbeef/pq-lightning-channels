import PqChain.Props.Paths

/-!
  # Whose signatures every accepted spend of each output carries

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  A commitment's trees hold keys of three roles: keys of the commitment's
  *owner* (`local_delayedpubkey`, `local_htlcpubkey` and the owner's SHRINCS
  keys), keys of the *remote node* (`remotepubkey`, `remote_htlcpubkey` and
  the remote node's SHRINCS keys), and the *revocation key*
  (`revocation_pubkey`), which document 2 derives so that the remote node
  can use it once the owner has revoked the commitment.

  For each output this module says which roles' signatures every accepted
  spend carries.

  | Output | Theorem | Every accepted spend carries a P-521 signature under |
  |---|---|---|
  | `to_local`, second level | `toLocal_roles` | the owner's delayed key, or the revocation key |
  | `to_remote` | `toRemote_roles` | the remote node's payment key |
  | Offered HTLC | `offeredHtlc_roles` | the remote node's HTLC key, or the revocation key |
  | Received HTLC | `receivedHtlc_roles` | the remote node's HTLC key, or the revocation key |
  | Offered PTLC | `offeredPtlc_roles` | the remote node's HTLC key, or the revocation key |
  | Received PTLC | `receivedPtlc_roles` | the remote node's HTLC key, or the revocation key |

  So every accepted spend of an HTLC or PTLC output has a witness item that
  verifies under `remote_htlcpubkey` or under `revocation_pubkey`: the
  owner's paths are the two-key leaves, which check the remote node's key
  on the same transaction. That is "not on the owner's signatures alone"
  only if those two keys differ, as byte strings, from the owner's keys.
  Nothing in a tree says they do, and no theorem here assumes it.

  The `_disabled` theorems are the hybrid form. With ECC leaves disabled,
  every accepted spend carries, beside the P-521 signature, a SHRINCS
  signature under a named SHRINCS key of the same role.

  | Output | Theorem | And a SHRINCS signature under |
  |---|---|---|
  | `to_local`, second level | `toLocal_roles_disabled` | `local_pq_delayed_key` beside the delayed key, `remote_pq_revocation_key` beside the revocation key |
  | `to_remote` | `toRemote_roles_disabled` | `remote_pq_payment_key` |
  | HTLC and PTLC outputs | `offeredHtlc_roles_disabled` and the three like it | `remote_pq_htlc_key` or `remote_pq_payment_key` beside the remote node's HTLC key, `remote_pq_revocation_key` beside the revocation key |

  `SignedThrough.p521` and `SignedThrough.shrincs` turn "carries a
  signature under a key" into "an item of the witness verifies under the
  key with the rule's verification parameter, on the message of the
  spending transaction for the leaf".

  No row says who can take an output. What a reader must add to read a row
  as "only that role can take the output": unforgeability of P-521 Schnorr, and in the hybrid form of
  SHRINCS, under the keys named, at the messages of the spending
  transaction; and that the role's node signed nothing else. With ECC
  leaves enabled the rows hold with the P-521 signature alone, which is
  rule MD4 of the specification: until ECC leaves are disabled every output
  is as strong as P-521.
-/

namespace PqChain.Props

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

variable {k : CommitKeys} {p : PaymentKeys} {hash : Digest} {expiry : LockTime} {rule : Rule}
  {flags : Flags} {ctx : SpendContext} {d : Output} {wit : List (List UInt8)}

/-! ## The signatures of each path -/

/-- The owner's delayed spend carries the delayed key's signature. -/
theorem Delayed.owner (h : Delayed k rule ctx d wit) : Carries rule ctx d wit k.localDelayed.1 := by
  rcases h.1 with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h.carries

/-- A revocation spend carries the revocation key's signature. -/
theorem Revocation.revocationKey (h : Revocation k rule ctx d wit) :
    Carries rule ctx d wit k.revocation.1 := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h.carries

/-- A spend through a two-key leaf carries the owner's HTLC signature. -/
theorem TwoKey.owner (h : TwoKey k rule ctx d wit) : Carries rule ctx d wit k.localHtlc.1 := by
  rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h.carries

/-- A spend through a two-key leaf carries the remote node's HTLC
signature. -/
theorem TwoKey.remote (h : TwoKey k rule ctx d wit) : Carries rule ctx d wit k.remoteHtlc.1 := by
  rcases h with ⟨-, -, h⟩ | ⟨-, -, h, -⟩ <;> exact h.carries

/-- The remote node's success spend carries its HTLC signature. -/
theorem RemoteSuccess.remote (h : RemoteSuccess k rule ctx d wit hash) :
    Carries rule ctx d wit k.remoteHtlc.1 := by
  rcases h.1 with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h.carries

/-- The owner's success spend carries the owner's HTLC signature. -/
theorem OwnerSuccess.owner (h : OwnerSuccess k rule ctx d wit hash) :
    Carries rule ctx d wit k.localHtlc.1 := by
  rcases h.1 with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h.carries

/-- The owner's success spend carries the remote node's HTLC signature. -/
theorem OwnerSuccess.remote (h : OwnerSuccess k rule ctx d wit hash) :
    Carries rule ctx d wit k.remoteHtlc.1 := by
  rcases h.1 with ⟨-, -, h⟩ | ⟨-, -, h, -⟩ <;> exact h.carries

/-- The remote node's timeout spend carries its HTLC signature. -/
theorem RemoteTimeout.remote (h : RemoteTimeout k rule ctx d wit expiry) :
    Carries rule ctx d wit k.remoteHtlc.1 := by
  rcases h.1 with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h.carries

/-- A claim of an offered PTLC carries the owner's HTLC signature. -/
theorem Claim.owner (h : Claim k rule ctx d wit) : Carries rule ctx d wit k.localHtlc.1 := by
  rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact h.carries

/-- A claim of an offered PTLC carries the remote node's HTLC signature. -/
theorem Claim.remote (h : Claim k rule ctx d wit) : Carries rule ctx d wit k.remoteHtlc.1 := by
  rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h.carries

/-- A spend of a `to_remote` tree carries the payment key's signature. -/
theorem Payment.key (h : Payment p rule ctx d wit) : Carries rule ctx d wit p.key.1 := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h.carries

/-! ## The SHRINCS signatures of each path with ECC leaves disabled -/

/-- With ECC leaves disabled, the owner's delayed spend carries the owner's
SHRINCS signature under `local_pq_delayed_key`. -/
theorem Delayed.pq (hdis : rule.eccDisabled = true) (h : Delayed k rule ctx d wit) :
    Carries rule ctx d wit k.localPqDelayed.1 := by
  rcases h.1 with ⟨hen, -⟩ | ⟨-, h⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, a revocation spend carries the remote node's
SHRINCS signature under `remote_pq_revocation_key`. -/
theorem Revocation.pq (hdis : rule.eccDisabled = true) (h : Revocation k rule ctx d wit) :
    Carries rule ctx d wit k.remotePqRevocation.1 := by
  rcases h with ⟨hen, -⟩ | ⟨-, h, -⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, a spend through a two-key leaf carries the
owner's SHRINCS signature under `local_pq_htlc_key`. -/
theorem TwoKey.pqOwner (hdis : rule.eccDisabled = true) (h : TwoKey k rule ctx d wit) :
    Carries rule ctx d wit k.localPqHtlc.1 := by
  rcases h with ⟨hen, -⟩ | ⟨-, h, -⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, a spend through a two-key leaf carries the
remote node's SHRINCS signature under `remote_pq_htlc_key`. -/
theorem TwoKey.pqRemote (hdis : rule.eccDisabled = true) (h : TwoKey k rule ctx d wit) :
    Carries rule ctx d wit k.remotePqHtlc.1 := by
  rcases h with ⟨hen, -⟩ | ⟨-, -, -, h⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, the remote node's success spend carries its
SHRINCS signature under `remote_pq_payment_key`. -/
theorem RemoteSuccess.pq (hdis : rule.eccDisabled = true)
    (h : RemoteSuccess k rule ctx d wit hash) : Carries rule ctx d wit k.remotePqPayment.1 := by
  rcases h.1 with ⟨hen, -⟩ | ⟨-, h⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, the owner's success spend carries the owner's
SHRINCS signature under `local_pq_htlc_key`. -/
theorem OwnerSuccess.pqOwner (hdis : rule.eccDisabled = true)
    (h : OwnerSuccess k rule ctx d wit hash) : Carries rule ctx d wit k.localPqHtlc.1 := by
  rcases h.1 with ⟨hen, -⟩ | ⟨-, h, -⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, the owner's success spend carries the remote
node's SHRINCS signature under `remote_pq_htlc_key`. -/
theorem OwnerSuccess.pqRemote (hdis : rule.eccDisabled = true)
    (h : OwnerSuccess k rule ctx d wit hash) : Carries rule ctx d wit k.remotePqHtlc.1 := by
  rcases h.1 with ⟨hen, -⟩ | ⟨-, -, -, h⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, the remote node's timeout spend carries its
SHRINCS signature under `remote_pq_payment_key`. -/
theorem RemoteTimeout.pq (hdis : rule.eccDisabled = true)
    (h : RemoteTimeout k rule ctx d wit expiry) : Carries rule ctx d wit k.remotePqPayment.1 := by
  rcases h.1 with ⟨hen, -⟩ | ⟨-, h⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, a claim of an offered PTLC carries the remote
node's SHRINCS signature under `remote_pq_payment_key`. The owner has no
SHRINCS key in the claim leaf (rule PT9). -/
theorem Claim.pq (hdis : rule.eccDisabled = true) (h : Claim k rule ctx d wit) :
    Carries rule ctx d wit k.remotePqPayment.1 := by
  rcases h with ⟨hen, -⟩ | ⟨-, h, -⟩
  · simp [hdis] at hen
  · exact h.carries

/-- With ECC leaves disabled, a spend of a `to_remote` tree carries the
SHRINCS signature under the tree's SHRINCS key. -/
theorem Payment.pq (hdis : rule.eccDisabled = true) (h : Payment p rule ctx d wit) :
    Carries rule ctx d wit p.pqKey.1 := by
  rcases h with ⟨hen, -⟩ | ⟨-, h⟩
  · simp [hdis] at hen
  · exact h.carries

/-! ## Each output -/

/-- **The signatures on a spend of `to_local` or a second-level output.**
Every accepted spend carries a signature under the owner's delayed key or under the
revocation key.

Hypotheses: the tree's binding hypothesis and `Active`. It does not say
that only the owner or the holder of the revocation key can spend: for that
a reader adds unforgeability of P-521 Schnorr under the two keys. -/
theorem toLocal_roles (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.toLocalOutput) :
    Carries rule ctx k.toLocalOutput wit k.localDelayed.1 ∨
      Carries rule ctx k.toLocalOutput wit k.revocation.1 :=
  (toLocal_paths hbind hact h).imp Delayed.owner Revocation.revocationKey

/-- **`to_local` and the second-level output with ECC leaves disabled.**
Every accepted spend carries the owner's delayed signature and the owner's
SHRINCS signature under `local_pq_delayed_key`, or the revocation key's
signature and the remote node's SHRINCS signature under
`remote_pq_revocation_key`.

Hypotheses: ECC leaves are disabled, the tree's binding hypothesis and
`Active`. -/
theorem toLocal_roles_disabled (hdis : rule.eccDisabled = true)
    (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.toLocalOutput) :
    (Carries rule ctx k.toLocalOutput wit k.localDelayed.1 ∧
        Carries rule ctx k.toLocalOutput wit k.localPqDelayed.1) ∨
      (Carries rule ctx k.toLocalOutput wit k.revocation.1 ∧
        Carries rule ctx k.toLocalOutput wit k.remotePqRevocation.1) :=
  (toLocal_paths hbind hact h).imp (fun h => ⟨h.owner, h.pq hdis⟩)
    (fun h => ⟨h.revocationKey, h.pq hdis⟩)

/-- **The signature on a spend of `to_remote`.** Every accepted spend carries a signature
under the payment key, which for a commitment's `to_remote` output is the
remote node's `remotepubkey`.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem toRemote_roles (hbind : p.output.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit p.output) : Carries rule ctx p.output wit p.key.1 :=
  (toRemote_paths hbind hact h).key

/-- **`to_remote` with ECC leaves disabled.** Every accepted spend carries
the payment key's signature and the SHRINCS signature under the tree's
SHRINCS key, `remote_pq_payment_key` for a commitment's `to_remote`.

Hypotheses: ECC leaves are disabled, the tree's binding hypothesis and
`Active`. -/
theorem toRemote_roles_disabled (hdis : rule.eccDisabled = true) (hbind : p.output.Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit p.output) :
    Carries rule ctx p.output wit p.key.1 ∧ Carries rule ctx p.output wit p.pqKey.1 :=
  ⟨(toRemote_paths hbind hact h).key, (toRemote_paths hbind hact h).pq hdis⟩

/-- The statement of the role theorems of the four HTLC and PTLC outputs:
the spend carries the remote node's HTLC signature or the revocation key's
signature. -/
abbrev RemoteOrRevocation (k : CommitKeys) (rule : Rule) (ctx : SpendContext) (d : Output)
    (wit : List (List UInt8)) : Prop :=
  Carries rule ctx d wit k.remoteHtlc.1 ∨ Carries rule ctx d wit k.revocation.1

/-- The statement of the hybrid role theorems of the four HTLC and PTLC
outputs: the spend carries the remote node's HTLC signature with a SHRINCS
signature of the remote node, under its per-commitment `remote_pq_htlc_key`
or its fixed `remote_pq_payment_key`; or the revocation key's signature
with the remote node's SHRINCS signature under `remote_pq_revocation_key`. -/
abbrev RemoteOrRevocationPq (k : CommitKeys) (rule : Rule) (ctx : SpendContext) (d : Output)
    (wit : List (List UInt8)) : Prop :=
  (Carries rule ctx d wit k.remoteHtlc.1 ∧
      (Carries rule ctx d wit k.remotePqHtlc.1 ∨ Carries rule ctx d wit k.remotePqPayment.1)) ∨
    (Carries rule ctx d wit k.revocation.1 ∧ Carries rule ctx d wit k.remotePqRevocation.1)

/-- **The signatures on a spend of an offered HTLC output.** Every accepted spend carries a
signature under the remote node's HTLC key or under the revocation key.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem offeredHtlc_roles (hbind : (k.offeredHtlc hash).Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit (k.offeredHtlc hash)) :
    RemoteOrRevocation k rule ctx (k.offeredHtlc hash) wit := by
  rcases offeredHtlc_paths hbind hact h with h | h | h
  · exact .inl h.remote
  · exact .inl h.remote
  · exact .inr h.revocationKey

/-- **An offered HTLC output with ECC leaves disabled.** Every accepted
spend carries a SHRINCS signature of the remote node beside the P-521
signature of `offeredHtlc_roles`.

Hypotheses: ECC leaves are disabled, the tree's binding hypothesis and
`Active`. -/
theorem offeredHtlc_roles_disabled (hdis : rule.eccDisabled = true)
    (hbind : (k.offeredHtlc hash).Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit (k.offeredHtlc hash)) :
    RemoteOrRevocationPq k rule ctx (k.offeredHtlc hash) wit := by
  rcases offeredHtlc_paths hbind hact h with h | h | h
  · exact .inl ⟨h.remote, .inl (h.pqRemote hdis)⟩
  · exact .inl ⟨h.remote, .inr (h.pq hdis)⟩
  · exact .inr ⟨h.revocationKey, h.pq hdis⟩

/-- **The signatures on a spend of a received HTLC output.** Every accepted spend carries a
signature under the remote node's HTLC key or under the revocation key.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem receivedHtlc_roles (hbind : (k.receivedHtlc hash expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedHtlc hash expiry)) :
    RemoteOrRevocation k rule ctx (k.receivedHtlc hash expiry) wit := by
  rcases receivedHtlc_paths hbind hact h with h | h | h
  · exact .inl h.remote
  · exact .inl h.remote
  · exact .inr h.revocationKey

/-- **A received HTLC output with ECC leaves disabled.** Every accepted
spend carries a SHRINCS signature of the remote node beside the P-521
signature of `receivedHtlc_roles`.

Hypotheses: ECC leaves are disabled, the tree's binding hypothesis and
`Active`. -/
theorem receivedHtlc_roles_disabled (hdis : rule.eccDisabled = true)
    (hbind : (k.receivedHtlc hash expiry).Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit (k.receivedHtlc hash expiry)) :
    RemoteOrRevocationPq k rule ctx (k.receivedHtlc hash expiry) wit := by
  rcases receivedHtlc_paths hbind hact h with h | h | h
  · exact .inl ⟨h.remote, .inr (h.pq hdis)⟩
  · exact .inl ⟨h.remote, .inl (h.pqRemote hdis)⟩
  · exact .inr ⟨h.revocationKey, h.pq hdis⟩

/-- **The signatures on a spend of an offered PTLC output.** Every accepted spend carries a
signature under the remote node's HTLC key or under the revocation key.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem offeredPtlc_roles (hbind : k.offeredPtlc.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.offeredPtlc) :
    RemoteOrRevocation k rule ctx k.offeredPtlc wit := by
  rcases offeredPtlc_paths hbind hact h with h | h | h
  · exact .inl h.remote
  · exact .inl h.remote
  · exact .inr h.revocationKey

/-- **An offered PTLC output with ECC leaves disabled.** Every accepted
spend carries a SHRINCS signature of the remote node beside the P-521
signature of `offeredPtlc_roles`.

Hypotheses: ECC leaves are disabled, the tree's binding hypothesis and
`Active`. -/
theorem offeredPtlc_roles_disabled (hdis : rule.eccDisabled = true)
    (hbind : k.offeredPtlc.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.offeredPtlc) :
    RemoteOrRevocationPq k rule ctx k.offeredPtlc wit := by
  rcases offeredPtlc_paths hbind hact h with h | h | h
  · exact .inl ⟨h.remote, .inl (h.pqRemote hdis)⟩
  · exact .inl ⟨h.remote, .inr (h.pq hdis)⟩
  · exact .inr ⟨h.revocationKey, h.pq hdis⟩

/-- **The signatures on a spend of a received PTLC output.** Every accepted spend carries a
signature under the remote node's HTLC key or under the revocation key.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem receivedPtlc_roles (hbind : (k.receivedPtlc expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedPtlc expiry)) :
    RemoteOrRevocation k rule ctx (k.receivedPtlc expiry) wit := by
  rcases receivedPtlc_paths hbind hact h with h | h | h
  · exact .inl h.remote
  · exact .inl h.remote
  · exact .inr h.revocationKey

/-- **A received PTLC output with ECC leaves disabled.** Every accepted
spend carries a SHRINCS signature of the remote node beside the P-521
signature of `receivedPtlc_roles`.

Hypotheses: ECC leaves are disabled, the tree's binding hypothesis and
`Active`. -/
theorem receivedPtlc_roles_disabled (hdis : rule.eccDisabled = true)
    (hbind : (k.receivedPtlc expiry).Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit (k.receivedPtlc expiry)) :
    RemoteOrRevocationPq k rule ctx (k.receivedPtlc expiry) wit := by
  rcases receivedPtlc_paths hbind hact h with h | h | h
  · exact .inl ⟨h.remote, .inr (h.pq hdis)⟩
  · exact .inl ⟨h.remote, .inl (h.pqRemote hdis)⟩
  · exact .inr ⟨h.revocationKey, h.pq hdis⟩

end PqChain.Props
