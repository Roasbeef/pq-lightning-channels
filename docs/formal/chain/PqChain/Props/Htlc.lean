import PqChain.Props.Revocation

/-!
  # HTLC outputs: the preimage and the expiry

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  An HTLC output is taken one of three ways (`offeredHtlc_paths`,
  `receivedHtlc_paths`): with the preimage of its payment hash, after its
  expiry, or by revocation. A node that forwards a payment relies on two
  facts about the first two, and this module proves both from the spend
  theorems.

  ## (a) A success spend shows the preimage

  * `offeredHtlc_preimage`: an accepted spend of an offered HTLC output
    that carries neither the owner's HTLC signature nor the revocation
    key's signature has a 32-byte preimage of the payment hash among the
    items of its witness. The owner offered the HTLC, so it reads the
    preimage from the chain and claims the incoming HTLC with it.
  * `receivedHtlc_preimage`: an accepted spend of a received HTLC output
    that is not the remote node's timeout spend and does not carry the
    revocation key's signature has such a preimage in its witness. Here
    the owner claims, by the HTLC-success transaction, and the remote
    node, which offered the HTLC, reads the preimage.
    `receivedHtlc_preimage_before_expiry` is the same for a spend by a
    transaction that does not satisfy the lock `cltv_expiry`.

  The witness of a confirmed transaction is public, so "is in the witness"
  is "whoever sees the spend learns it". Nothing here says the spend will
  be seen in time.

  ## (b) The timeout path satisfies the lock `cltv_expiry`

  * `receivedHtlc_expiry`, `receivedPtlc_expiry`: an accepted spend of a
    received HTLC or PTLC output that carries neither the owner's HTLC
    signature nor the revocation key's is by a transaction whose lock time
    is at least `cltv_expiry`, of the same kind, on an input whose sequence
    is not final. The script checks this with `OP_CHECKLOCKTIMEVERIFY`.
  * The timeout path of an *offered* HTLC or PTLC is a two-key leaf with no
    lock in the script (HT1). The protocol's argument for it is that the
    remote node signs only the HTLC-timeout transaction, whose lock time
    is `cltv_expiry` (HT4), and that the signature fixes that field. `offeredHtlc_timeout_signed` gives the first half: the spend
    carries the remote node's signature on the spending transaction's
    message. `PqChain.Props.Sighash` gives the second:
    `TwoKey.lockTime_of_presigned` concludes that the spending transaction
    has the lock time of the transaction the remote node signed, under the
    hypothesis that the witness items that verify under
    `remote_htlcpubkey` are the signatures made in advance (`OnlySigned`)
    and two hash hypotheses, all stated there.

  `LockTimeMet` is `OP_CHECKLOCKTIMEVERIFY`'s comparison of the script's
  operand with the spending transaction (BIP65). That a transaction with
  lock time `n` and a non-final input cannot be in a block before height
  `n` is the consensus rule for lock times, which this package does not
  connect to. A reader adds it, and unforgeability under the keys named,
  to read these as "the output cannot be taken back before the expiry".
-/

namespace PqChain.Props

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

variable {k : CommitKeys} {hash : Digest} {expiry : LockTime} {rule : Rule} {flags : Flags}
  {ctx : SpendContext} {d : Output} {wit : List (List UInt8)}

/-! ## (a) The preimage -/

/-- The remote node's success spend has the preimage in its witness. -/
theorem RemoteSuccess.reveals (h : RemoteSuccess k rule ctx d wit hash) :
    RevealsPreimage32 wit hash.1 :=
  h.2

/-- The owner's success spend has the preimage in its witness. -/
theorem OwnerSuccess.reveals (h : OwnerSuccess k rule ctx d wit hash) :
    RevealsPreimage32 wit hash.1 :=
  h.2

/-- **An offered HTLC taken without the owner shows the preimage.** An
accepted spend of an offered HTLC output that carries neither the owner's
HTLC signature nor the revocation key's signature has a 32-byte SHA-256
preimage of the payment hash among the items of its witness, and carries
the remote node's HTLC signature.

Hypotheses: the tree's binding hypothesis and `Active`. To read the two
premises as "the owner did not sign and the commitment is not revoked" a
reader adds unforgeability under `local_htlcpubkey` and what
`PqChain.Props.Revocation` lists for the revocation key. -/
theorem offeredHtlc_preimage (hbind : (k.offeredHtlc hash).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.offeredHtlc hash))
    (howner : ¬ Carries rule ctx (k.offeredHtlc hash) wit k.localHtlc.1)
    (hrev : ¬ Carries rule ctx (k.offeredHtlc hash) wit k.revocation.1) :
    RevealsPreimage32 wit hash.1 ∧ Carries rule ctx (k.offeredHtlc hash) wit k.remoteHtlc.1 := by
  rcases offeredHtlc_paths hbind hact h with h | h | h
  · exact absurd h.owner howner
  · exact ⟨h.reveals, h.remote⟩
  · exact absurd h.revocationKey hrev

/-- **A received HTLC taken by the owner shows the preimage.** An accepted
spend of a received HTLC output that is not the remote node's timeout spend
and does not carry the revocation key's signature has a 32-byte SHA-256
preimage of the payment hash among the items of its witness, and carries
both nodes' HTLC signatures.

Hypotheses: the tree's binding hypothesis and `Active`. The premise is "not
the timeout spend" and not "carries the owner's signature", because
nothing in a tree says that the owner's HTLC key and the remote node's
differ. -/
theorem receivedHtlc_preimage (hbind : (k.receivedHtlc hash expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedHtlc hash expiry))
    (hpath : ¬ RemoteTimeout k rule ctx (k.receivedHtlc hash expiry) wit expiry)
    (hrev : ¬ Carries rule ctx (k.receivedHtlc hash expiry) wit k.revocation.1) :
    RevealsPreimage32 wit hash.1 ∧
      Carries rule ctx (k.receivedHtlc hash expiry) wit k.localHtlc.1 ∧
      Carries rule ctx (k.receivedHtlc hash expiry) wit k.remoteHtlc.1 := by
  rcases receivedHtlc_paths hbind hact h with h | h | h
  · exact absurd h hpath
  · exact ⟨h.reveals, h.owner, h.remote⟩
  · exact absurd h.revocationKey hrev

/-- **A spend of a received HTLC that does not satisfy the lock
`cltv_expiry` has the preimage in its witness.** An
accepted spend of a received HTLC output by a transaction that does not
satisfy the absolute lock `cltv_expiry`, and that does not carry the
revocation key's signature, has a 32-byte SHA-256 preimage of the payment
hash among the items of its witness and carries both nodes' HTLC
signatures.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem receivedHtlc_preimage_before_expiry (hbind : (k.receivedHtlc hash expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedHtlc hash expiry))
    (hlock : ¬ LockTimeMet ctx expiry.1)
    (hrev : ¬ Carries rule ctx (k.receivedHtlc hash expiry) wit k.revocation.1) :
    RevealsPreimage32 wit hash.1 ∧
      Carries rule ctx (k.receivedHtlc hash expiry) wit k.localHtlc.1 ∧
      Carries rule ctx (k.receivedHtlc hash expiry) wit k.remoteHtlc.1 :=
  receivedHtlc_preimage hbind hact h (fun ht => hlock ht.2.2) hrev

/-! ## (b) The expiry -/

/-- The remote node's timeout spend satisfies the absolute lock. -/
theorem RemoteTimeout.lockTimeMet (h : RemoteTimeout k rule ctx d wit expiry) :
    LockTimeMet ctx expiry.1 :=
  h.2.2

/-- **The timeout of a received HTLC satisfies the lock `cltv_expiry`.** An accepted
spend of a received HTLC output that carries neither the owner's HTLC
signature nor the revocation key's signature is by a transaction that
satisfies the absolute lock `cltv_expiry`, which is not zero, and carries
the remote node's HTLC signature.

Hypotheses: the tree's binding hypothesis and `Active`. The statement is
about the spending transaction's lock time and the input's sequence. It
does not say when that transaction can confirm. -/
theorem receivedHtlc_expiry (hbind : (k.receivedHtlc hash expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedHtlc hash expiry))
    (howner : ¬ Carries rule ctx (k.receivedHtlc hash expiry) wit k.localHtlc.1)
    (hrev : ¬ Carries rule ctx (k.receivedHtlc hash expiry) wit k.revocation.1) :
    expiry.1 ≠ 0 ∧ LockTimeMet ctx expiry.1 ∧
      Carries rule ctx (k.receivedHtlc hash expiry) wit k.remoteHtlc.1 := by
  rcases receivedHtlc_paths hbind hact h with h | h | h
  · exact ⟨h.2.1, h.lockTimeMet, h.remote⟩
  · exact absurd h.owner howner
  · exact absurd h.revocationKey hrev

/-- **The timeout of a received PTLC satisfies the lock `cltv_expiry`.** An accepted
spend of a received PTLC output that carries neither the owner's HTLC
signature nor the revocation key's signature is by a transaction that
satisfies the absolute lock `cltv_expiry`, which is not zero, and carries
the remote node's HTLC signature.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem receivedPtlc_expiry (hbind : (k.receivedPtlc expiry).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.receivedPtlc expiry))
    (howner : ¬ Carries rule ctx (k.receivedPtlc expiry) wit k.localHtlc.1)
    (hrev : ¬ Carries rule ctx (k.receivedPtlc expiry) wit k.revocation.1) :
    expiry.1 ≠ 0 ∧ LockTimeMet ctx expiry.1 ∧
      Carries rule ctx (k.receivedPtlc expiry) wit k.remoteHtlc.1 := by
  rcases receivedPtlc_paths hbind hact h with h | h | h
  · exact ⟨h.2.1, h.lockTimeMet, h.remote⟩
  · exact absurd h.owner howner
  · exact absurd h.revocationKey hrev

/-- **The timeout of an offered HTLC needs the remote node's signature on
the spending transaction.** An accepted spend of an offered HTLC output
that shows no 32-byte preimage of the payment hash and does not carry the
revocation key's signature is through a two-key leaf: some item of the
witness is a P-521 signature item that verifies under `remote_htlcpubkey`
on the message of the spending transaction for that leaf, and another
verifies under `local_htlcpubkey`.

Hypotheses: the tree's binding hypothesis and `Active`. The script holds no
lock: the expiry of this path is the lock time of the one transaction the
remote node signs (HT4). -/
theorem offeredHtlc_timeout_signed (hbind : (k.offeredHtlc hash).Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit (k.offeredHtlc hash))
    (hpre : ¬ RevealsPreimage32 wit hash.1)
    (hrev : ¬ Carries rule ctx (k.offeredHtlc hash) wit k.revocation.1) :
    TwoKey k rule ctx (k.offeredHtlc hash) wit ∧
      ∃ l, (l = k.timeoutEcc ∨ l = k.timeoutHybrid) ∧
        (∃ item ∈ wit, VerifiesP521 rule ctx l item k.remoteHtlc.1) ∧
        ∃ item ∈ wit, VerifiesP521 rule ctx l item k.localHtlc.1 := by
  rcases offeredHtlc_paths hbind hact h with h | h | h
  · refine ⟨h, ?_⟩
    rcases h with ⟨-, hl, hr⟩ | ⟨hl, -, hr, -⟩
    · exact ⟨_, .inl rfl, hr.p521 k.remoteHtlc.2, hl.p521 k.localHtlc.2⟩
    · exact ⟨_, .inr rfl, hr.p521 k.remoteHtlc.2, hl.p521 k.localHtlc.2⟩
  · exact absurd h.reveals hpre
  · exact absurd h.revocationKey hrev

end PqChain.Props
