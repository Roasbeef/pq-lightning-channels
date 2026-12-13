import PqChain.Props.Roles

/-!
  # The owner's delay

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The owner of a commitment takes `to_local`, and the output of each of its
  second-level transactions, only through a delay leaf, and a delay leaf
  runs `<to_self_delay> OP_CHECKSEQUENCEVERIFY`. This module states what
  that check is on the spending transaction.

  * `toLocal_delay`: every accepted spend of `to_local` either carries the
    revocation key's signature or satisfies the relative lock
    `to_self_delay`.
  * `secondLevel_delay`: the same for the output of an HTLC-timeout,
    HTLC-success, PTLC-timeout or PTLC-success transaction.
  * `toLocal_delay_blocks`: for a delay below `2 ^ 16`, the form
    `to_self_delay` takes, the lock is: the transaction's version is at
    least 2, the input's sequence has the disable bit clear and the type
    flag clear, and its low 16 bits are at least the delay.

  `SequenceMet` is `OP_CHECKSEQUENCEVERIFY`'s comparison of the script's
  operand with the spending transaction (BIP112). It is not the consensus
  rule that keeps a transaction whose input has such a sequence out of a
  block until the spent output has that many confirmations (BIP68). So
  what a reader must add, to read the theorem as "the owner cannot take the
  output until `to_self_delay` blocks after the commitment confirms, and a
  revocation spend can take it first": BIP68 as the chain enforces it,
  which btclean models under `BtcLean.Consensus` and this package does not
  connect to; unforgeability of the revocation key's signature, since a
  spend that carries one satisfies no lock; and that the remote node sees
  the commitment and broadcasts within the delay.
-/

namespace PqChain.Props

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

variable {k : CommitKeys} {rule : Rule} {flags : Flags} {ctx : SpendContext} {d : Output}
  {wit : List (List UInt8)}

/-- The owner's delayed spend satisfies the relative lock. -/
theorem Delayed.sequenceMet (h : Delayed k rule ctx d wit) : SequenceMet ctx k.toSelfDelay.1 :=
  h.2.2

/-- A revocation spend carries the revocation key's signature, so a spend
that carries none is not a revocation spend. -/
theorem not_revocation_of_not_carries (h : ¬ Carries rule ctx d wit k.revocation.1) :
    ¬ Revocation k rule ctx d wit :=
  fun hr => h hr.revocationKey

/-- **The delay of `to_local`.** Every accepted spend of `to_local` that
does not carry the revocation key's signature carries the owner's delayed
key's signature, and the spending transaction satisfies the relative lock
`to_self_delay`, which is not zero.

Hypotheses: the tree's binding hypothesis and `Active`. The statement is
about the spending transaction's version and the input's sequence. It does
not say when that transaction can confirm. -/
theorem toLocal_delay (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.toLocalOutput)
    (hrev : ¬ Carries rule ctx k.toLocalOutput wit k.revocation.1) :
    Carries rule ctx k.toLocalOutput wit k.localDelayed.1 ∧ k.toSelfDelay.1 ≠ 0 ∧
      SequenceMet ctx k.toSelfDelay.1 := by
  rcases toLocal_paths hbind hact h with h | h
  · exact ⟨h.owner, h.2.1, h.sequenceMet⟩
  · exact absurd h (not_revocation_of_not_carries hrev)

/-- **The delay of a second-level output.** The output of an HTLC-timeout,
HTLC-success, PTLC-timeout or PTLC-success transaction is the `to_local`
tree (HT5, PT11), so `toLocal_delay` holds for it. -/
theorem secondLevel_delay (hbind : k.secondLevel.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.secondLevel)
    (hrev : ¬ Carries rule ctx k.secondLevel wit k.revocation.1) :
    Carries rule ctx k.secondLevel wit k.localDelayed.1 ∧ k.toSelfDelay.1 ≠ 0 ∧
      SequenceMet ctx k.toSelfDelay.1 :=
  toLocal_delay hbind hact h hrev

/-- **The delay in blocks.** For a `to_self_delay` below `2 ^ 16`, every
accepted spend of `to_local` that does not carry the revocation key's
signature is by a transaction of version at least 2 whose input has the
disable bit of its sequence clear, the type flag clear, and the low bits at
least `to_self_delay`.

Hypotheses: the tree's binding hypothesis, `Active`, and the bound on the
delay. -/
theorem toLocal_delay_blocks (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (hdelay : k.toSelfDelay.1 < 2 ^ 16) (h : Accepts rule flags ctx wit k.toLocalOutput)
    (hrev : ¬ Carries rule ctx k.toLocalOutput wit k.revocation.1) :
    ∃ input, ctx.input = some input ∧ 2 ≤ ctx.tx.body.version ∧
      input.sequence.toNat.testBit 31 = false ∧
      input.sequence.toNat &&& 0x40ffff < 0x400000 ∧
      k.toSelfDelay.1 ≤ input.sequence.toNat &&& 0x40ffff :=
  (toLocal_delay hbind hact h hrev).2.2.blocks hdelay

end PqChain.Props
