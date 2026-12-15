import PqChain.Props.Roles

/-!
  # Who else can take an output, under named no-forgery hypotheses

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. Nothing here proves that a signature cannot be
  forged. Every theorem takes that as a named hypothesis, and this page
  says which machine-checked bound speaks to it.

  `PqChain.Know.Who` says the right party has a step for each output.
  `PqChain.Props.Roles` says whose signatures every accepted spend
  carries. This module joins the second to a hypothesis about forgery and
  concludes who can have made the spend: **every accepted spend of an
  output is on a signature hash that the holder of one of the output's
  keys signed.**

  ## The hypotheses

  `NoForgeryP521 rule key signed` says that every signature the rule's
  P-521 verification accepts under `key` is on a message in `signed`, the
  messages the key's holder signed. `NoForgeryShrincs` says the same of
  SHRINCS. Neither is assumed anywhere in the package; each theorem below
  states it for the keys it needs.

  As a statement about every signature it is false for any real scheme: a
  forger that guesses the secret key wins. What is true, and machine
  checked in `docs/formal/vcvio`, is a bound on the probability that an
  adversary produces a counterexample within the channel's own spends:

  * `PqVcv.Channel.channel_ecc` (random oracle model): an adversary who is
    given the holder's P-521 public key and a signing oracle for it, and
    chooses every other key, tree and transaction, outputs an accepted
    spend through a leaf that needs the holder's key, on a signature hash
    the oracle never signed, with probability at most the EUF-CMA
    advantage of a named forger against libp521's Schnorr scheme plus the
    probability that a named finder outputs a SHA-256 collision; the same
    theorem turns the forger into a discrete-logarithm solver on P-521.
  * `PqVcv.Channel.channel_pq` (random oracle model, no discrete
    logarithm): the same game against the SHRINCS stateless path, with the
    bound `securityBound` of the SLH-DSA parameters plus the collision
    term. Forgeries on the stateful path are not counted by that theorem.
  * `PqVcv.Channel.channel_reduction`: the scheme-generic form of both.

  The VCVio workspace runs on a newer Lean than this package and cannot
  import it, so the tie is by hand: the game's `Rule` restates the shape
  of `LeanScript.Pq.Output.leafEnv_sigOk_iff`, and a spend that carries
  the holder's signature and falsifies `SignedSpend` below, for the
  holder's signing oracle's messages, is a win of the game. What carries
  over is the reading: the hypotheses of this page fail, for an adversary
  of the game, with at most those probabilities. The game's own limits,
  among them the typed P-521 challenge oracle in place of byte-level
  SHA-256 and the hash-type byte embedded by hand, are listed in
  `docs/formal/vcvio/README.md` under what is not covered.

  ## What is here

  | Name | What it says |
  |---|---|
  | `SignedSpend` | the holder signed the spend: for some leaf and hash type, the spend's message is in `signed` |
  | `carries_signed`, `carries_signedPq` | a spend that carries a signature under a key was signed by the key's holder, under `NoForgeryP521` or `NoForgeryShrincs` |
  | `toLocal_taken`, `toLocal_taken_pq` | a spend of `to_local` or a second-level output was signed by the owner's delayed key or the revocation key; with ECC leaves disabled, by the owner's or the remote node's SHRINCS key |
  | `toRemote_taken`, `toRemote_taken_pq` | a spend of `to_remote` was signed by the remote node's payment key, P-521 or SHRINCS |
  | `entry_taken`, `entry_taken_pq` | a spend of an HTLC or PTLC output was signed by the remote node's HTLC key or the revocation key; with ECC leaves disabled, by one of the remote node's SHRINCS keys |

  The owner's own paths out of an HTLC or PTLC output, the second-level
  transactions, are signed by the remote node's HTLC key too, in
  `commitment_signed`; so "signed by the remote node" there includes the
  signatures the remote node gave the owner. Which spends a node's
  signing makes possible is the protocol's choice and is not modelled:
  `signed` is a parameter.
-/

namespace PqChain.Know

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script
  PqChain.Props

variable {rule : Rule} {flags : Flags} {ctx : SpendContext} {d : Output}
  {wit : List (List UInt8)} {key : List UInt8} {signed : List UInt8 → Prop}

/-- **No P-521 forgery under a key, outside the messages its holder
signed.** A named hypothesis. Its failure, within the channel's spends, is
what `PqVcv.Channel.channel_ecc` bounds. -/
def NoForgeryP521 (rule : Rule) (key : List UInt8) (signed : List UInt8 → Prop) : Prop :=
  ∀ msg sig, rule.schemes.verifyP521 key msg sig = true → signed msg

/-- **No SHRINCS forgery under a key, outside the messages its holder
signed.** A named hypothesis. Its failure on the stateless path, within the
channel's spends, is what `PqVcv.Channel.channel_pq` bounds. -/
def NoForgeryShrincs (rule : Rule) (key : List UInt8) (signed : List UInt8 → Prop) : Prop :=
  ∀ msg sig, rule.schemes.verifyShrincs key msg sig = true → signed msg

/-- **The holder signed the spend**: the spend's message, for some leaf and
hash type, is one it signed. The message commits to the spending
transaction, so this says the holder signed that transaction. -/
def SignedSpend (rule : Rule) (ctx : SpendContext) (signed : List UInt8 → Prop) : Prop :=
  ∃ l hashType m, leafMessage rule ctx l hashType = some m ∧ signed m.bytes

/-- A spend that carries a P-521 signature under a key was signed by the
key's holder, if nobody forges under the key. -/
theorem carries_signed (h : Carries rule ctx d wit key) (hkey : key.length = 66)
    (hf : NoForgeryP521 rule key signed) : SignedSpend rule ctx signed := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨item, -, hashType, body, m, -, hm, hv⟩ := hl.p521 hkey
  exact ⟨l, hashType, m, hm, hf _ _ hv⟩

/-- A spend that carries a SHRINCS signature under a key was signed by the
key's holder, if nobody forges under the key. -/
theorem carries_signedPq (h : Carries rule ctx d wit key) (hkey : key.length = 48)
    (hf : NoForgeryShrincs rule key signed) : SignedSpend rule ctx signed := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨-, item, -, hashType, body, m, -, hm, hv⟩ := hl.shrincs hkey
  exact ⟨l, hashType, m, hm, hf _ _ hv⟩

variable {k : CommitKeys} {p : PaymentKeys}

/-- **`to_local` and second-level outputs.** Every accepted spend was
signed by the owner's delayed key or by the revocation key, if neither is
forged. -/
theorem toLocal_taken {owner revoker : List UInt8 → Prop}
    (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.toLocalOutput)
    (ho : NoForgeryP521 rule k.localDelayed.1 owner)
    (hr : NoForgeryP521 rule k.revocation.1 revoker) :
    SignedSpend rule ctx owner ∨ SignedSpend rule ctx revoker :=
  (toLocal_roles hbind hact h).imp (carries_signed · k.localDelayed.2 ho)
    (carries_signed · k.revocation.2 hr)

/-- **`to_local` and second-level outputs with ECC leaves disabled.** Every
accepted spend was signed by the owner's SHRINCS delayed key or by the
remote node's SHRINCS revocation key, if neither is forged. Nothing is
assumed of P-521. -/
theorem toLocal_taken_pq {owner remote : List UInt8 → Prop} (hdis : rule.eccDisabled = true)
    (hbind : k.toLocalOutput.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit k.toLocalOutput)
    (ho : NoForgeryShrincs rule k.localPqDelayed.1 owner)
    (hr : NoForgeryShrincs rule k.remotePqRevocation.1 remote) :
    SignedSpend rule ctx owner ∨ SignedSpend rule ctx remote :=
  (toLocal_roles_disabled hdis hbind hact h).imp (carries_signedPq ·.2 k.localPqDelayed.2 ho)
    (carries_signedPq ·.2 k.remotePqRevocation.2 hr)

/-- **`to_remote`.** Every accepted spend was signed by the payment key, if
it is not forged. -/
theorem toRemote_taken {remote : List UInt8 → Prop} (hbind : p.output.Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit p.output)
    (hr : NoForgeryP521 rule p.key.1 remote) : SignedSpend rule ctx remote :=
  carries_signed (toRemote_roles hbind hact h) p.key.2 hr

/-- **`to_remote` with ECC leaves disabled.** Every accepted spend was
signed by the SHRINCS payment key, if it is not forged. -/
theorem toRemote_taken_pq {remote : List UInt8 → Prop} (hdis : rule.eccDisabled = true)
    (hbind : p.output.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit p.output) (hr : NoForgeryShrincs rule p.pqKey.1 remote) :
    SignedSpend rule ctx remote :=
  carries_signedPq (toRemote_roles_disabled hdis hbind hact h).2 p.pqKey.2 hr

/-- **HTLC and PTLC outputs.** A spend that carries the remote node's HTLC
signature or the revocation key's, as every accepted spend of the four
trees does (`offeredHtlc_roles` and the three like it), was signed by the
remote node's HTLC key or by the revocation key, if neither is forged. -/
theorem entry_taken {remote revoker : List UInt8 → Prop}
    (h : RemoteOrRevocation k rule ctx d wit)
    (hr : NoForgeryP521 rule k.remoteHtlc.1 remote)
    (hv : NoForgeryP521 rule k.revocation.1 revoker) :
    SignedSpend rule ctx remote ∨ SignedSpend rule ctx revoker :=
  h.imp (carries_signed · k.remoteHtlc.2 hr) (carries_signed · k.revocation.2 hv)

/-- **HTLC and PTLC outputs with ECC leaves disabled.** A spend that
carries the signatures of `offeredHtlc_roles_disabled` and the three like
it was signed by one of the remote node's three SHRINCS keys, if none is
forged. Nothing is assumed of P-521. -/
theorem entry_taken_pq {htlc payment revocation : List UInt8 → Prop}
    (h : RemoteOrRevocationPq k rule ctx d wit)
    (hh : NoForgeryShrincs rule k.remotePqHtlc.1 htlc)
    (hp : NoForgeryShrincs rule k.remotePqPayment.1 payment)
    (hv : NoForgeryShrincs rule k.remotePqRevocation.1 revocation) :
    SignedSpend rule ctx htlc ∨ SignedSpend rule ctx payment ∨ SignedSpend rule ctx revocation := by
  rcases h with ⟨-, h | h⟩ | ⟨-, h⟩
  · exact .inl (carries_signedPq h k.remotePqHtlc.2 hh)
  · exact .inr (.inl (carries_signedPq h k.remotePqPayment.2 hp))
  · exact .inr (.inr (carries_signedPq h k.remotePqRevocation.2 hv))

end PqChain.Know
