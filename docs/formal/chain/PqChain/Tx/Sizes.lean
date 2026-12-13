import PqChain.Script.Sizes
import PqChain.Tx.Channel

/-!
  # Transaction sizes

  **The base layer is a proposal with no BIP text.**

  Appendix A, section 3, adds up whole transactions in virtual bytes: 10
  bytes of version, counts and lock time, 41 bytes for each input, the
  outputs, 2 witness bytes of marker and flag, and the witnesses. `txVsize`
  restates that method. `Spec` evaluates it on the witness sizes the
  appendix assumes and reproduces every figure of the appendix's two
  tables by `#guard`. `Model` evaluates it on the sizes of the model's
  signature items (`PqChain.Script.Model`), and `PqChain.Tx.Tests` checks
  that the transactions the builders of `PqChain.Tx.Channel` return, with
  signatures of those sizes, have exactly the `Model` sizes under
  btclean's serialization.

  The two differ only where a transaction carries a SHRINCS signature,
  whose item is one byte longer in the model. No transaction of these
  tables carries a P-521 signature with a hash type.
-/

namespace PqChain.Tx

open PqChain.Script

/-- **The method of appendix A, section 3.** The virtual size of a
transaction from the sizes of its inputs' witnesses and of its outputs. -/
def txVsize (witnesses outputs : List Nat) : Nat :=
  (4 * (10 + 41 * witnesses.length + outputs.sum) + 2 + witnesses.sum + 3) / 4

/-- The size of an output of the new type: a value, a length and a 34-byte
script. -/
def outSize : Nat := 43

/-- The size of the anchor output. -/
def anchorSize : Nat := 13

/-- The witness of an anchor input: an empty stack, one byte. -/
def anchorWitness : Nat := 1

/-- The transactions of the size tables, from the witness sizes of a funding
spend, a wallet or `to_remote` spend and a `to_local` delay spend. -/
structure Table where
  /-- Funding: two wallet inputs, the funding output and change. -/
  funding : Nat
  /-- Cooperative close: the funding input and two outputs. -/
  close : Nat
  /-- Commitment with no HTLCs: `to_local`, `to_remote` and the anchor. -/
  commitment : Nat
  /-- Fee-paying child: the anchor, one wallet input and one output. -/
  child : Nat
  /-- `to_local` sweep after the delay. -/
  toLocalSweep : Nat
  /-- `to_remote` sweep. -/
  toRemoteSweep : Nat
  deriving DecidableEq, Repr

/-- The table for given witness sizes. -/
def table (fundingWitness walletWitness delayWitness : Nat) : Table where
  funding := txVsize [walletWitness, walletWitness] [outSize, outSize]
  close := txVsize [fundingWitness] [outSize, outSize]
  commitment := txVsize [fundingWitness] [outSize, outSize, anchorSize]
  child := txVsize [anchorWitness, walletWitness] [outSize]
  toLocalSweep := txVsize [delayWitness] [outSize]
  toRemoteSweep := txVsize [walletWitness] [outSize]

/-- Open, then cooperative close. -/
def Table.openClose (t : Table) : Nat := t.funding + t.close

/-- Force close alone: the commitment, the child and both sweeps. -/
def Table.force (t : Table) : Nat := t.commitment + t.child + t.toLocalSweep + t.toRemoteSweep

/-- Open, then force close. -/
def Table.openForce (t : Table) : Nat := t.funding + t.force

/-! ## Appendix A, section 3, as it counts -/

namespace Spec

open Size

/-- Every spend through an ECC leaf. -/
def ecc : Table := table (fundingEcc p521Sig) (toRemoteEcc p521Sig) (delayEcc p521Sig)

/-- Every spend through a hybrid leaf with stateful signatures. -/
def stateful : Table :=
  table (fundingHybrid shrincsFunding shrincsFunding p521Sig)
    (toRemoteHybrid shrincsFixed p521Sig) (delayHybrid shrincsFixed p521Sig)

/-- Every spend through a hybrid leaf with stateless signatures. -/
def stateless : Table :=
  table (fundingHybrid shrincsStateless shrincsStateless p521Sig)
    (toRemoteHybrid shrincsStateless p521Sig) (delayHybrid shrincsStateless p521Sig)

#guard ecc == ⟨297, 197, 210, 195, 163, 154⟩
#guard stateful == ⟨598, 651, 664, 346, 313, 304⟩
#guard stateless == ⟨3212, 3112, 3125, 1653, 1621, 1612⟩

#guard ecc.openClose == 494 && stateful.openClose == 1249 && stateless.openClose == 6324
#guard ecc.openForce == 1019 && stateful.openForce == 2225 && stateless.openForce == 11223
#guard ecc.force == 722 && stateful.force == 1627 && stateless.force == 8011

-- A cooperative close in which one node signs statelessly.
#guard txVsize [fundingHybrid shrincsStateless shrincsFunding p521Sig] [outSize, outSize] == 1881

end Spec

/-! ## The same transactions with the model's signature items -/

namespace Model

open Size PqChain.Script.Model

/-- Every spend through an ECC leaf. No item differs from the appendix's. -/
def ecc : Table := Spec.ecc

/-- Every spend through a hybrid leaf with stateful signatures. -/
def stateful : Table :=
  table (fundingHybrid (item shrincsFunding) (item shrincsFunding) p521Sig)
    (toRemoteHybrid (item shrincsFixed) p521Sig) (delayHybrid (item shrincsFixed) p521Sig)

/-- Every spend through a hybrid leaf with stateless signatures. -/
def stateless : Table :=
  table (fundingHybrid (item shrincsStateless) (item shrincsStateless) p521Sig)
    (toRemoteHybrid (item shrincsStateless) p521Sig)
    (delayHybrid (item shrincsStateless) p521Sig)

/-- A cooperative close in which one node signs statelessly. -/
def mixedClose : Nat :=
  txVsize [fundingHybrid (item shrincsStateless) (item shrincsFunding) p521Sig]
    [outSize, outSize]

-- The appendix has 598, 651, 664, 346, 313 and 304.
#guard stateful == ⟨598, 651, 664, 346, 314, 305⟩
-- The appendix has 3,212, 3,112, 3,125, 1,653, 1,621 and 1,612.
#guard stateless == ⟨3213, 3113, 3126, 1653, 1621, 1612⟩
-- The appendix has 1,249, 2,225 and 1,627.
#guard stateful.openClose == 1249 && stateful.openForce == 2227 && stateful.force == 1629
-- The appendix has 6,324, 11,223 and 8,011.
#guard stateless.openClose == 6326 && stateless.openForce == 11225 && stateless.force == 8012
-- The appendix has 1,881.
#guard mixedClose == 1882

end Model

end PqChain.Tx
