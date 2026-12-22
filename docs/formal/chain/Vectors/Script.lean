import Vectors.Common
import PqChain.Ecc.MuSig
import PqChain.Tx.Tests
/-!
  # Script and tree vectors

  For a set of keys, every output tree of `PqChain.Script.Core`: each leaf's
  kind, script, `TapLeaf` hash and control proof, in the tree's leaf order,
  then the tree's Merkle root and output script. The keys are the toy
  channel's of `PqChain.Tx.Tests` and keys drawn from a seed, with lock
  values that cover each push form of a script number.
-/

namespace Vectors.Script

open Lean BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx Vectors

/-! ## Values from bytes -/

/-- `n` bytes as `Bytes n`, padded or cut to length. -/
def fit (n : Nat) (bs : List UInt8) : Bytes n :=
  ⟨(bs ++ List.replicate n 0).take n, by simp⟩

/-- A lock value, reduced below `2 ^ 31`. -/
def lock (n : Nat) : LockValue := ⟨n % 2 ^ 31, Nat.mod_lt _ (by decide)⟩

/-- A second rule, with other versions, so that the leaf versions and the
witness version are read from the rule and not fixed. -/
def rule2 : Rule where
  schemes := Tests.schemes
  witnessVersion := 16
  eccLeafVersion := 0xd0
  pqcLeafVersion := 0x52
  eccDisabled := false
  two_le_witnessVersion := by decide
  witnessVersion_le := by decide
  leafVersion_ne := by decide

/-! ## JSON -/

/-- A rule's versions. -/
def ruleJson (r : Rule) : Json :=
  Json.mkObj [("witnessVersion", jnat r.witnessVersion),
    ("eccLeafVersion", jnat r.eccLeafVersion.toNat),
    ("pqcLeafVersion", jnat r.pqcLeafVersion.toNat)]

/-- A leaf kind's name. -/
def kindName : LeafKind → String
  | .ecc => "ecc"
  | .pqc => "pqc"

/-- A tree: its leaves with their hashes and proofs, its root and its
output script. -/
def treeJson (r : Rule) (d : Output) : Json :=
  let leaves := (d.proofs r).map fun (l, proof) =>
    Json.mkObj [("kind", Json.str (kindName l.kind)), ("script", jhex l.script),
      ("leafHash", jhex (tapleafHash (r.leafVersion l.kind) l.script).bytes),
      ("proof", jhex proof)]
  Json.mkObj [("leaves", Json.arr leaves.toArray), ("root", jhex (d.root r)),
    ("scriptPubKey", jhex (d.scriptPubKey r))]

/-- The keys of a commitment. -/
def commitJson (k : CommitKeys) : Json :=
  Json.mkObj [("localDelayed", jhex k.localDelayed.1), ("revocation", jhex k.revocation.1),
    ("remotePayment", jhex k.remotePayment.1), ("localHtlc", jhex k.localHtlc.1),
    ("remoteHtlc", jhex k.remoteHtlc.1), ("localPqDelayed", jhex k.localPqDelayed.1),
    ("remotePqRevocation", jhex k.remotePqRevocation.1),
    ("remotePqPayment", jhex k.remotePqPayment.1), ("localPqHtlc", jhex k.localPqHtlc.1),
    ("remotePqHtlc", jhex k.remotePqHtlc.1),
    ("perCommitmentHash", jhex k.perCommitmentHash.1),
    ("toSelfDelay", jnat k.toSelfDelay.val)]

/-- The funding keys. -/
def fundingJson (f : FundingKeys) : Json :=
  Json.mkObj [("pAgg", jhex f.pAgg.1), ("pq1", jhex f.pq1.1), ("pq2", jhex f.pq2.1)]

/-- Payment keys. -/
def paymentJson (p : PaymentKeys) : Json :=
  Json.mkObj [("key", jhex p.key.1), ("pqKey", jhex p.pqKey.1)]

/-- One case: a rule, keys, a payment hash and an expiry, and every tree. -/
def caseJson (name : String) (r : Rule) (f : FundingKeys) (p : PaymentKeys) (k : CommitKeys)
    (hash : Hash256) (expiry : LockValue) : Json :=
  Json.mkObj [("name", Json.str name), ("rule", ruleJson r), ("funding", fundingJson f),
    ("payment", paymentJson p), ("commit", commitJson k), ("paymentHash", jhex hash.1),
    ("expiry", jnat expiry.val),
    ("trees", Json.mkObj [
      ("funding", treeJson r f.output), ("payment", treeJson r p.output),
      ("toLocal", treeJson r k.toLocalOutput), ("secondLevel", treeJson r k.secondLevel),
      ("toRemote", treeJson r (CommitKeys.toRemote k).output),
      ("offeredHtlc", treeJson r (k.offeredHtlc hash)),
      ("receivedHtlc", treeJson r (k.receivedHtlc hash expiry)),
      ("offeredPtlc", treeJson r k.offeredPtlc),
      ("receivedPtlc", treeJson r (k.receivedPtlc expiry))])]

/-! ## Cases -/

/-- Lock values that reach each form of a script number: `OP_0`, the small
numbers, one-byte pushes with and without a sign byte, and the largest. -/
def locks : List Nat :=
  [0, 1, 16, 17, 127, 128, 144, 255, 256, 32767, 32768, 65535, 500000, 2 ^ 31 - 1]

/-- Random keys. The two SHRINCS funding keys are in FO2's order, since a gossip
verifier sorts them before it rebuilds the funding root. -/
def genCase (i : Nat) : Gen Json := do
  let p521 : Gen P521Key := do pure (fit 66 (← bytes 66))
  let shr : Gen ShrincsKey := do pure (fit 48 (← bytes 48))
  let pAgg ← p521
  let (pq1, pq2) := PqChain.Ecc.pqOrder (← shr) (← shr)
  let f : FundingKeys := ⟨pAgg, pq1, pq2⟩
  let p : PaymentKeys := ⟨← p521, ← shr⟩
  let k : CommitKeys := {
    localDelayed := ← p521, revocation := ← p521, remotePayment := ← p521,
    localHtlc := ← p521, remoteHtlc := ← p521, localPqDelayed := ← shr,
    remotePqRevocation := ← shr, remotePqPayment := ← shr, localPqHtlc := ← shr,
    remotePqHtlc := ← shr, perCommitmentHash := fit 32 (← bytes 32),
    toSelfDelay := lock (← pick locks) }
  let hash := fit 32 (← bytes 32)
  let expiry := lock (← pick locks)
  let r := if i % 3 = 2 then rule2 else Tests.rule
  pure (caseJson s!"random {i}" r f p k hash expiry)

/-- Every script vector, from a seed. -/
def all (seed : UInt64) : Json := runGen seed do
  let toy := caseJson "toy channel" Tests.rule (Tests.fkeys 20 20) (Tests.wallet 1)
    (Tests.ckeys 7 1) (Tests.digest Tests.preimage) ⟨500000, by decide⟩
  let mut cases := [toy]
  for i in [0:12] do
    cases := cases ++ [← genCase i]
  pure (Json.mkObj [
    ("comment", Json.str "Generated by docs/formal/chain/Vectors from PqChain.Script; do not edit."),
    ("cases", Json.arr cases.toArray)])

end Vectors.Script
