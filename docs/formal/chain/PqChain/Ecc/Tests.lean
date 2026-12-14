import PqChain.Ecc.Adaptor
import PqChain.Ecc.Derive
import PqChain.Ecc.MuSig
import PqChain.Tx.Tests

/-!
  # Checks with real P-521 signatures

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. The checks run libp521's executable P-521 Schnorr
  signer, verifier, adaptor and MuSig2 functions on fixed secrets. They
  show that the pieces fit together on one channel. They are tests, not
  theorems, and the secrets are small fixed numbers, not keys anyone
  should use.

  The rule is `PqChain.Tx.Tests.rule` with libp521's verifier for P-521.
  SHRINCS stays the toy scheme of `PqChain.Tx.Tests`, since no layer models
  SHRINCS. The hash to a scalar (open point 3 of appendix B) and the nonce
  seed derivation (KY13) are parameters in the modules; here each is given
  a test instance built from SHA-256, which is a choice for the checks and
  not a proposal for the specification.

  * **Shachain.** `secretOf` matches the five `generate_from_seed` vectors
    of BOLT 3, appendix D, at commit
    191462825ae341f0a27098765c075f01ca9bc6c2 of lightning/bolts.
  * **Funding.** The funding tree's `P_agg` is the MuSig2 aggregate of the
    two nodes' `funding_pubkey`s. The commitment spends it through
    `funding_ecc` and the closing transaction through `funding_hybrid`,
    each with a signature that two MuSig2 sessions produce: one node's
    verification nonce, sent ahead and bound to no message, and the other
    node's signing nonce, bound to the message.
  * **Derived keys.** The commitment's keys come from basepoints and the
    owner's per-commitment point, which comes from the shachain secret.
    Each P-521 signature is made with the private key the derivation gives.
  * **Revocation.** The `to_local` revocation spend is signed with the
    revocation private key computed from the signer's
    `revocation_basepoint` secret and the owner's per-commitment secret.
  * **PTLC.** The PTLC-claim transaction carries the owner's adaptor
    signature completed with the payment scalar. The scalar extracted from
    the pre-signature and the witness is the payment scalar.
  * **Refusals.** A toy signature, a signature by the base secret in place
    of the derived one, a MuSig2 signature on another message, and the
    pre-signature not completed are refused. A signing nonce bound to one
    message gives no partial signature on another.
-/

namespace PqChain.Ecc.Tests

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChain.Tx.Tests
open P521.Spec (shake compressed be num base attempt combine preSign adapt)

/-! ## Hex -/

/-- The value of a hex digit. -/
def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

/-- Bytes from a string of hex digit pairs. -/
def hex (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * hexDigit a + hexDigit b) :: go rest
    | _ => []
  go s.toList

/-! ## The shachain vectors of BOLT 3 -/

#guard secretOf (List.replicate 32 0) 281474976710655 ==
  hex "02a40c85b6f28da08dfdbe0926c53fab2de6d28c10301f8f7c4073d5e42e3148"
#guard secretOf (List.replicate 32 0xff) 281474976710655 ==
  hex "7cc854b54e3e0dcdb010d7a3fee464a9687be6e8db3be6854c475621e007a5dc"
#guard secretOf (List.replicate 32 0xff) 0xaaaaaaaaaaa ==
  hex "56f4008fb007ca9acf0e15b054d5c9fd12ee06cea347914ddbaed70d1c13a528"
#guard secretOf (List.replicate 32 0xff) 0x555555555555 ==
  hex "9015daaeb06dba4ccc05b91b2f73bd54405f2be9f217fbacd3c5ac2e62327d31"
#guard secretOf (List.replicate 32 1) 1 ==
  hex "915c75942a26bb3a433a8ce2cb0427c29ec6c1775cfc78328b57f6ba7bfeaa9c"

-- The first commitment's secret is the one at index 2^48 - 1.
#guard chainIndex 0 == 281474976710655

/-! ## The parameters -/

/-- The test instance of the hash to a scalar: SHA-256, read big-endian. -/
def testHash : HashToScalar := ⟨fun b => num (Sha256.sha256 b).toArray⟩

/-- The test instance of the nonce seed derivation: SHA-256 of the secret,
the commitment number and a byte for the leaf. -/
def testSeed : NonceSeed :=
  ⟨fun secret k l =>
    (Sha256.sha256 (secret ++ [UInt8.ofNat k, if l = .ecc then 0 else 1])).toArray⟩

/-- The rule: libp521's P-521 verifier and the toy SHRINCS verifier. -/
def realRule : Rule := { rule with schemes := Ecc.schemes Tx.Tests.schemes.verifyShrincs }

/-- 32 bytes of auxiliary randomness for the signer. -/
def aux : List UInt8 := List.replicate 32 0x42

/-! ## The two nodes -/

/-- Node A's funding secret. -/
def fundA : Nat := 0x1001
/-- Node B's funding secret. -/
def fundB : Nat := 0x2002
/-- Node A's revocation basepoint secret. -/
def revA : Nat := 0x1003
/-- Node B's revocation basepoint secret. -/
def revB : Nat := 0x2003
/-- Node A's delayed payment basepoint secret. -/
def delayA : Nat := 0x1004
/-- Node B's delayed payment basepoint secret. -/
def delayB : Nat := 0x2004
/-- Node A's HTLC basepoint secret. -/
def htlcA : Nat := 0x1005
/-- Node B's HTLC basepoint secret. -/
def htlcB : Nat := 0x2005
/-- Node A's payment basepoint secret. -/
def payA : Nat := 0x1006
/-- Node B's payment basepoint secret. -/
def payB : Nat := 0x2006

/-- A node's keys from its basepoint secrets and a byte for its SHRINCS
keys. -/
def node (rev delay htlc pay : Nat) (b : UInt8) : NodeKeys :=
  ⟨⟨base rev, base delay, base htlc, base pay⟩, qk 1 b, qk 1 (b + 1), qk 1 (b + 2)⟩

/-- Node A, the commitment's owner. -/
def nodeA : NodeKeys := node revA delayA htlcA payA 40
/-- Node B, the remote node. -/
def nodeB : NodeKeys := node revB delayB htlcB payB 50

/-- Node A's shachain seed. -/
def seedA : List UInt8 := List.replicate 32 0x11

/-- Node A's per-commitment secret for commitment 0. -/
def secretA : List UInt8 := secretOf seedA (chainIndex 0)

/-- Node A's per-commitment point for commitment 0. -/
def pointA : P521.Spec.J := commitPointJ testHash secretA

/-- The keys of node A's commitment 0. -/
def keys : CommitKeys :=
  commitKeys testHash nodeA nodeB pointA (digest secretA) (qk 7 18) (qk 7 19) ⟨144, by decide⟩

/-- The funding keys: the MuSig2 aggregate of the two `funding_pubkey`s and
the two `pq_funding_key`s. -/
def fkeys? : Option FundingKeys :=
  fundingKeys (compressed fundA) (compressed fundB) (qk 20 2) (qk 20 3)

/-- The private keys node A and node B hold for commitment 0, each with its
x-only public key. -/
def privates : List (List UInt8 × Nat) :=
  let ds := [derivePrivJ testHash delayA pointA,
    revocationPrivJ testHash revB (testHash.toScalar secretA % P521.Spec.n),
    payB, derivePrivJ testHash htlcA pointA, derivePrivJ testHash htlcB pointA]
  ds.map fun d => ((be 66 (base d).x).toList, d)

-- Each derived key of the commitment is the x-only key of the private key
-- the derivation gives: `localDelayed`, `revocation`, `remotePayment`,
-- `localHtlc` and `remoteHtlc`, in order.
#guard privates.map (·.1) ==
  [keys.localDelayed.1, keys.revocation.1, keys.remotePayment.1, keys.localHtlc.1,
    keys.remoteHtlc.1]

-- The two HTLC keys of the commitment differ.
#guard keys.localHtlc.1 != keys.remoteHtlc.1

-- The funding tree does not depend on which node is first.
#guard (fkeys?.map fun f => (f.pAgg.1, f.pq1.1, f.pq2.1)) ==
  (fundingKeys (compressed fundB) (compressed fundA) (qk 20 3) (qk 20 2)).map
    fun f => (f.pAgg.1, f.pq1.1, f.pq2.1)
#guard fkeys?.isSome

/-! ## MuSig2 -/

/-- **A MuSig2 signature by the two funding keys** on a message, for
commitment `k` and a funding leaf. Node A's state is its verification
nonce, derived from its shachain seed and bound to no message; node B's is
a signing nonce bound to the message, from fixed randomness. Each makes one
partial signature through `attempt`, and `combine` makes the signature. -/
def musigSign (k : Nat) (leaf : FundingLeaf) (m : List UInt8) : Option (List UInt8) := do
  let g ← aggregate (compressed fundA) (compressed fundB)
  let iA ← g.keys.findIdx? (· == compressed fundA)
  let iB ← g.keys.findIdx? (· == compressed fundB)
  let sA ← verificationState testSeed g iA fundA seedA k leaf
  let sB ← signingState g iB fundB m.toArray (Sha256.sha256 [0x77]).toArray
  let order := fun (x y : P521.Bytes) => if iA < iB then [x, y] else [y, x]
  let pairs := order sA.pair sB.pair
  let zA ← (attempt shake (some sA) fundA m.toArray pairs).2
  let zB ← (attempt shake (some sB) fundB m.toArray pairs).2
  let sig ← combine shake g m.toArray pairs (order zA zB)
  pure sig.toList

-- A MuSig2 signature verifies under `P_agg` with libp521's verifier.
#guard match fkeys?, musigSign 0 .ecc (List.replicate 32 9) with
  | some f, some sig => verify f.pAgg.1 (List.replicate 32 9) sig
  | _, _ => false

/-- Whether each node gives a partial signature on message `m`, when node
B's signing nonce is bound to `bound` and node A's is its verification
nonce, with the two public pairs in roster order as in `musigSign`. `none`
when a session cannot be set up. -/
def shares (bound m : List UInt8) : Option (Bool × Bool) := do
  let g ← aggregate (compressed fundA) (compressed fundB)
  let iA ← g.keys.findIdx? (· == compressed fundA)
  let iB ← g.keys.findIdx? (· == compressed fundB)
  let sA ← verificationState testSeed g iA fundA seedA 0 .ecc
  let sB ← signingState g iB fundB bound.toArray (Sha256.sha256 [0x77]).toArray
  let pairs := if iA < iB then [sA.pair, sB.pair] else [sB.pair, sA.pair]
  pure ((attempt shake (some sA) fundA m.toArray pairs).2.isSome,
    (attempt shake (some sB) fundB m.toArray pairs).2.isSome)

-- On the bound message both nodes give a partial signature. On another
-- message node A's verification nonce, bound to no message, still gives
-- one, and node B's signing nonce gives none.
#guard shares (List.replicate 32 9) (List.replicate 32 9) == some (true, true)
#guard shares (List.replicate 32 9) (List.replicate 32 8) == some (true, false)

/-! ## The keyring -/

/-- The payment scalar of the PTLC. -/
def paymentScalar : Nat := 0x3003

/-- The payment point, compressed. -/
def paymentPoint : P521.Bytes := compressed paymentScalar

/-- How the owner's PTLC-claim key signs: with an adaptor signature, either
the pre-signature or its completion. -/
inductive Claim where
  /-- An ordinary signature. -/
  | plain
  /-- The pre-signature, 133 bytes. -/
  | pre
  /-- The pre-signature completed with the payment scalar. -/
  | adapted

/-- The P-521 signer: the MuSig2 session for `P_agg`, libp521's signer for
the private keys in `privates`, and for `localHtlc` the adaptor signature
that `claim` names. -/
def p521Signer (k : Nat) (leaf : FundingLeaf) (claim : Claim) (key m : List UInt8) :
    Option (List UInt8) :=
  match fkeys? with
  | some f =>
    if key == f.pAgg.1 then musigSign k leaf m
    else
      match privates.find? (·.1 == key) with
      | none => none
      | some (_, d) =>
        let sk := be 66 d
        if key == keys.localHtlc.1 then
          match claim with
          | .plain => sign sk.toList m aux
          | .pre => (preSign shake sk m.toArray aux.toArray paymentPoint).map Array.toList
          | .adapted => do
            let pre ← preSign shake sk m.toArray aux.toArray paymentPoint
            let sig ← adapt pre (be 66 paymentScalar)
            pure sig.toList
        else sign sk.toList m aux
  | none => none

/-- The keyring: real P-521 signatures, toy SHRINCS signatures, and
`SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` for `localHtlc` in a claim (PT13). -/
def realRing (k : Nat) (leaf : FundingLeaf) (claim : Claim) : Keyring :=
  ⟨⟨p521Signer k leaf claim, fun key msg => some (toyShrincs key msg)⟩,
    fun key => match claim with
      | .plain => 0
      | _ => if key == keys.localHtlc.1 then singleAcp else 0⟩

/-- Material from the keyring and some secrets. -/
def realMat (leaf : FundingLeaf) (claim : Claim) (preimages : List (List UInt8)) : Mat :=
  fun ctx l => (realRing 0 leaf claim).material realRule preimages ctx l

/-! ## The channel -/

/-- The funding outpoint. The funding transaction is checked with toy keys
in `PqChain.Tx.Tests`. -/
def fundingPoint : OutPoint := ⟨7, 0⟩

/-- The offered PTLC. -/
def ptlc : Entry := ⟨true, .point, 4000, ⟨500020, by decide⟩⟩

/-- Node A's commitment 0, with one offered PTLC. -/
def commitment : Option Commitment := do
  let f ← fkeys?
  pure {
    keys := keys
    fundingKeys := f
    funding := fundingPoint
    fundingValue := 100000
    toLocal := 50000
    toRemote := 46000
    dustLimit := 546
    entries := [ptlc]
    obscured := 0x123456789abc }

/-- The funding output. -/
def fundingOutput : Option TxOut := fkeys?.map (fundingOut realRule · 100000)

/-- The commitment transaction, through `funding_ecc`. -/
def commitTx (material : Mat) : Option Tx := do
  (← commitment).tx realRule 0 material

/-- Whether the commitment is accepted for the funding output. -/
def commitAccepted (material : Mat) : Bool :=
  match fundingOutput, commitTx material with
  | some out, some t => accepts realRule [out] 0 t
  | _, _ => false

/-- The outpoint and output of the commitment with a role. -/
def commitOut (role : Role) : Option (OutPoint × TxOut) := do
  let c ← commitment
  let t ← commitTx (realMat .ecc .plain [])
  let i ← c.indexOf realRule role
  let out ← t.body.outputs.val[i]?
  pure (⟨t.txid, UInt32.ofNat i⟩, out)

/-- The closing transaction, through `funding_hybrid`. -/
def closeTx (material : Mat) : Option Tx := do
  let c ← commitment
  closingTx realRule 2 0 0xfffffffd c.fundingKeys c.funding c.fundingValue 1 material
    [payOut, payOut]

/-- The revocation spend of `to_local` through `to_local_revoke_ecc`, with
the per-commitment secret and a signature from `material`. -/
def revokeTx (material : Mat) : Option (Tx × TxOut) := do
  let (prevout, out) ← commitOut .toLocal
  let t ← spendTx realRule 2 0 [⟨prevout, out.value, keys.toLocalOutput, 1, 0xfffffffd, material⟩]
    [payOut]
  pure (t, out)

/-- The PTLC-claim transaction through the ECC claim leaf. -/
def claimTx (claim : Claim) : Option (Tx × TxOut) := do
  let (prevout, out) ← commitOut (.entry 0)
  let t ← ptlcClaimTx realRule keys 4000 prevout false (realMat .ecc claim [])
  pure (t, out)

/-- Whether a one-input transaction is accepted for the output it spends. -/
def good (r : Option (Tx × TxOut)) : Bool :=
  match r with
  | some (t, out) => accepts realRule [out] 0 t
  | none => false

/-! ## Accepted spends -/

-- The commitment spends the funding output with a MuSig2 signature.
#guard commitAccepted (realMat .ecc .plain [])

-- The closing transaction spends it through `funding_hybrid`: the MuSig2
-- signature and the two toy SHRINCS signatures.
#guard match fundingOutput, closeTx (realMat .hybrid .plain []) with
  | some out, some t => accepts realRule [out] 0 t
  | _, _ => false

-- The revocation spend, signed with the revocation private key from both
-- secrets.
#guard good (revokeTx (realMat .ecc .plain [secretA]))

-- The PTLC claim, with the owner's completed adaptor signature.
#guard good (claimTx .adapted)

/-! ## The PTLC point lock -/

/-- The scalar extracted from the claim's witness and the owner's
pre-signature on the same signature hash. -/
def extracted : Option Nat := do
  let (t, out) ← claimTx .adapted
  let (l, _) ← (keys.offeredPtlc.proofs realRule)[2]?
  let ctx : SpendContext := ⟨[out], 0, t⟩
  let pre ← (realRing 0 .ecc .pre).item realRule ctx l keys.localHtlc.1
  let sig ← (t.inputWitness 0).find? fun it => it.length == 133 && it.getLast? == some singleAcp
  pure (extractScalar (pre.take 133).toArray (sig.take 132).toArray)

-- The extracted scalar is the payment scalar.
#guard extracted == some paymentScalar

-- The completion is libp521's `adapt` and the module's `adaptBytes`.
#guard match preSign shake (be 66 htlcA) (List.replicate 32 5).toArray aux.toArray paymentPoint with
  | some pre => adapt pre (be 66 paymentScalar) == some (adaptBytes pre paymentScalar)
  | none => false

/-! ## Refused spends

Each refusal takes an accepted transaction, changes one item of its
witness, and runs the rules on the changed witness. The signature hash does
not cover the witness, so the transaction is otherwise the one accepted. -/

/-- Whether the rules accept a witness for input 0 of a transaction. -/
def acceptsWith (spent : TxOut) (t : Tx) (w : List (List UInt8)) : Bool :=
  ok (Script.Pq.verifyScript realRule Flags.all ⟨[spent], 0, t⟩ [] spent.scriptPubKey.code.val w)

/-- The witness with every item that `p` selects replaced by `x`. -/
def replace (p : List UInt8 → Bool) (x : List UInt8) (w : List (List UInt8)) :
    List (List UInt8) :=
  w.map fun it => if p it then x else it

/-- The signature hash, under `SIGHASH_DEFAULT`, of input 0 of a
transaction through leaf `i` of a tree. -/
def sighash (spent : TxOut) (t : Tx) (d : Output) (i : Nat) : Option (List UInt8) := do
  let (l, _) ← (d.proofs realRule)[i]?
  let h ← sigMessage ⟨[spent], 0, t⟩ (tapleafHash (realRule.leafVersion l.kind) l.script) 0
    0xFFFFFFFF
  pure h.bytes

/-- Whether a witness item is a 132-byte P-521 signature under
`SIGHASH_DEFAULT`. -/
def isSig (it : List UInt8) : Bool := it.length == 132

/-- The commitment's funding spend with its MuSig2 signature replaced by
`f` of the funding keys and the signature hash. -/
def commitWith (f : FundingKeys → List UInt8 → Option (List UInt8)) : Option Bool := do
  let k ← fkeys?
  let out ← fundingOutput
  let t ← commitTx (realMat .ecc .plain [])
  let h ← sighash out t k.output 0
  let sig ← f k h
  pure (acceptsWith out t (replace isSig sig (t.inputWitness 0)))

-- The witness as built is accepted, so the refusals below come from the
-- changed item.
#guard commitWith (fun _ h => musigSign 0 .ecc h) == some true
#guard match fundingOutput, commitTx (realMat .ecc .plain []) with
  | some out, some t => acceptsWith out t (t.inputWitness 0)
  | _, _ => false

-- A toy signature is refused under libp521's verifier.
#guard commitWith (fun k h => some (toy521 k.pAgg.1 h)) == some false

-- A MuSig2 signature on another message is refused.
#guard commitWith (fun _ _ => musigSign 0 .ecc (List.replicate 32 1)) == some false

-- A signature by node A's funding key alone, not the aggregate, is refused.
#guard commitWith (fun _ h => sign (be 66 fundA).toList h aux) == some false

/-- The revocation spend with its signature replaced by one from a
secret. -/
def revokeWith (d : Nat) : Option Bool := do
  let (t, out) ← revokeTx (realMat .ecc .plain [secretA])
  let h ← sighash out t keys.toLocalOutput 1
  let sig ← sign (be 66 d).toList h aux
  pure (acceptsWith out t (replace isSig sig (t.inputWitness 0)))

-- Signed with the revocation private key from both secrets, it is
-- accepted; signed with node B's `revocation_basepoint` secret alone, or
-- with the private key of the per-commitment point alone, it is refused.
#guard revokeWith (revocationPrivJ testHash revB (testHash.toScalar secretA % P521.Spec.n)) ==
  some true
#guard revokeWith revB == some false
#guard revokeWith (testHash.toScalar secretA % P521.Spec.n) == some false

/-- The PTLC claim with the owner's item replaced by `f` of the
pre-signature item: the 133-byte pre-signature and the hash-type byte. -/
def claimWith (f : List UInt8 → List UInt8) : Option Bool := do
  let (t, out) ← claimTx .adapted
  let (l, _) ← (keys.offeredPtlc.proofs realRule)[2]?
  let pre ← (realRing 0 .ecc .pre).item realRule ⟨[out], 0, t⟩ l keys.localHtlc.1
  pure (acceptsWith out t
    (replace (fun it => it.length == 133 && it.getLast? == some singleAcp) (f pre)
      (t.inputWitness 0)))

-- The completion the builder made, rebuilt from the pre-signature, is
-- accepted.
#guard claimWith (fun pre =>
  (adaptBytes (pre.take 133).toArray paymentScalar).toList ++ [singleAcp]) == some true

-- The pre-signature not completed, in the form of a signature (its nonce x
-- coordinate and its `z`, 132 bytes and the hash type), is refused: the
-- item has the right length and only the missing scalar is wrong.
#guard claimWith (fun pre => (pre.take 133).drop 1 ++ [singleAcp]) == some false

-- The bare pre-signature item, 134 bytes, is refused too.
#guard claimWith id == some false

end PqChain.Ecc.Tests
