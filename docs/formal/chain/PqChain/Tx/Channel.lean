import PqChain.Tx.Build

/-!
  # The transactions of the channel

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  Each transaction of documents 3 and 4 as a Lean function that returns a
  value of btclean's `Tx`, built with the assembler of `PqChain.Tx.Build`.
  A function returns `none` when a witness cannot be produced from the
  material it is given.

  | Transaction | Spec | Function |
  |---|---|---|
  | Funding | document 3, section 3, FO6 | `fundingTx`, `fundingOut` |
  | Commitment | section 4, CT1 to CT5, CT9 | `Commitment.tx`, `Commitment.outputs` |
  | HTLC-timeout, HTLC-success | section 5, HT4, HT5 | `secondLevelTx` |
  | PTLC-timeout, PTLC-success | document 4, section 5.3, PT11 | `secondLevelTx` |
  | PTLC-claim | document 4, section 6, PT12 | `ptlcClaimTx` |
  | Cooperative close | document 2, section 9, CL1, CL3 | `closingTx` |
  | `to_local` sweep, `to_remote` sweep, any other sweep | section 6 and appendix A, section 3 | `toLocalSweep`, `toRemoteSweep`, `spendTx` |
  | Fee-paying child | section 8, FC3 | `feeChild` |

  Each has a theorem that its base-layer input is accepted
  (`*_accepted`), an instance of `assemble_accepted`, and `assemble_body`
  gives the version, lock time, inputs and outputs of any assembled
  transaction, so the fields each function sets are the fields of the
  transaction it returns.

  ## Where the specification is silent, and what is chosen here

  * **Output order (CT3).** "Ordered as BOLT 3 orders them" is taken as:
    by amount, then by output script as bytes, then by `cltv_expiry`.
  * **Presence of `to_local` and `to_remote` (CT3).** An output is present
    when its amount is at least `dust_limit_satoshis`, BOLT 3's condition.
  * **The anchor (CT9).** It is always present, and its amount is the sum
    of the trimmed HTLC and PTLC amounts, capped at 240 satoshis. Amounts
    here are whole satoshis, so no rounding of millisatoshis is modelled.
    A trimmed sum over 240 satoshis leaves the rest as fee, which rule CT1
    ("pays zero fee") does not mention.
  * **The obscured commitment number (CT2).** `Commitment.obscured` is
    taken as given. `obscuringFactor` is BOLT 3's, the low 48 bits of the
    SHA-256 of the two `payment_basepoint`s, over whatever encoding the
    caller passes.
  * **The funding transaction, the closing transaction, the sweeps and the
    child.** The specification gives no version, lock time or sequence for
    these, so each is a parameter, except that the fee-paying child is
    version 3, which it must be to spend an unconfirmed output of a
    version 3 transaction.
  * **Closing outputs (CL7).** The forms a closing output script may take
    are not specified. `closingTx` takes the outputs as given.

  An adaptor signature, once completed, is an ordinary P-521 signature to
  the script rule (rule PT4). The PTLC transactions here carry ordinary
  signatures, and the point lock is not modelled.
-/

namespace PqChain.Tx

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script

/-- What a spend is signed with: the material for a leaf in a spend. -/
abbrev Mat := SpendContext → Leaf → Material

/-- The version, lock time, inputs and outputs of an assembled transaction
are those the assembler was given, each input with an empty `scriptSig`. -/
theorem assemble_body {version lockTime : UInt32} {plans : List InputPlan}
    {outputs : List TxOut} {tx : Tx} (h : assemble version lockTime plans outputs = some tx) :
    tx.body.version = version ∧ tx.body.lockTime = lockTime ∧
      tx.body.inputs.val = plans.map InputPlan.txIn ∧ tx.body.outputs.val = outputs := by
  obtain ⟨body, unsigned, hb, -, -, htb⟩ := body_assemble h
  rw [htb]
  simp only [unsignedBody, CountedList.ofList?] at hb
  split at hb
  · split at hb
    · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hb
      subst hb
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp at hb
  · simp at hb

/-! ## The funding transaction -/

/-- The funding output: `<pq_version> <funding_root>` (FO6). -/
def fundingOut (rule : Rule) (f : FundingKeys) (value : UInt64) : TxOut :=
  txOut rule f.output value

/-- A base-layer output to spend, and how. -/
structure Coin where
  /-- The outpoint. -/
  prevout : OutPoint
  /-- The amount of the output. -/
  value : UInt64
  /-- The tree of the output. -/
  tree : Output
  /-- The index of the leaf to spend through, in the order of the tree's
  leaves. -/
  leaf : Nat
  /-- The sequence of the input. -/
  sequence : UInt32
  /-- What the spend is signed with. -/
  material : Mat

/-- The input plan of a coin. -/
def Coin.plan (rule : Rule) (c : Coin) : InputPlan :=
  spendPlan rule c.tree c.leaf c.prevout c.sequence c.value c.material

/-- A transaction that spends base-layer outputs to the given outputs. The
sweeps of the size tables are this with one input and one output. -/
def spendTx (rule : Rule) (version lockTime : UInt32) (coins : List Coin)
    (outputs : List TxOut) : Option Tx :=
  assemble version lockTime (coins.map (Coin.plan rule)) outputs

/-- Every input of `spendTx` is accepted by the base-layer rule for its
coin's tree. -/
theorem spendTx_accepted {rule : Rule} {version lockTime : UInt32} {coins : List Coin}
    {outputs : List TxOut} {tx : Tx} (h : spendTx rule version lockTime coins outputs = some tx)
    {flags : Flags} (hact : Active rule flags) {i : Nat} (hi : i < coins.length)
    (hdepth : coins[i].tree.tree.depth ≤ 128) :
    verifyOutput rule flags ⟨coins.map fun c => txOut rule c.tree c.value, i, tx⟩
      (tx.inputWitness i) (coins[i].tree.root rule) = .ok () := by
  have := assemble_accepted h hdepth hact (i := i) (j := coins[i].leaf)
    (material := coins[i].material) (by simpa using hi) (by simp [Coin.plan, spendPlan])
  simpa [Coin.plan, spendPlan, Function.comp_def] using this

/-- The funding transaction: wallet coins in, the funding output first and
then the other outputs (FO6). The size tables take two wallet inputs and
one change output. The specification gives no version, lock time or output
order for it. -/
def fundingTx (rule : Rule) (version lockTime : UInt32) (coins : List Coin) (f : FundingKeys)
    (value : UInt64) (change : List TxOut) : Option Tx :=
  spendTx rule version lockTime coins (fundingOut rule f value :: change)

/-! ## The commitment transaction -/

/-- The lock of a pending payment: a hash for an HTLC, a point for a PTLC.
No script holds the point (document 4, section 1), so it is not a field. -/
inductive Lock where
  /-- An HTLC, with its `payment_hash`. -/
  | hash (paymentHash : Hash256)
  /-- A PTLC. -/
  | point

/-- One HTLC or PTLC of a commitment. -/
structure Entry where
  /-- Whether the commitment's owner offered it. -/
  offered : Bool
  /-- Its lock. -/
  lock : Lock
  /-- Its amount in satoshis. -/
  amount : UInt64
  /-- Its `cltv_expiry`. -/
  expiry : LockValue

/-- The tree of an entry's output (sections 4.4 and 4.5, and document 4,
sections 5.1 and 5.2). -/
def Entry.tree (k : CommitKeys) (e : Entry) : Output :=
  match e.offered, e.lock with
  | true, .hash h => k.offeredHtlc h
  | false, .hash h => k.receivedHtlc h e.expiry
  | true, .point => k.offeredPtlc
  | false, .point => k.receivedPtlc e.expiry

/-- Every entry's tree is within the proof depth of the base layer. -/
theorem Entry.tree_depth (k : CommitKeys) (e : Entry) : (e.tree k).tree.depth ≤ 128 := by
  unfold Entry.tree
  split <;> exact htlcTree_depth ..

/-- The pay-to-anchor script `OP_1 <0x4e73>` (CT9). -/
def anchorScript : BtcLean.Script := scriptOf [0x51, 0x02, 0x4e, 0x73] (by decide)

/-- The anchor output (CT9). -/
def anchorOut (value : UInt64) : TxOut := ⟨value, anchorScript⟩

/-- The most an anchor holds, in satoshis (CT9). -/
def anchorCap : Nat := 240

/-- The state a commitment transaction is built from, from the side of its
owner. Amounts are in satoshis. -/
structure Commitment where
  /-- The keys of the commitment's trees. -/
  keys : CommitKeys
  /-- The keys of the funding tree. -/
  fundingKeys : FundingKeys
  /-- The funding outpoint. -/
  funding : OutPoint
  /-- The amount of the funding output. -/
  fundingValue : UInt64
  /-- The owner's balance. -/
  toLocal : UInt64
  /-- The remote node's balance. -/
  toRemote : UInt64
  /-- The owner's `dust_limit_satoshis`. -/
  dustLimit : UInt64
  /-- The pending HTLCs and PTLCs. -/
  entries : List Entry
  /-- The obscured commitment number, 48 bits (CT2). -/
  obscured : Nat

/-- BOLT 3's obscuring factor: the low 48 bits of the SHA-256 of the two
`payment_basepoint`s, the opener's first (CT2, provisional). -/
def obscuringFactor (openBasepoint acceptBasepoint : List UInt8) : Nat :=
  ((Sha256.sha256 (openBasepoint ++ acceptBasepoint)).drop 26).foldl
    (fun acc b => acc * 256 + b.toNat) 0

/-- What an output of a commitment is. -/
inductive Role where
  /-- `to_local`. -/
  | toLocal
  /-- `to_remote`. -/
  | toRemote
  /-- The anchor. -/
  | anchor
  /-- The output of the entry at an index of `Commitment.entries`. -/
  | entry (index : Nat)
  deriving DecidableEq, Repr

/-- An output of a commitment before ordering. -/
structure Candidate where
  /-- What the output is. -/
  role : Role
  /-- The output. -/
  out : TxOut
  /-- The `cltv_expiry` of an entry, and zero for any other output. -/
  expiry : Nat

/-- Byte strings in lexicographic order, strictly. -/
def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && bytesLt as bs)

/-- The order of commitment outputs: by amount, then by script, then by
expiry (CT3, as BOLT 3 orders them). -/
def Candidate.le (a b : Candidate) : Bool :=
  a.out.value < b.out.value ||
    (a.out.value == b.out.value &&
      (bytesLt a.out.scriptPubKey.code.val b.out.scriptPubKey.code.val ||
        (a.out.scriptPubKey.code.val == b.out.scriptPubKey.code.val && a.expiry ≤ b.expiry)))

namespace Commitment

variable (rule : Rule) (c : Commitment)

/-- An entry is trimmed when its amount is below the owner's dust limit
(CT4). The fee rate plays no part. -/
def trimmed (e : Entry) : Bool := e.amount < c.dustLimit

/-- The amount of the anchor: the trimmed amounts, capped at 240 satoshis
(CT9). -/
def anchorValue : UInt64 :=
  UInt64.ofNat (min anchorCap ((c.entries.filter c.trimmed).map (·.amount.toNat)).sum)

/-- The outputs of the commitment before ordering: `to_local` and
`to_remote` when at or above the dust limit, one output for each untrimmed
entry, and the anchor (CT3). -/
def candidates : List Candidate :=
  (if c.dustLimit ≤ c.toLocal then
      [⟨.toLocal, txOut rule c.keys.toLocalOutput c.toLocal, 0⟩] else []) ++
    (if c.dustLimit ≤ c.toRemote then
      [⟨.toRemote, txOut rule c.keys.toRemote.output c.toRemote, 0⟩] else []) ++
    ((c.entries.zipIdx.filter fun p => !c.trimmed p.1).map fun p =>
      ⟨.entry p.2, txOut rule (p.1.tree c.keys) p.1.amount, p.1.expiry.1⟩) ++
    [⟨.anchor, anchorOut c.anchorValue, 0⟩]

/-- The outputs of the commitment, in order (CT3). -/
def ordered : List Candidate := (c.candidates rule).mergeSort Candidate.le

/-- The outputs of the commitment transaction. -/
def outputs : List TxOut := (c.ordered rule).map (·.out)

/-- The index of an output of the commitment transaction, by what it is. -/
def indexOf (role : Role) : Option Nat :=
  let i := (c.ordered rule).findIdx (·.role == role)
  if i < (c.ordered rule).length then some i else none

/-- The lock time of the commitment transaction: `0x20` in the top byte and
the low 24 bits of the obscured commitment number (CT2, as BOLT 3). -/
def lockTime : UInt32 := UInt32.ofNat (0x20000000 + c.obscured % 2 ^ 24)

/-- The sequence of the commitment's input: `0x80` in the top byte and the
high 24 bits of the obscured commitment number (CT2, as BOLT 3). -/
def sequence : UInt32 := UInt32.ofNat (0x80000000 + c.obscured / 2 ^ 24 % 2 ^ 24)

/-- **The commitment transaction.** Version 3 (CT1). One input, the funding
output, spent through leaf `leaf` of the funding tree: 0 for `funding_ecc`
and 1 for `funding_hybrid` (FC1, FC2). Its lock time and the input's
sequence hold the obscured commitment number (CT2). Its outputs are
`outputs` (CT3). There is no fee output and no fee rate (CT5). -/
def tx (leaf : Nat) (material : Mat) : Option Tx :=
  assemble 3 c.lockTime
    [spendPlan rule c.fundingKeys.output leaf c.funding c.sequence c.fundingValue material]
    (c.outputs rule)

/-- The funding input of a commitment transaction is accepted by the
base-layer rule for the funding root. -/
theorem tx_accepted {rule : Rule} {c : Commitment} {leaf : Nat} {material : Mat} {t : Tx}
    (h : c.tx rule leaf material = some t) {flags : Flags} (hact : Active rule flags) :
    verifyOutput rule flags ⟨[fundingOut rule c.fundingKeys c.fundingValue], 0, t⟩
      (t.inputWitness 0) (c.fundingKeys.output.root rule) = .ok () :=
  assemble_accepted h ((Output.depth_ofBranches_le _ _ _).trans (by decide)) hact (i := 0)
    (by simp) rfl

/-- The fields of a commitment transaction: version 3 (CT1), the lock time
and sequence of rule CT2, one input with an empty `scriptSig`, and the
ordered outputs (CT3). -/
theorem tx_fields {rule : Rule} {c : Commitment} {leaf : Nat} {material : Mat} {t : Tx}
    (h : c.tx rule leaf material = some t) :
    t.body.version = 3 ∧ t.body.lockTime = c.lockTime ∧
      t.body.inputs.val = [⟨c.funding, InputPlan.emptyScript, c.sequence⟩] ∧
      t.body.outputs.val = c.outputs rule :=
  assemble_body h

end Commitment

/-! ## Second-level transactions and the PTLC-claim transaction -/

/-- The index of the two-key leaf a second-level transaction spends through:
the timeout leaf of an offered output and the success leaf of a received
one, of either kind (HT6). A six-leaf tree lists its leaves as its block
does: revocation, timeout, success or claim, in the ECC half (0 to 2) and
then in the PQC half (3 to 5). -/
def secondLevelLeaf (e : Entry) (hybrid : Bool) : Nat :=
  match e.offered, hybrid with
  | true, false => 1
  | true, true => 4
  | false, false => 2
  | false, true => 5

/-- **An HTLC-timeout, HTLC-success, PTLC-timeout or PTLC-success
transaction** (HT4, PT11). Version 3. Lock time `cltv_expiry` for a timeout
transaction, which spends an offered output, and 0 for a success
transaction, which spends a received one. One input with sequence 0. One
output, of the entry's amount, to the second-level tree (HT5). It pays no
fee: the node that broadcasts it adds inputs, which the remote node's
`SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` signatures allow (HT6). -/
def secondLevelTx (rule : Rule) (k : CommitKeys) (e : Entry) (prevout : OutPoint)
    (hybrid : Bool) (material : Mat) : Option Tx :=
  assemble 3 (if e.offered then UInt32.ofNat e.expiry.1 else 0)
    [spendPlan rule (e.tree k) (secondLevelLeaf e hybrid) prevout 0 e.amount material]
    [txOut rule k.secondLevel e.amount]

/-- The input of a second-level transaction is accepted by the base-layer
rule for the root of the entry's tree. -/
theorem secondLevelTx_accepted {rule : Rule} {k : CommitKeys} {e : Entry} {prevout : OutPoint}
    {hybrid : Bool} {material : Mat} {t : Tx}
    (h : secondLevelTx rule k e prevout hybrid material = some t) {flags : Flags}
    (hact : Active rule flags) :
    verifyOutput rule flags ⟨[txOut rule (e.tree k) e.amount], 0, t⟩ (t.inputWitness 0)
      ((e.tree k).root rule) = .ok () :=
  assemble_accepted h (e.tree_depth k) hact (i := 0) (by simp) rfl

/-- The fields of a second-level transaction (HT4). -/
theorem secondLevelTx_fields {rule : Rule} {k : CommitKeys} {e : Entry} {prevout : OutPoint}
    {hybrid : Bool} {material : Mat} {t : Tx}
    (h : secondLevelTx rule k e prevout hybrid material = some t) :
    t.body.version = 3 ∧
      t.body.lockTime = (if e.offered then UInt32.ofNat e.expiry.1 else 0) ∧
      t.body.inputs.val = [⟨prevout, InputPlan.emptyScript, 0⟩] ∧
      t.body.outputs.val = [txOut rule k.secondLevel e.amount] :=
  assemble_body h

/-- **The PTLC-claim transaction** (PT12). Version 3, lock time 0. One
input, the offered PTLC output, with sequence 0, spent through the claim
leaf of either kind. One output, of the PTLC's amount, to the remote node's
`to_remote` tree. The owner's signature is a completed pre-signature, which
the script rule checks as an ordinary P-521 signature (PT4, PT13). -/
def ptlcClaimTx (rule : Rule) (k : CommitKeys) (amount : UInt64) (prevout : OutPoint)
    (hybrid : Bool) (material : Mat) : Option Tx :=
  assemble 3 0
    [spendPlan rule k.offeredPtlc (if hybrid then 5 else 2) prevout 0 amount material]
    [txOut rule k.toRemote.output amount]

/-- The input of a PTLC-claim transaction is accepted by the base-layer rule
for the root of the offered PTLC tree. -/
theorem ptlcClaimTx_accepted {rule : Rule} {k : CommitKeys} {amount : UInt64}
    {prevout : OutPoint} {hybrid : Bool} {material : Mat} {t : Tx}
    (h : ptlcClaimTx rule k amount prevout hybrid material = some t) {flags : Flags}
    (hact : Active rule flags) :
    verifyOutput rule flags ⟨[txOut rule k.offeredPtlc amount], 0, t⟩ (t.inputWitness 0)
      (k.offeredPtlc.root rule) = .ok () :=
  assemble_accepted h (htlcTree_depth ..) hact (i := 0) (by simp) rfl

/-- The fields of a PTLC-claim transaction (PT12). -/
theorem ptlcClaimTx_fields {rule : Rule} {k : CommitKeys} {amount : UInt64}
    {prevout : OutPoint} {hybrid : Bool} {material : Mat} {t : Tx}
    (h : ptlcClaimTx rule k amount prevout hybrid material = some t) :
    t.body.version = 3 ∧ t.body.lockTime = 0 ∧
      t.body.inputs.val = [⟨prevout, InputPlan.emptyScript, 0⟩] ∧
      t.body.outputs.val = [txOut rule k.toRemote.output amount] :=
  assemble_body h

/-! ## Closing, sweeps and the fee-paying child -/

/-- **The cooperative closing transaction** (CL1, CL3). One input, the
funding output, spent through `funding_ecc` (leaf 0) while ECC leaves are
enabled and through `funding_hybrid` (leaf 1) otherwise. The version, lock
time, sequence and outputs are parameters: the specification takes them
from PR 1330 and does not state them, and rule CL7 leaves the output
scripts unspecified. -/
def closingTx (rule : Rule) (version lockTime sequence : UInt32) (f : FundingKeys)
    (funding : OutPoint) (value : UInt64) (leaf : Nat) (material : Mat)
    (outputs : List TxOut) : Option Tx :=
  assemble version lockTime [spendPlan rule f.output leaf funding sequence value material]
    outputs

/-- The funding input of a closing transaction is accepted by the base-layer
rule for the funding root. -/
theorem closingTx_accepted {rule : Rule} {version lockTime sequence : UInt32} {f : FundingKeys}
    {funding : OutPoint} {value : UInt64} {leaf : Nat} {material : Mat}
    {outputs : List TxOut} {t : Tx}
    (h : closingTx rule version lockTime sequence f funding value leaf material outputs =
      some t) {flags : Flags} (hact : Active rule flags) :
    verifyOutput rule flags ⟨[fundingOut rule f value], 0, t⟩ (t.inputWitness 0)
      (f.output.root rule) = .ok () :=
  assemble_accepted h ((Output.depth_ofBranches_le _ _ _).trans (by decide)) hact (i := 0)
    (by simp) rfl

/-- **The sweep of `to_local` or of a second-level output after the delay**
(section 6.2). One input whose sequence is `to_self_delay`, as the delay
leaf's `OP_CHECKSEQUENCEVERIFY` requires, spent through the delay leaf of
either kind (leaf 0 or 2), and one output. -/
def toLocalSweep (rule : Rule) (version lockTime : UInt32) (k : CommitKeys)
    (prevout : OutPoint) (value : UInt64) (hybrid : Bool) (material : Mat) (out : TxOut) :
    Option Tx :=
  spendTx rule version lockTime
    [⟨prevout, value, k.toLocalOutput, if hybrid then 2 else 0,
      UInt32.ofNat k.toSelfDelay.1, material⟩] [out]

/-- **The sweep of `to_remote`** (section 6.2), and of any output with that
tree: one input, spent through the leaf of either kind (leaf 0 or 1), and
one output. -/
def toRemoteSweep (rule : Rule) (version lockTime sequence : UInt32) (p : PaymentKeys)
    (prevout : OutPoint) (value : UInt64) (hybrid : Bool) (material : Mat) (out : TxOut) :
    Option Tx :=
  spendTx rule version lockTime
    [⟨prevout, value, p.output, if hybrid then 1 else 0, sequence, material⟩] [out]

/-- The plan of an input that spends an anchor: an empty witness (CT9). -/
def anchorPlan (prevout : OutPoint) (sequence : UInt32) (value : UInt64) : InputPlan :=
  ⟨prevout, sequence, anchorOut value, fun _ => some []⟩

/-- **The fee-paying child** (FC3): it spends the anchor and one wallet coin
to one output. It is version 3, as a child of a version 3 transaction. -/
def feeChild (rule : Rule) (lockTime : UInt32) (anchor : OutPoint) (anchorValue : UInt64)
    (coin : Coin) (out : TxOut) : Option Tx :=
  assemble 3 lockTime [anchorPlan anchor coin.sequence anchorValue, coin.plan rule] [out]

/-- The wallet input of a fee-paying child is accepted by the base-layer
rule for its tree. -/
theorem feeChild_accepted {rule : Rule} {lockTime : UInt32} {anchor : OutPoint}
    {anchorValue : UInt64} {coin : Coin} {out : TxOut} {t : Tx}
    (h : feeChild rule lockTime anchor anchorValue coin out = some t) {flags : Flags}
    (hact : Active rule flags) (hdepth : coin.tree.tree.depth ≤ 128) :
    verifyOutput rule flags ⟨[anchorOut anchorValue, txOut rule coin.tree coin.value], 1, t⟩
      (t.inputWitness 1) (coin.tree.root rule) = .ok () :=
  assemble_accepted h hdepth hact (i := 1) (by simp) rfl

end PqChain.Tx
