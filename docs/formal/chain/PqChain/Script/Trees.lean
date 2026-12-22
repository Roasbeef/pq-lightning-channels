import PqChain.Script.Frags
import LeanScript.Examples.PqToLocal
import LeanScript.Examples.PqOfferedHtlc
import LeanScript.Surface.Views

/-!
  # Every output tree of the channel

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  Each output of the channel is a base-layer output: the merkle root of a
  tree of leaves, with no key. This module writes each tree as a
  `merkleroot` block (btclean, `LeanScript/Surface/MerkleRoot.lean`): one
  line per leaf, with the leaf's kind, its name in the specification and its
  requirements in script order. `sig k` is `<k> OP_CHECKSIGVERIFY`, or
  `<k> OP_CHECKSIG` when it is last. `older n` and `after n` are the
  relative and the absolute lock time. `sha256 h` is the hash lock with the
  32-byte size check and `sha256Unsized h` the one without. A `hybrid` leaf
  is a PQC leaf that the block checks to have a P-521 key and a SHRINCS key.
  `sigByHash k` is a signature under a key the script holds only the SHA-256
  of. The check of a `hybrid` leaf counts the keys of `sig` alone, so
  `funding_hybrid`, whose P-521 key is given by its hash, is a `pqc` leaf in
  its block. The two words give the same kind of leaf, and
  `FundingKeys.disabled_spend_iff` states the three signatures it takes.

  | Output | Spec | Block |
  |---|---|---|
  | Funding | document 3, section 3, FO3 to FO5 | `funding` |
  | `to_local` | section 4.1, CT6 | `toLocal`, from btclean |
  | `to_remote`, a wallet output | section 4.2, CT7 | `toRemote` |
  | Offered HTLC | section 4.4, HT1 | `offeredHtlc`, from btclean |
  | Received HTLC | section 4.5, HT2 | `receivedHtlc` |
  | Second-level output | section 5, HT5 | `toLocal`: the same four leaves |
  | Offered PTLC | document 4, section 5.1, PT7 | `offeredPtlc` |
  | Received PTLC | document 4, section 5.2, PT10 | `receivedPtlc` |
  | PTLC-claim output | document 4, section 6, PT12 | `toRemote`: the same two leaves |

  The anchor is not a base-layer output and has no tree. It is
  `PqChain.Tx.anchorOut`.

  Two of the blocks are btclean's worked examples, used by import and
  quoted here so the file reads whole:

  ```lean
  merkleroot toLocal (delayed revocation : P521Key) (pqDelayed pqRevocation : ShrincsKey)
      (delay : LockValue) (revHash : Hash256) where
    | ecc    delay_ecc     => sig delayed, older delay
    | ecc    revoke_ecc    => sig revocation
    | hybrid delay_hybrid  => sig delayed, sig pqDelayed, older delay
    | hybrid revoke_hybrid => sig revocation, sha256Unsized revHash, sig pqRevocation

  merkleroot offeredHtlc (localHtlc remoteHtlc revocation : P521Key)
      (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
      (paymentHash revHash : Hash256) where
    | ecc    revoke_ecc     => sig revocation
    | ecc    timeout_ecc    => sig localHtlc, sig remoteHtlc
    | ecc    success_ecc    => sig remoteHtlc, sha256 paymentHash
    | hybrid revoke_hybrid  => sig revocation, sha256Unsized revHash, sig remotePqRevocation
    | hybrid timeout_hybrid => sig localHtlc, sig localPqHtlc, sig remoteHtlc, sig remotePqHtlc
    | hybrid success_hybrid => sig remoteHtlc, sig remotePqPayment, sha256 paymentHash
  ```

  Their branch names drop the prefix the specification gives a leaf:
  `delay_ecc` is `to_local_delay_ecc`, `timeout_ecc` is
  `offered_timeout_ecc` and `revoke_ecc` is `to_local_revoke_ecc` or
  `htlc_revoke_ecc`. The blocks of this module carry the full names.

  ## The order of the leaves

  A block puts its leaves in a balanced tree in the order written: two
  leaves under one branch, four as two pairs, and six as two halves of
  three, each half `branch(first, branch(second, third))`. Rule HT1 pairs
  the timeout leaf with the success or claim leaf and puts the revocation
  leaf beside the pair, so each six-leaf block lists the revocation leaf
  first in its half. A branch hash sorts its two children, so the root and
  every leaf's proof are those of the tree as rule HT1 writes it
  (`PqChain.Script.htlcTree_root_eq_spec`,
  `PqChain.Script.htlcTree_mem_proofs_iff_spec`).

  ## What a block generates

  For a block `X`: the branch names `X.Branch`, each branch's leaf
  `X.branch params : X.Branch → Pq.Leaf`, the output `X params : Pq.Output`,
  the witness builder `X.witness`, and the theorems `X.spend`,
  `X.spend_eccDisabled`, `X.spend_of_eval` and `X.witness_sound`. Each
  `#script` below prints the scripts of a block's leaves from the
  elaborated terms, and `#guard_msgs` fails the build if they change.
  btclean's printer has no name for `OP_DUP`, opcode 0x76, and prints it as
  `OP_UNKNOWN_118`.

  `PqChain/Script/Core.lean` applies each block to the keys of a
  commitment and gives every leaf and tree in core constructors, equal by
  `rfl`. The theorems of the other modules are stated over those names.
-/

namespace LeanScript.Pq.Verify

open BtcLean BtcLean.Script.Pq

/-- A 32-byte SHA-256 preimage of a digest, checked with one
`OP_EQUALVERIFY`: `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <digest>
OP_EQUALVERIFY`. The word `sha256` of btclean ends in `OP_EQUAL OP_VERIFY`
when it is not last, one byte more than the script of
`received_success_ecc`, so the channel adds this word for its own fragment
`PqChain.Script.Frag.sizedHashVerify`. It has no form that ends a leaf. -/
def sha256EqualVerify {kind : LeafKind} (digest : Hash256) : Verify kind :=
  PqChain.Script.Frag.sizedHashVerify .sha256 digest.val (by rw [digest.property]; decide)

/-- A signature under a P-521 key of which the script holds only the
SHA-256: `OP_DUP OP_SHA256 <SHA256(key)> OP_EQUALVERIFY OP_CHECKSIGVERIFY`.
btclean's words each put their key in the script, so the channel adds this
word for its own fragment `PqChain.Script.Frag.sigByHash`. It has no form
that ends a leaf. -/
def sigByHash {kind : LeafKind} (key : P521Key) : Verify kind :=
  PqChain.Script.Frag.sigByHash key.val (P521Key.ne_nil key)

end LeanScript.Pq.Verify

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open LeanScript.Examples (toLocal offeredHtlc)

/-! ## The funding output (document 3, section 3) -/

/-- The funding output (document 3, section 3, FO3 to FO5): the aggregate
P-521 key alone in an ECC leaf, and with both nodes' SHRINCS funding keys in
a PQC leaf. The PQC leaf holds the SHA-256 of the aggregate key and not the
key, so revealing that leaf's script does not publish `P_agg`. -/
merkleroot funding (pAgg : P521Key) (pq1 pq2 : ShrincsKey) where
  | ecc funding_ecc    => sig pAgg
  | pqc funding_hybrid => sigByHash pAgg, sig pq1, sig pq2

/--
info: leaf funding_ecc (ECC): <pAgg> OP_CHECKSIG
leaf funding_hybrid (PQC): OP_UNKNOWN_118 OP_SHA256 <Sha256.sha256 ↑pAgg> OP_EQUALVERIFY OP_CHECKSIGVERIFY <pq1> OP_CHECKSIGVERIFY <pq2> OP_CHECKSIG
-/
#guard_msgs in
#script funding

/-! ## `to_local` and the second-level output (sections 4.1 and 5) -/

/--
info: leaf delay_ecc (ECC): <delayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf delay_hybrid (PQC): <delayed> OP_CHECKSIGVERIFY <pqDelayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <pqRevocation> OP_CHECKSIG
-/
#guard_msgs in
#script toLocal

/-! ## `to_remote`, a wallet output and the PTLC-claim output (section 4.2) -/

/-- The `to_remote` output (document 3, section 4.2, CT7): the remote
node's payment key alone in an ECC leaf, and with its SHRINCS payment key
in a hybrid leaf. The output of a PTLC-claim transaction (document 4,
PT12) is this tree over the same keys, and the size tables take a wallet
output to be this tree. -/
merkleroot toRemote (remote : P521Key) (remotePqPayment : ShrincsKey) where
  | ecc    to_remote_ecc    => sig remote
  | hybrid to_remote_hybrid => sig remote, sig remotePqPayment

/--
info: leaf to_remote_ecc (ECC): <remote> OP_CHECKSIG
leaf to_remote_hybrid (PQC): <remote> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIG
-/
#guard_msgs in
#script toRemote

/-! ## The offered HTLC output (section 4.4) -/

/--
info: leaf revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf timeout_ecc (ECC): <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf success_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUAL
leaf revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf timeout_hybrid (PQC): <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
leaf success_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUAL
-/
#guard_msgs in
#script offeredHtlc

/-! ## The received HTLC output (section 4.5) -/

/-- The received HTLC output (document 3, section 4.5, HT2). The timeout
leaves are the remote node's after `cltv_expiry`, with no second-level
transaction. The success leaves check the preimage's size and hash first
and then both HTLC keys, so they are spent by the HTLC-success
transaction. The revocation leaves are those of `to_local`. -/
merkleroot receivedHtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (paymentHash revHash : Hash256) (cltvExpiry : LockValue) where
  | ecc    htlc_revoke_ecc         => sig revocation
  | ecc    received_timeout_ecc    => sig remoteHtlc, after cltvExpiry
  | ecc    received_success_ecc    => sha256EqualVerify paymentHash, sig localHtlc, sig remoteHtlc
  | hybrid htlc_revoke_hybrid      => sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid received_timeout_hybrid => sig remoteHtlc, sig remotePqPayment, after cltvExpiry
  | hybrid received_success_hybrid =>
      sha256EqualVerify paymentHash, sig localHtlc, sig localPqHtlc, sig remoteHtlc,
      sig remotePqHtlc

/--
info: leaf htlc_revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf received_timeout_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY <cltvExpiry> OP_CHECKLOCKTIMEVERIFY
leaf received_success_ecc (ECC): OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUALVERIFY <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf htlc_revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf received_timeout_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY <cltvExpiry> OP_CHECKLOCKTIMEVERIFY
leaf received_success_hybrid (PQC): OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUALVERIFY <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
-/
#guard_msgs in
#script receivedHtlc

/-! ## The offered PTLC output (document 4, section 5.1) -/

/-- The offered PTLC output (document 4, section 5.1, PT7 to PT9): the
offered HTLC tree with claim leaves in place of the success leaves. A
claim leaf checks the remote HTLC key first and the local HTLC key last,
the timeout leaf's two keys in the other order. To the script rule a
completed adaptor signature is an ordinary P-521 signature (PT4), so no
leaf holds the point. -/
merkleroot offeredPtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (revHash : Hash256) where
  | ecc    htlc_revoke_ecc             => sig revocation
  | ecc    offered_ptlc_timeout_ecc    => sig localHtlc, sig remoteHtlc
  | ecc    offered_ptlc_claim_ecc      => sig remoteHtlc, sig localHtlc
  | hybrid htlc_revoke_hybrid          =>
      sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid offered_ptlc_timeout_hybrid =>
      sig localHtlc, sig localPqHtlc, sig remoteHtlc, sig remotePqHtlc
  | hybrid offered_ptlc_claim_hybrid   => sig remoteHtlc, sig remotePqPayment, sig localHtlc

/--
info: leaf htlc_revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf offered_ptlc_timeout_ecc (ECC): <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf offered_ptlc_claim_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY <localHtlc> OP_CHECKSIG
leaf htlc_revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf offered_ptlc_timeout_hybrid (PQC): <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
leaf offered_ptlc_claim_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY <localHtlc> OP_CHECKSIG
-/
#guard_msgs in
#script offeredPtlc

/-! ## The received PTLC output (document 4, section 5.2) -/

/-- The received PTLC output (document 4, section 5.2, PT10): the received
HTLC tree with no hash check in the success leaves, which are then the
two-key leaves of an offered timeout. -/
merkleroot receivedPtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (revHash : Hash256) (cltvExpiry : LockValue) where
  | ecc    htlc_revoke_ecc              => sig revocation
  | ecc    received_ptlc_timeout_ecc    => sig remoteHtlc, after cltvExpiry
  | ecc    received_ptlc_success_ecc    => sig localHtlc, sig remoteHtlc
  | hybrid htlc_revoke_hybrid           =>
      sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid received_ptlc_timeout_hybrid => sig remoteHtlc, sig remotePqPayment, after cltvExpiry
  | hybrid received_ptlc_success_hybrid =>
      sig localHtlc, sig localPqHtlc, sig remoteHtlc, sig remotePqHtlc

/--
info: leaf htlc_revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf received_ptlc_timeout_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY <cltvExpiry> OP_CHECKLOCKTIMEVERIFY
leaf received_ptlc_success_ecc (ECC): <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf htlc_revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf received_ptlc_timeout_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY <cltvExpiry> OP_CHECKLOCKTIMEVERIFY
leaf received_ptlc_success_hybrid (PQC): <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
-/
#guard_msgs in
#script receivedPtlc

end PqChain.Script
