import PqChain.Script.Outputs

/-!
  # Witness sizes

  **The base layer is a proposal with no BIP text.**

  Appendix A of the specification computes the size of each witness by hand:
  the signatures, any other stack items, the script and the proof, with their
  length prefixes and the item count. This module restates that method as the
  Lean function `witnessSize`, proves that it is btclean's
  `witnessSerializedSize` on every spend through a leaf (`via_size`), and
  gives the size of each spend as a function of the sizes of its signature
  items. The script length in each function is the length theorem of the
  leaf, and the proof length is the proofs theorem of the tree
  (`PqChain.Script.Outputs`).

  ## What the tables count and what the model requires

  The model's signature item is not always the bare signature
  (`BtcLean.Script.Pq.sigItem`):

  * A SHRINCS item always ends in a hash-type byte (base-layer assumption
    4), so it is one byte longer than the signature.
  * A P-521 item is the 132-byte signature for `SIGHASH_DEFAULT` and 133
    bytes with any other hash type. Rule HT6 has the remote node sign a
    second-level transaction with `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`,
    and rule PT13 has the owner sign the PTLC-claim transaction with it.

  Appendix A counts 132 bytes for every P-521 signature and the bare size
  for every SHRINCS signature. `Spec` evaluates the spend functions on the
  appendix's sizes, and every figure of its witness tables is reproduced
  there by `#guard`. `Model` evaluates the same functions on the sizes of
  the model's items, and its `#guard`s record the figure the model gives for
  each row. The difference in every row is one byte for each SHRINCS
  signature and one byte for each `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`
  P-521 signature, and nothing else. Nothing here is tuned to make the two
  agree.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq

/-- The length of the compact-size prefix of a count or a length. -/
def prefixLen (n : Nat) : Nat := (CompactSize.encode (UInt64.ofNat n)).length

/-- A count or length below 253 takes a one-byte prefix. -/
theorem prefixLen_small {n : Nat} (h : n < 253) : prefixLen n = 1 := by
  have h' : UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  simp [prefixLen, CompactSize.encode, h']

/-- A count or length from 253 to 65,535 takes a three-byte prefix. -/
theorem prefixLen_medium {n : Nat} (h₁ : 253 ≤ n) (h₂ : n < 65536) : prefixLen n = 3 := by
  have hmod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  have ha : ¬ UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', hmod]
    exact Nat.not_lt.mpr h₁
  have hb : UInt64.ofNat n < 2 ^ 16 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', hmod]
    exact h₂
  simp [prefixLen, CompactSize.encode, ha, hb, CompactSize.encodeFixedWidth_length]

/-- **The method of appendix A, section 1.** The size of a witness from the
sizes of its stack items, its script and its proof: the item count, then
each element with its length prefix. -/
def witnessSize (items : List Nat) (script proof : Nat) : Nat :=
  prefixLen (items.length + 2) + (items.map fun n => prefixLen n + n).sum +
    (prefixLen script + script) + (prefixLen proof + proof)

/-- The method is btclean's serialized size of the witness. -/
theorem witnessSerializedSize_eq (items : List (List UInt8)) (script proof : List UInt8) :
    witnessSerializedSize (items ++ [script, proof]) =
      witnessSize (items.map List.length) script.length proof.length := by
  simp [witnessSerializedSize, witnessSize, prefixLen, Function.comp_def]
  omega

/-- **The size of a spend through a leaf.** A witness that spends an output
through a leaf has the size the method gives for its items, the leaf's
script and a proof of that leaf in the tree. -/
theorem via_size {rule : Rule} {d : Output} {wit : List (List UInt8)} {l : Leaf}
    {items : List (List UInt8)} (h : Via rule d wit l items) :
    ∃ n, (l, n) ∈ (d.proofs rule).map (fun p => (p.1, p.2.length)) ∧
      witnessSerializedSize wit = witnessSize (items.map List.length) l.script.length n := by
  obtain ⟨proof, hmem, rfl⟩ := h
  exact ⟨proof.length, List.mem_map.mpr ⟨_, hmem, rfl⟩, witnessSerializedSize_eq ..⟩

/-! ## The size of each spend, from the sizes of its signature items

Arguments are in witness order. The script and proof lengths are those of
the length theorems named in each comment. -/

namespace Size

/-- `funding_ecc` (`FundingKeys.script_lengths`, `FundingKeys.output_proofs`). -/
def fundingEcc (sig : Nat) : Nat := witnessSize [sig] 68 33

/-- `funding_hybrid`. -/
def fundingHybrid (pq2 pq1 sig : Nat) : Nat := witnessSize [pq2, pq1, sig, 66] 137 33

/-- `to_local_delay_ecc` and the second-level delay leaf
(`delayEcc_script_length`, `toLocalOutput_proofs`). -/
def delayEcc (sig : Nat) : Nat := witnessSize [sig] 72 65

/-- `to_local_delay_hybrid`. -/
def delayHybrid (pq sig : Nat) : Nat := witnessSize [pq, sig] 122 65

/-- A revocation through the ECC leaf of `to_local`, of a second-level
output, or of an HTLC or PTLC output (`revokeEcc_script_length`,
`htlcTree_proofs`). -/
def revokeEcc (sig : Nat) : Nat := witnessSize [sig] 68 65

/-- A revocation through the hybrid leaf, with the 32-byte per-commitment
secret. -/
def revokeHybrid (pq sig : Nat) : Nat := witnessSize [pq, sig, 32] 153 65

/-- `to_remote_ecc` (`PaymentKeys.ecc_script_length`). -/
def toRemoteEcc (sig : Nat) : Nat := witnessSize [sig] 68 33

/-- `to_remote_hybrid`. -/
def toRemoteHybrid (pq sig : Nat) : Nat := witnessSize [pq, sig] 118 33

/-- A two-key timeout leaf: `offered_timeout_ecc`, and
`received_ptlc_success_ecc`, which is the same script
(`timeoutEcc_script_length`). -/
def timeoutEcc (remote localSig : Nat) : Nat := witnessSize [remote, localSig] 136 97

/-- `offered_timeout_hybrid` and `received_ptlc_success_hybrid`. -/
def timeoutHybrid (remotePq localPq remote localSig : Nat) : Nat :=
  witnessSize [remotePq, localPq, remote, localSig] 236 97

/-- `offered_success_ecc`, with the 32-byte preimage. -/
def offeredSuccessEcc (sig : Nat) : Nat := witnessSize [sig, 32] 107 97

/-- `offered_success_hybrid`. -/
def offeredSuccessHybrid (pq sig : Nat) : Nat := witnessSize [pq, sig, 32] 157 97

/-- `received_success_ecc`, with the 32-byte preimage. -/
def receivedSuccessEcc (remote localSig : Nat) : Nat :=
  witnessSize [remote, localSig, 32] 175 97

/-- `received_success_hybrid`. -/
def receivedSuccessHybrid (remotePq localPq remote localSig : Nat) : Nat :=
  witnessSize [remotePq, localPq, remote, localSig, 32] 275 97

/-- `received_timeout_ecc`, with a three-byte `cltv_expiry`. -/
def receivedTimeoutEcc (sig : Nat) : Nat := witnessSize [sig] 73 97

/-- `received_timeout_hybrid`. -/
def receivedTimeoutHybrid (pq sig : Nat) : Nat := witnessSize [pq, sig] 123 97

/-- `offered_ptlc_claim_ecc`. -/
def claimEcc (a b : Nat) : Nat := witnessSize [a, b] 136 97

/-- `offered_ptlc_claim_hybrid`. -/
def claimHybrid (pq a b : Nat) : Nat := witnessSize [pq, a, b] 186 97

end Size

/-! ## The signature sizes of appendix A, section 1 -/

/-- A P-521 signature. -/
def p521Sig : Nat := 132

/-- A stateful SHRINCS signature of a balanced tree of depth `d`. -/
def shrincsStateful (d : Nat) : Nat := 531 + (d + 7) / 8 + 16 * d

/-- A funding signature, depth 20. -/
def shrincsFunding : Nat := shrincsStateful 20

/-- A per-commitment HTLC signature, depth 7. -/
def shrincsHtlc : Nat := shrincsStateful 7

/-- A signature of a fixed key that signs rarely, depth 1. -/
def shrincsFixed : Nat := shrincsStateful 1

/-- A stateless SHRINCS signature. -/
def shrincsStateless : Nat := 5777

#guard shrincsFunding == 854
#guard shrincsHtlc == 644
#guard shrincsFixed == 548
#guard shrincsStateful 8 == 660

/-- The virtual bytes of a witness: its size divided by four, rounded up. -/
def vb (n : Nat) : Nat := (n + 3) / 4

/-! ## Appendix A as it counts: bare signatures

Every `#guard` below is a row of appendix A, sections 2 and 5: the witness
total and its virtual bytes. All of them hold, so the appendix's arithmetic
is right for the sizes it assumes. -/

namespace Spec

open Size

/-- A shorthand for the P-521 signature size. -/
local notation "p" => p521Sig

-- Funding output.
#guard fundingEcc p == 237 && vb (fundingEcc p) == 60
#guard fundingHybrid shrincsFunding shrincsFunding p == 2087
#guard vb (fundingHybrid shrincsFunding shrincsFunding p) == 522
#guard fundingHybrid shrincsStateless shrincsFunding p == 7010
#guard vb (fundingHybrid shrincsStateless shrincsFunding p) == 1753
#guard fundingHybrid shrincsStateless shrincsStateless p == 11933
#guard vb (fundingHybrid shrincsStateless shrincsStateless p) == 2984

-- Balance outputs.
#guard delayEcc p == 273 && vb (delayEcc p) == 69
#guard delayHybrid shrincsFixed p == 874 && vb (delayHybrid shrincsFixed p) == 219
#guard toRemoteEcc p == 237 && vb (toRemoteEcc p) == 60
#guard toRemoteHybrid shrincsFixed p == 838 && vb (toRemoteHybrid shrincsFixed p) == 210

-- HTLC spends.
#guard timeoutEcc p p == 502 && vb (timeoutEcc p p) == 126
#guard timeoutHybrid shrincsHtlc shrincsHtlc p p == 1896
#guard vb (timeoutHybrid shrincsHtlc shrincsHtlc p p) == 474
#guard offeredSuccessEcc p == 373 && vb (offeredSuccessEcc p) == 94
#guard offeredSuccessHybrid shrincsFixed p == 974
#guard vb (offeredSuccessHybrid shrincsFixed p) == 244
#guard receivedSuccessEcc p p == 574 && vb (receivedSuccessEcc p p) == 144
#guard receivedSuccessHybrid shrincsHtlc shrincsHtlc p p == 1970
#guard vb (receivedSuccessHybrid shrincsHtlc shrincsHtlc p p) == 493
#guard receivedTimeoutEcc p == 306 && vb (receivedTimeoutEcc p) == 77
#guard receivedTimeoutHybrid shrincsFixed p == 907
#guard vb (receivedTimeoutHybrid shrincsFixed p) == 227

-- Revocation spends.
#guard revokeEcc p == 269 && vb (revokeEcc p) == 68
#guard revokeHybrid shrincsFixed p == 938 && vb (revokeHybrid shrincsFixed p) == 235

-- Spends by a node that has lost a fixed key's counter.
#guard delayHybrid shrincsStateless p == 6103 && vb (delayHybrid shrincsStateless p) == 1526
#guard revokeHybrid shrincsStateless p == 6167
#guard vb (revokeHybrid shrincsStateless p) == 1542
#guard toRemoteHybrid shrincsStateless p == 6067
#guard vb (toRemoteHybrid shrincsStateless p) == 1517
#guard offeredSuccessHybrid shrincsStateless p == 6203
#guard vb (offeredSuccessHybrid shrincsStateless p) == 1551
#guard receivedTimeoutHybrid shrincsStateless p == 6136
#guard vb (receivedTimeoutHybrid shrincsStateless p) == 1534

-- PTLC spends (section 5). The timeout and success rows are `timeoutEcc`
-- and `timeoutHybrid` above, and the received timeout rows are
-- `receivedTimeoutEcc` and `receivedTimeoutHybrid`.
#guard claimEcc p p == 502 && vb (claimEcc p p) == 126
#guard claimHybrid shrincsFixed p p == 1103 && vb (claimHybrid shrincsFixed p p) == 276
#guard claimHybrid shrincsStateless p p == 6332
#guard vb (claimHybrid shrincsStateless p p) == 1583

end Spec

/-! ## The sizes of the model's items

A SHRINCS item is the signature and a hash-type byte. A P-521 item is 132
bytes under `SIGHASH_DEFAULT` and 133 under any other hash type. Each
`#guard` is the model's figure for a row of the appendix. The comment on a
row gives the appendix's figure when the two differ. -/

namespace Model

open Size

/-- A P-521 item under `SIGHASH_DEFAULT`. -/
local notation "p" => p521Sig

/-- A P-521 item with a hash-type byte, as rule HT6 has the remote node
sign a second-level transaction. -/
def p521Flagged : Nat := p521Sig + 1

/-- A SHRINCS item: the signature and its hash-type byte. -/
def item (sig : Nat) : Nat := sig + 1

-- Funding output. The appendix has 237, 2,087, 7,010 and 11,933.
#guard fundingEcc p == 237
#guard fundingHybrid (item shrincsFunding) (item shrincsFunding) p == 2089
#guard fundingHybrid (item shrincsStateless) (item shrincsFunding) p == 7012
#guard fundingHybrid (item shrincsStateless) (item shrincsStateless) p == 11935

-- Balance outputs. The appendix has 273, 874, 237 and 838.
#guard delayEcc p == 273
#guard delayHybrid (item shrincsFixed) p == 875
#guard toRemoteEcc p == 237
#guard toRemoteHybrid (item shrincsFixed) p == 839

-- HTLC spends. The appendix has 502, 1,896, 373, 974, 574, 1,970, 306 and
-- 907. The remote node's P-521 signature on a second-level transaction is
-- `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` (HT6), 133 bytes.
#guard timeoutEcc p521Flagged p == 503
#guard timeoutHybrid (item shrincsHtlc) (item shrincsHtlc) p521Flagged p == 1899
#guard offeredSuccessEcc p == 373
#guard offeredSuccessHybrid (item shrincsFixed) p == 975
#guard receivedSuccessEcc p521Flagged p == 575
#guard receivedSuccessHybrid (item shrincsHtlc) (item shrincsHtlc) p521Flagged p == 1973
#guard receivedTimeoutEcc p == 306
#guard receivedTimeoutHybrid (item shrincsFixed) p == 908

-- Revocation spends. The appendix has 269 and 938.
#guard revokeEcc p == 269
#guard revokeHybrid (item shrincsFixed) p == 939

-- Stateless spends. The appendix has 6,103, 6,167, 6,067, 6,203 and 6,136.
#guard delayHybrid (item shrincsStateless) p == 6104
#guard revokeHybrid (item shrincsStateless) p == 6168
#guard toRemoteHybrid (item shrincsStateless) p == 6068
#guard offeredSuccessHybrid (item shrincsStateless) p == 6204
#guard receivedTimeoutHybrid (item shrincsStateless) p == 6137

-- PTLC claim. The appendix has 502, 1,103 and 6,332. The owner's P-521
-- signature on the PTLC-claim transaction is
-- `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` (PT13), 133 bytes.
#guard claimEcc p p521Flagged == 503
#guard claimHybrid (item shrincsFixed) p p521Flagged == 1105
#guard claimHybrid (item shrincsStateless) p p521Flagged == 6334

end Model

end PqChain.Script
