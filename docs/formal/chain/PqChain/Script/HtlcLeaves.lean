import PqChain.Script.Spend

/-!
  # The leaves of the HTLC and PTLC outputs

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The leaves of document 3, sections 4.4 and 4.5, and of document 4,
  sections 5.1 and 5.2, as LeanScript terms, each with its script length for
  every choice of keys and the stacks it accepts. Several leaves of the
  specification are the same script over the same keys, and are one
  definition here:

  | Definition | Leaves of the specification |
  |---|---|
  | `timeoutEcc` | `offered_timeout_ecc`, `offered_ptlc_timeout_ecc`, `received_ptlc_success_ecc` |
  | `timeoutHybrid` | `offered_timeout_hybrid`, `offered_ptlc_timeout_hybrid`, `received_ptlc_success_hybrid` |
  | `offeredSuccessEcc`, `offeredSuccessHybrid` | `offered_success_ecc`, `offered_success_hybrid` |
  | `receivedTimeoutEcc`, `receivedTimeoutHybrid` | `received_timeout_ecc`, `received_timeout_hybrid`, and the PTLC leaves of the same scripts |
  | `receivedSuccessEcc`, `receivedSuccessHybrid` | `received_success_ecc`, `received_success_hybrid` |
  | `claimEcc`, `claimHybrid` | `offered_ptlc_claim_ecc`, `offered_ptlc_claim_hybrid` |
  | `revokeEcc`, `revokeHybrid` | `htlc_revoke_ecc`, `htlc_revoke_hybrid`, which are the `to_local` revocation leaves |

  To the script rule a completed adaptor signature is an ordinary P-521
  signature (rule PT4), so the PTLC leaves are plain signature checks. The
  point lock is not modelled here.

  The lock-time leaves end in `OP_CHECKLOCKTIMEVERIFY`, which leaves its
  operand as the script's result, so they can be spent only for a
  `cltv_expiry` other than zero. The theorems carry that condition.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq

namespace CommitKeys

variable (k : CommitKeys) (hash : Digest) (expiry : LockTime)

/-- `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG` in
an ECC leaf. -/
def timeoutEcc : Pq.Leaf := ⟨.ecc, [k.localHtlc.verify], k.remoteHtlc.check⟩

/-- The two HTLC keys, each followed by its per-commitment SHRINCS key, in a
PQC leaf. -/
def timeoutHybrid : Pq.Leaf :=
  ⟨.pqc, [k.localHtlc.verify, k.localPqHtlc.verify, k.remoteHtlc.verify], k.remotePqHtlc.check⟩

/-- `offered_success_ecc`. -/
def offeredSuccessEcc : Pq.Leaf :=
  ⟨.ecc, [k.remoteHtlc.verify], Tail.sizedHash hash.1 hash.2⟩

/-- `offered_success_hybrid`. -/
def offeredSuccessHybrid : Pq.Leaf :=
  ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify], Tail.sizedHash hash.1 hash.2⟩

/-- `received_timeout_ecc`. -/
def receivedTimeoutEcc : Pq.Leaf :=
  ⟨.ecc, [k.remoteHtlc.verify], Tail.lock false expiry.1 expiry.2⟩

/-- `received_timeout_hybrid`. -/
def receivedTimeoutHybrid : Pq.Leaf :=
  ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify], Tail.lock false expiry.1 expiry.2⟩

/-- `received_success_ecc`. -/
def receivedSuccessEcc : Pq.Leaf :=
  ⟨.ecc, [Frag.sizedHashVerify .sha256 hash.1 ((Nat.le_of_eq hash.2).trans (by decide)), k.localHtlc.verify],
    k.remoteHtlc.check⟩

/-- `received_success_hybrid`. -/
def receivedSuccessHybrid : Pq.Leaf :=
  ⟨.pqc, [Frag.sizedHashVerify .sha256 hash.1 ((Nat.le_of_eq hash.2).trans (by decide)), k.localHtlc.verify,
      k.localPqHtlc.verify, k.remoteHtlc.verify],
    k.remotePqHtlc.check⟩

/-- `offered_ptlc_claim_ecc`: the two HTLC keys in the other order (PT8). -/
def claimEcc : Pq.Leaf := ⟨.ecc, [k.remoteHtlc.verify], k.localHtlc.check⟩

/-- `offered_ptlc_claim_hybrid` (PT9). -/
def claimHybrid : Pq.Leaf :=
  ⟨.pqc, [k.remoteHtlc.verify, k.remotePqPayment.verify], k.localHtlc.check⟩

/-- `htlc_revoke_ecc`, the script of `to_local_revoke_ecc`. -/
abbrev revokeEcc : Pq.Leaf := k.toLocal.revokeEcc

/-- `htlc_revoke_hybrid`, the script of `to_local_revoke_hybrid`. -/
abbrev revokeHybrid : Pq.Leaf := k.toLocal.revokeHybrid

/-! ## Script lengths -/

/-- The ECC two-key leaf is 136 bytes. -/
theorem timeoutEcc_script_length : k.timeoutEcc.script.length = 136 := by
  simp [timeoutEcc, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.p521, Tail.sig, Frag.p521,
    Frag.sigVerify, encodeTokens_length, pushToken, sigToken, k.localHtlc.2, k.remoteHtlc.2]

/-- The hybrid two-key leaf is 236 bytes. -/
theorem timeoutHybrid_script_length : k.timeoutHybrid.script.length = 236 := by
  simp [timeoutHybrid, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.shrincs, Tail.sig,
    Frag.p521, Frag.shrincs, Frag.sigVerify, encodeTokens_length, pushToken, sigToken,
    k.localHtlc.2, k.remoteHtlc.2, k.localPqHtlc.2, k.remotePqHtlc.2]

/-- `offered_success_ecc` is 107 bytes. -/
theorem offeredSuccessEcc_script_length : (k.offeredSuccessEcc hash).script.length = 107 := by
  simp [offeredSuccessEcc, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.sizedHash,
    Tail.ofCond, Cond.tokens, Prim.spec, Prim.tokens, Frag.p521, Frag.sigVerify,
    encodeTokens_length, pushToken, opToken, sigToken, k.remoteHtlc.2, hash.2]

/-- `offered_success_hybrid` is 157 bytes. -/
theorem offeredSuccessHybrid_script_length :
    (k.offeredSuccessHybrid hash).script.length = 157 := by
  simp [offeredSuccessHybrid, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.sizedHash,
    Tail.ofCond, Cond.tokens, Prim.spec, Prim.tokens, Frag.p521, Frag.shrincs, Frag.sigVerify,
    encodeTokens_length, pushToken, opToken, sigToken, k.remoteHtlc.2, k.remotePqPayment.2,
    hash.2]

/-- `received_timeout_ecc` is 73 bytes when `cltv_expiry` is a three-byte
number. -/
theorem receivedTimeoutEcc_script_length (hlo : 32768 ≤ expiry.1) (hhi : expiry.1 < 8388608) :
    (k.receivedTimeoutEcc expiry).script.length = 73 := by
  simp [receivedTimeoutEcc, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.lock, Frag.p521,
    Frag.sigVerify, encodeTokens_length, pushToken, sigToken, k.remoteHtlc.2,
    pushNum_data_length_three hlo hhi]

/-- `received_timeout_hybrid` is 123 bytes when `cltv_expiry` is a
three-byte number. -/
theorem receivedTimeoutHybrid_script_length (hlo : 32768 ≤ expiry.1)
    (hhi : expiry.1 < 8388608) : (k.receivedTimeoutHybrid expiry).script.length = 123 := by
  simp [receivedTimeoutHybrid, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.lock, Frag.p521,
    Frag.shrincs, Frag.sigVerify, encodeTokens_length, pushToken, sigToken, k.remoteHtlc.2,
    k.remotePqPayment.2, pushNum_data_length_three hlo hhi]

/-- `received_success_ecc` is 175 bytes. -/
theorem receivedSuccessEcc_script_length : (k.receivedSuccessEcc hash).script.length = 175 := by
  simp [receivedSuccessEcc, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.p521, Tail.sig,
    Frag.sizedHashVerify, sizeTokens, Frag.p521, Frag.sigVerify, encodeTokens_length, pushToken,
    opToken, sigToken, k.localHtlc.2, k.remoteHtlc.2, hash.2]

/-- `received_success_hybrid` is 275 bytes. -/
theorem receivedSuccessHybrid_script_length :
    (k.receivedSuccessHybrid hash).script.length = 275 := by
  simp [receivedSuccessHybrid, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.shrincs,
    Tail.sig, Frag.sizedHashVerify, sizeTokens, Frag.p521, Frag.shrincs, Frag.sigVerify,
    encodeTokens_length, pushToken, opToken, sigToken, k.localHtlc.2, k.remoteHtlc.2,
    k.localPqHtlc.2, k.remotePqHtlc.2, hash.2]

/-- `offered_ptlc_claim_ecc` is 136 bytes. -/
theorem claimEcc_script_length : k.claimEcc.script.length = 136 := by
  simp [claimEcc, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.p521, Tail.sig, Frag.p521,
    Frag.sigVerify, encodeTokens_length, pushToken, sigToken, k.localHtlc.2, k.remoteHtlc.2]

/-- `offered_ptlc_claim_hybrid` is 186 bytes. -/
theorem claimHybrid_script_length : k.claimHybrid.script.length = 186 := by
  simp [claimHybrid, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.p521, Tail.sig, Frag.p521,
    Frag.shrincs, Frag.sigVerify, encodeTokens_length, pushToken, sigToken, k.localHtlc.2,
    k.remoteHtlc.2, k.remotePqPayment.2]

/-- `htlc_revoke_ecc` is 68 bytes. -/
theorem revokeEcc_script_length : k.revokeEcc.script.length = 68 :=
  k.toLocal.revokeEcc_script_length

/-- `htlc_revoke_hybrid` is 153 bytes. -/
theorem revokeHybrid_script_length : k.revokeHybrid.script.length = 153 :=
  k.toLocal.revokeHybrid_script_length

/-! ## The stacks each leaf accepts (top of the stack first) -/

variable {k hash expiry}

/-- The ECC two-key leaf accepts exactly two items, from the top: one signed
for the local HTLC key and one for the remote HTLC key. -/
theorem timeoutEcc_eval {env : Env} {w : List (List UInt8)} :
    k.timeoutEcc.Eval env w ↔
      ∃ sl sr, w = [sl, sr] ∧ Signed env sl k.localHtlc.1 ∧ Signed env sr k.remoteHtlc.1 := by
  constructor
  · intro h
    obtain ⟨sl, wr, rfl, hl, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨sr, rfl, hr⟩ := Leaf.eval_signed_nil.mp h
    exact ⟨sl, sr, rfl, hl, hr⟩
  · rintro ⟨sl, sr, rfl, hl, hr⟩
    exact Leaf.eval_signed_cons.mpr ⟨sl, _, rfl, hl, Leaf.eval_signed_nil.mpr ⟨sr, rfl, hr⟩⟩

/-- The hybrid two-key leaf accepts exactly four items, from the top: signed
for the local HTLC key, the local per-commitment SHRINCS key, the remote HTLC
key and the remote per-commitment SHRINCS key. -/
theorem timeoutHybrid_eval {env : Env} {w : List (List UInt8)} :
    k.timeoutHybrid.Eval env w ↔
      ∃ sl pl sr pr, w = [sl, pl, sr, pr] ∧ Signed env sl k.localHtlc.1 ∧
        Signed env pl k.localPqHtlc.1 ∧ Signed env sr k.remoteHtlc.1 ∧
        Signed env pr k.remotePqHtlc.1 := by
  constructor
  · intro h
    obtain ⟨sl, wr, rfl, hl, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨pl, wr, rfl, hpl, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨sr, wr, rfl, hr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨pr, rfl, hpr⟩ := Leaf.eval_signed_nil.mp h
    exact ⟨sl, pl, sr, pr, rfl, hl, hpl, hr, hpr⟩
  · rintro ⟨sl, pl, sr, pr, rfl, hl, hpl, hr, hpr⟩
    exact Leaf.eval_signed_cons.mpr ⟨sl, _, rfl, hl,
      Leaf.eval_signed_cons.mpr ⟨pl, _, rfl, hpl,
        Leaf.eval_signed_cons.mpr ⟨sr, _, rfl, hr, Leaf.eval_signed_nil.mpr ⟨pr, rfl, hpr⟩⟩⟩⟩

/-- `offered_success_ecc` accepts exactly two items, from the top: one
signed for the remote HTLC key and a 32-byte preimage of the payment
hash. -/
theorem offeredSuccessEcc_eval {env : Env} {w : List (List UInt8)} :
    (k.offeredSuccessEcc hash).Eval env w ↔
      ∃ sr x, w = [sr, x] ∧ Signed env sr k.remoteHtlc.1 ∧ x.length = 32 ∧
        Sha256.sha256 x = hash.1 := by
  constructor
  · intro h
    obtain ⟨sr, wr, rfl, hr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨x, rfl, hx, hd⟩ := Leaf.eval_sizedHash_nil.mp h
    exact ⟨sr, x, rfl, hr, hx, hd⟩
  · rintro ⟨sr, x, rfl, hr, hx, hd⟩
    exact Leaf.eval_signed_cons.mpr ⟨sr, _, rfl, hr, Leaf.eval_sizedHash_nil.mpr ⟨x, rfl, hx, hd⟩⟩

/-- `offered_success_hybrid` accepts exactly three items, from the top: one
signed for the remote HTLC key, one for the remote post-quantum payment key,
and a 32-byte preimage of the payment hash. -/
theorem offeredSuccessHybrid_eval {env : Env} {w : List (List UInt8)} :
    (k.offeredSuccessHybrid hash).Eval env w ↔
      ∃ sr pr x, w = [sr, pr, x] ∧ Signed env sr k.remoteHtlc.1 ∧
        Signed env pr k.remotePqPayment.1 ∧ x.length = 32 ∧ Sha256.sha256 x = hash.1 := by
  constructor
  · intro h
    obtain ⟨sr, wr, rfl, hr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨pr, wr, rfl, hpr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨x, rfl, hx, hd⟩ := Leaf.eval_sizedHash_nil.mp h
    exact ⟨sr, pr, x, rfl, hr, hpr, hx, hd⟩
  · rintro ⟨sr, pr, x, rfl, hr, hpr, hx, hd⟩
    exact Leaf.eval_signed_cons.mpr ⟨sr, _, rfl, hr,
      Leaf.eval_signed_cons.mpr ⟨pr, _, rfl, hpr,
        Leaf.eval_sizedHash_nil.mpr ⟨x, rfl, hx, hd⟩⟩⟩

/-- `received_timeout_ecc` accepts exactly one item signed for the remote
HTLC key, when the expiry is not zero and the spend's lock time has reached
it. -/
theorem receivedTimeoutEcc_eval {env : Env} {w : List (List UInt8)} :
    (k.receivedTimeoutEcc expiry).Eval env w ↔
      ∃ sr, w = [sr] ∧ Signed env sr k.remoteHtlc.1 ∧ expiry.1 ≠ 0 ∧
        env.lockTimeOk expiry.1 = true := by
  constructor
  · intro h
    obtain ⟨sr, wr, rfl, hr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨rfl, hd, hok⟩ := Pq.Leaf.eval_lock_nil.mp h
    exact ⟨sr, rfl, hr, hd, hok⟩
  · rintro ⟨sr, rfl, hr, hd, hok⟩
    exact Leaf.eval_signed_cons.mpr ⟨sr, _, rfl, hr, Pq.Leaf.eval_lock_nil.mpr ⟨rfl, hd, hok⟩⟩

/-- `received_timeout_hybrid` accepts exactly two items, from the top: one
signed for the remote HTLC key and one for the remote post-quantum payment
key, when the expiry is not zero and the spend's lock time has reached
it. -/
theorem receivedTimeoutHybrid_eval {env : Env} {w : List (List UInt8)} :
    (k.receivedTimeoutHybrid expiry).Eval env w ↔
      ∃ sr pr, w = [sr, pr] ∧ Signed env sr k.remoteHtlc.1 ∧
        Signed env pr k.remotePqPayment.1 ∧ expiry.1 ≠ 0 ∧
        env.lockTimeOk expiry.1 = true := by
  constructor
  · intro h
    obtain ⟨sr, wr, rfl, hr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨pr, wr, rfl, hpr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨rfl, hd, hok⟩ := Pq.Leaf.eval_lock_nil.mp h
    exact ⟨sr, pr, rfl, hr, hpr, hd, hok⟩
  · rintro ⟨sr, pr, rfl, hr, hpr, hd, hok⟩
    exact Leaf.eval_signed_cons.mpr ⟨sr, _, rfl, hr,
      Leaf.eval_signed_cons.mpr ⟨pr, _, rfl, hpr, Pq.Leaf.eval_lock_nil.mpr ⟨rfl, hd, hok⟩⟩⟩

/-- `received_success_ecc` accepts exactly three items, from the top: a
32-byte preimage of the payment hash, one item signed for the local HTLC key
and one for the remote HTLC key. -/
theorem receivedSuccessEcc_eval {env : Env} {w : List (List UInt8)} :
    (k.receivedSuccessEcc hash).Eval env w ↔
      ∃ x sl sr, w = [x, sl, sr] ∧ x.length = 32 ∧ Sha256.sha256 x = hash.1 ∧
        Signed env sl k.localHtlc.1 ∧ Signed env sr k.remoteHtlc.1 := by
  constructor
  · intro h
    obtain ⟨x, wr, rfl, hx, hd, h⟩ := Leaf.eval_sizedHashVerify_cons.mp h
    obtain ⟨sl, wr, rfl, hl, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨sr, rfl, hr⟩ := Leaf.eval_signed_nil.mp h
    exact ⟨x, sl, sr, rfl, hx, hd, hl, hr⟩
  · rintro ⟨x, sl, sr, rfl, hx, hd, hl, hr⟩
    exact Leaf.eval_sizedHashVerify_cons.mpr ⟨x, _, rfl, hx, hd,
      Leaf.eval_signed_cons.mpr ⟨sl, _, rfl, hl, Leaf.eval_signed_nil.mpr ⟨sr, rfl, hr⟩⟩⟩

/-- `received_success_hybrid` accepts exactly five items, from the top: a
32-byte preimage of the payment hash, then items signed for the local HTLC
key, the local per-commitment SHRINCS key, the remote HTLC key and the remote
per-commitment SHRINCS key. -/
theorem receivedSuccessHybrid_eval {env : Env} {w : List (List UInt8)} :
    (k.receivedSuccessHybrid hash).Eval env w ↔
      ∃ x sl pl sr pr, w = [x, sl, pl, sr, pr] ∧ x.length = 32 ∧
        Sha256.sha256 x = hash.1 ∧ Signed env sl k.localHtlc.1 ∧
        Signed env pl k.localPqHtlc.1 ∧ Signed env sr k.remoteHtlc.1 ∧
        Signed env pr k.remotePqHtlc.1 := by
  constructor
  · intro h
    obtain ⟨x, wr, rfl, hx, hd, h⟩ := Leaf.eval_sizedHashVerify_cons.mp h
    obtain ⟨sl, wr, rfl, hl, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨pl, wr, rfl, hpl, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨sr, wr, rfl, hr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨pr, rfl, hpr⟩ := Leaf.eval_signed_nil.mp h
    exact ⟨x, sl, pl, sr, pr, rfl, hx, hd, hl, hpl, hr, hpr⟩
  · rintro ⟨x, sl, pl, sr, pr, rfl, hx, hd, hl, hpl, hr, hpr⟩
    exact Leaf.eval_sizedHashVerify_cons.mpr ⟨x, _, rfl, hx, hd,
      Leaf.eval_signed_cons.mpr ⟨sl, _, rfl, hl,
        Leaf.eval_signed_cons.mpr ⟨pl, _, rfl, hpl,
          Leaf.eval_signed_cons.mpr ⟨sr, _, rfl, hr,
            Leaf.eval_signed_nil.mpr ⟨pr, rfl, hpr⟩⟩⟩⟩⟩

/-- `offered_ptlc_claim_ecc` accepts exactly two items, from the top: one
signed for the remote HTLC key and one for the local HTLC key. -/
theorem claimEcc_eval {env : Env} {w : List (List UInt8)} :
    k.claimEcc.Eval env w ↔
      ∃ sr sl, w = [sr, sl] ∧ Signed env sr k.remoteHtlc.1 ∧ Signed env sl k.localHtlc.1 := by
  constructor
  · intro h
    obtain ⟨sr, wr, rfl, hr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨sl, rfl, hl⟩ := Leaf.eval_signed_nil.mp h
    exact ⟨sr, sl, rfl, hr, hl⟩
  · rintro ⟨sr, sl, rfl, hr, hl⟩
    exact Leaf.eval_signed_cons.mpr ⟨sr, _, rfl, hr, Leaf.eval_signed_nil.mpr ⟨sl, rfl, hl⟩⟩

/-- `offered_ptlc_claim_hybrid` accepts exactly three items, from the top:
signed for the remote HTLC key, the remote post-quantum payment key and the
local HTLC key. -/
theorem claimHybrid_eval {env : Env} {w : List (List UInt8)} :
    k.claimHybrid.Eval env w ↔
      ∃ sr pr sl, w = [sr, pr, sl] ∧ Signed env sr k.remoteHtlc.1 ∧
        Signed env pr k.remotePqPayment.1 ∧ Signed env sl k.localHtlc.1 := by
  constructor
  · intro h
    obtain ⟨sr, wr, rfl, hr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨pr, wr, rfl, hpr, h⟩ := Leaf.eval_signed_cons.mp h
    obtain ⟨sl, rfl, hl⟩ := Leaf.eval_signed_nil.mp h
    exact ⟨sr, pr, sl, rfl, hr, hpr, hl⟩
  · rintro ⟨sr, pr, sl, rfl, hr, hpr, hl⟩
    exact Leaf.eval_signed_cons.mpr ⟨sr, _, rfl, hr,
      Leaf.eval_signed_cons.mpr ⟨pr, _, rfl, hpr, Leaf.eval_signed_nil.mpr ⟨sl, rfl, hl⟩⟩⟩

/-- `htlc_revoke_ecc` accepts exactly one item signed for the revocation
key. -/
theorem revokeEcc_eval {env : Env} {w : List (List UInt8)} :
    k.revokeEcc.Eval env w ↔ ∃ sig, w = [sig] ∧ Signed env sig k.revocation.1 :=
  Leaf.eval_signed_nil

/-- `htlc_revoke_hybrid` accepts exactly three items, from the top: one
signed for the revocation key, a preimage of the per-commitment hash, and
one signed for the remote post-quantum revocation key. -/
theorem revokeHybrid_eval {env : Env} {w : List (List UInt8)} :
    k.revokeHybrid.Eval env w ↔
      ∃ sig x pq, w = [sig, x, pq] ∧ Signed env sig k.revocation.1 ∧
        Sha256.sha256 x = k.perCommitmentHash.1 ∧ Signed env pq k.remotePqRevocation.1 := by
  rw [revokeHybrid, LeanScript.Examples.ToLocal.revokeHybrid_eval]
  simp only [Signed, toLocal, and_assoc]

end CommitKeys

end PqChain.Script
