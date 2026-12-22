import PqChain.Props.Built
import PqChain.Script.HtlcLeaves

/-!
  # When the satisfier succeeds

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  `PqChain.Tx.Build` proves the satisfier sound: a witness it returns is
  accepted. This module proves the converse the step theorems need: for
  each leaf of the channel's trees, the satisfier returns a witness when
  the material can sign for every key the leaf checks, holds a preimage for
  every hash lock, and the spend meets the leaf's lock time. Every item it
  returns, and the leaf's script, has fewer than `2 ^ 64` bytes, the bound
  a witness stack's counts need.

  | Name | What it says |
  |---|---|
  | `Able env m key` | the material's item for the key is non-empty, accepted under the key, and fits a witness |
  | `Opens m digest` | the material holds a 32-byte SHA-256 preimage of the digest |
  | `Small m` | every secret the material holds fits a witness |
  | `Ready l env m` | the satisfier returns stack items for the leaf, they fit, and they leave room for the leaf's peak |
  | `satisfy_ready` | a leaf whose verify fragments each give one item and whose last fragment gives at most one is ready |
  | `leafWitness_ready` | the builder's witness for index `i` of a tree is returned, when the leaf there is ready, enabled and has a script that fits |
  | `CommitKeys.*_ready`, `PaymentKeys.*_ready` | the conditions under which each leaf of the channel is ready |
  | `CommitKeys.*_script_short` | each leaf's script fits a witness count |

  The satisfier asks the material for one item per key, so `Able` is a
  property of the material at one spend and one leaf. Who holds such
  material is `PqChain.Know.View`.
-/

namespace PqChain.Know

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script
  PqChain.Tx

/-- An item fits a witness: fewer than `2 ^ 64` bytes, the bound of a
CompactSize count. -/
abbrev Short (x : List UInt8) : Prop := x.length < 2 ^ 64

/-- **The material can sign for a key** under the answers of a spend: the
item it returns for the key is non-empty, accepted under the key, and fits
a witness. -/
def Able (env : Env) (m : Material) (key : List UInt8) : Prop :=
  ∃ sig, m.signature key = some sig ∧ Signed env sig key ∧ Short sig

/-- **The material holds a preimage**: a 32-byte secret whose SHA-256 is the
digest. -/
def Opens (m : Material) (digest : List UInt8) : Prop :=
  ∃ x ∈ m.preimages, x.length = 32 ∧ Sha256.sha256 x = digest

/-- Every secret the material holds fits a witness. -/
def Small (m : Material) : Prop := ∀ x ∈ m.preimages, Short x

/-- A verify fragment's satisfier returns one item, which fits. -/
def One (f : Frag) (env : Env) (m : Material) : Prop :=
  ∃ x, f.satisfy env m = some [x] ∧ Short x

/-- A final fragment's satisfier returns at most one item, which fits. -/
def TailOk (t : Tail) (env : Env) (m : Material) : Prop :=
  ∃ w, t.satisfy env m = some w ∧ w.length ≤ 1 ∧ ∀ x ∈ w, Short x

/-- **A leaf is ready**: its satisfier returns stack items, each fits, and
they leave room on the stack for the leaf's peak. -/
def Ready (l : Leaf) (env : Env) (m : Material) : Prop :=
  ∃ w, l.satisfy env m = some w ∧ w.length + l.peak ≤ 1000 ∧ ∀ x ∈ w, Short x

variable {env : Env} {m : Material}

/-! ## Fragments -/

/-- `<key> OP_CHECKSIGVERIFY` gives one item when the material can sign. -/
theorem one_sigVerify {key : List UInt8} {hk : key.length ≤ 75} {hne : key ≠ []}
    (h : Able env m key) : One (Frag.sigVerify key hk hne) env m := by
  obtain ⟨sig, hs, ⟨hne', hok⟩, hfit⟩ := h
  exact ⟨sig, by simp [Frag.sigVerify, hs, hne', hok], hfit⟩

/-- `<key> OP_CHECKSIGVERIFY` for a P-521 key. -/
theorem one_p521 {key : List UInt8} {hk : key.length = 66} (h : Able env m key) :
    One (Frag.p521 key hk) env m :=
  one_sigVerify h

/-- `<key> OP_CHECKSIGVERIFY` for a SHRINCS key. -/
theorem one_shrincs {key : List UInt8} {hk : key.length = 48} (h : Able env m key) :
    One (Frag.shrincs key hk) env m :=
  one_sigVerify h

/-- `<key> OP_CHECKSIGVERIFY` for a P-521 key of a tree. -/
theorem one_p521Key {k : P521Key} (h : Able env m k.1) : One k.verify env m :=
  one_sigVerify h

/-- `<key> OP_CHECKSIGVERIFY` for a SHRINCS key of a tree. -/
theorem one_shrincsKey {k : ShrincsKey} (h : Able env m k.1) : One k.verify env m :=
  one_sigVerify h

/-- `OP_SHA256 <digest> OP_EQUALVERIFY` gives one item when the material holds
a preimage, of any length, and every secret it holds fits. -/
theorem one_hashVerify {digest : List UInt8} {hd : digest.length ≤ 75} (hs : Small m)
    (h : ∃ x ∈ m.preimages, Sha256.sha256 x = digest) :
    One (Frag.hashVerify .sha256 digest hd) env m := by
  obtain ⟨x, hx, hd'⟩ := h
  have hsome : (m.preimages.find? fun x => HashFn.apply .sha256 x == digest).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, hx, by simp [HashFn.apply, hd']⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨y, by simp [Frag.hashVerify, hy], hs y (List.mem_of_find?_eq_some hy)⟩

/-- The sized hash lock gives one 32-byte item when the material holds a
32-byte preimage. -/
theorem one_sizedHashVerify {digest : List UInt8} {hd : digest.length ≤ 75}
    (h : Opens m digest) : One (Frag.sizedHashVerify .sha256 digest hd) env m := by
  obtain ⟨x, hx, hl, hd'⟩ := h
  have hsome :
      (m.preimages.find? fun x => x.length == 32 && HashFn.apply .sha256 x == digest).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, hx, by simp [HashFn.apply, hl, hd']⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hy32 := List.find?_some hy
  simp only [Bool.and_eq_true, beq_iff_eq] at hy32
  exact ⟨y, by simp [Frag.sizedHashVerify, hy], show y.length < 2 ^ 64 by rw [hy32.1]; decide⟩

/-- `<key> OP_CHECKSIG` as the last fragment gives one item when the material
can sign. -/
theorem tailOk_sig {key : List UInt8} {hk : key.length ≤ 75} {hne : key ≠ []}
    (h : Able env m key) : TailOk (Tail.sig key hk hne) env m := by
  obtain ⟨sig, hs, ⟨hne', hok⟩, hfit⟩ := h
  exact ⟨[sig], by simp [Tail.sig, hs, hne', hok], by simp, by simpa using hfit⟩

/-- `<key> OP_CHECKSIG` for a P-521 key. -/
theorem tailOk_p521 {key : List UInt8} {hk : key.length = 66} (h : Able env m key) :
    TailOk (Tail.p521 key hk) env m :=
  tailOk_sig h

/-- `<key> OP_CHECKSIG` for a SHRINCS key. -/
theorem tailOk_shrincs {key : List UInt8} {hk : key.length = 48} (h : Able env m key) :
    TailOk (Tail.shrincs key hk) env m :=
  tailOk_sig h

/-- `<key> OP_CHECKSIG` for a P-521 key of a tree. -/
theorem tailOk_p521Key {k : P521Key} (h : Able env m k.1) : TailOk k.check env m :=
  tailOk_sig h

/-- `<key> OP_CHECKSIG` for a SHRINCS key of a tree. -/
theorem tailOk_shrincsKey {k : ShrincsKey} (h : Able env m k.1) : TailOk k.check env m :=
  tailOk_sig h

/-- A lock-time ending gives no item when the spend meets the lock and the
lock is not zero. -/
theorem tailOk_lock {csv : Bool} {n : Nat} {hn : n < 2 ^ 31}
    (hok : (if csv then env.sequenceOk n else env.lockTimeOk n) = true) (h0 : n ≠ 0) :
    TailOk (Tail.lock csv n hn) env m := by
  refine ⟨[], ?_, by simp, by simp⟩
  cases csv <;> simp_all [Tail.lock]

/-- The sized hash lock as the last fragment gives one 32-byte item when the
material holds a 32-byte preimage. -/
theorem tailOk_sizedHash {digest : List UInt8} {hd : digest.length = 32} (h : Opens m digest) :
    TailOk (PqChain.Script.Tail.sizedHash digest hd) env m := by
  obtain ⟨x, hx, hl, hd'⟩ := h
  have hsome :
      (m.preimages.find? fun x => x.length == 32 && HashFn.apply .sha256 x == digest).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, hx, by simp [HashFn.apply, hl, hd']⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hy32 := List.find?_some hy
  simp only [Bool.and_eq_true, beq_iff_eq] at hy32
  refine ⟨[y], ?_, by simp, by simp [hy32.1]⟩
  simp [PqChain.Script.Tail.sizedHash, Tail.ofCond, Cond.satisfy, Prim.spec, Prim.satisfy, hy]

/-! ## Leaves -/

/-- Verify fragments that each give one item give one item each. -/
theorem bodySatisfy_one :
    ∀ {fs : List Frag}, (∀ f ∈ fs, One f env m) →
      ∃ w, bodySatisfy env m fs = some w ∧ w.length = fs.length ∧ ∀ x ∈ w, Short x
  | [], _ => ⟨[], rfl, rfl, by simp⟩
  | f :: fs, h => by
    obtain ⟨x, hx, hfx⟩ := h f (List.mem_cons_self ..)
    obtain ⟨w, hw, hl, hf⟩ := bodySatisfy_one (fs := fs) fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨x :: w, by simp [bodySatisfy, hx, hw], by simp [hl], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hfx
    · exact hf y hy

/-- **A leaf is ready** when each verify fragment gives one item, the last
fragment gives at most one, and the items and the peak fit the stack. -/
theorem satisfy_ready {l : Leaf} (hb : ∀ f ∈ l.body, One f env m) (ht : TailOk l.last env m)
    (hroom : l.body.length + 1 + l.peak ≤ 1000) : Ready l env m := by
  obtain ⟨wb, hwb, hlb, hfb⟩ := bodySatisfy_one hb
  obtain ⟨wl, hwl, hll, hfl⟩ := ht
  refine ⟨wb ++ wl, by simp [Leaf.satisfy, hwb, hwl], by simp; omega, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hfb x hx
  · exact hfl x hx

/-! ## The builder's witness -/

/-- **The builder returns a witness** for index `i` of a tree when the leaf
there is not a disabled ECC leaf and is ready under the spend's answers,
and every item of that witness fits: the stack items, the leaf's script and
its proof. -/
theorem leafWitness_ready {rule : Rule} {d : Output} {i : Nat}
    {material : SpendContext → Leaf → Material} {ctx : SpendContext} {l : Leaf}
    {proof : List UInt8} (hget : (d.proofs rule)[i]? = some (l, proof))
    (hen : ¬ (l.kind = .ecc ∧ rule.eccDisabled = true))
    (hr : Ready l (Output.leafEnv rule ctx l) (material ctx l)) (hscript : Short l.script)
    (hproof : Short proof) :
    ∃ wit, leafWitness rule d i material ctx = some wit ∧ wit ≠ [] ∧ ∀ x ∈ wit, Short x := by
  obtain ⟨w, hw, hroom, hfit⟩ := hr
  refine ⟨Output.witness w l proof, ?_, by simp [Output.witness], ?_⟩
  · unfold leafWitness
    simp [hget, hen, hw, hroom]
  · intro x hx
    simp only [Output.witness, List.mem_append, List.mem_reverse, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hfit x hx
    · exact hscript
    · exact hproof

/-- No verify fragment, no item. -/
theorem one_nil : ∀ f ∈ ([] : List Frag), One f env m := by simp

/-- One more verify fragment that gives one item. -/
theorem one_cons {f : Frag} {fs : List Frag} (h : One f env m) (t : ∀ g ∈ fs, One g env m) :
    ∀ g ∈ f :: fs, One g env m := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h
  · exact t g hg

/-- The data of a minimal push of a number below `2 ^ 31` is at most four
bytes. -/
theorem pushNum_data_length_le {n : Nat} (hn : n < 2 ^ 31) : (pushNum n).data.length ≤ 4 := by
  unfold pushNum
  split
  · simp
  · split
    · simp
    · simpa [pushToken] using
        ScriptNum.encode_length_le (n := (n : Int)) (k := 4) (by simp; omega)

/-- The simp set that computes a channel leaf's peak, its body and its
script length. -/
macro "leaf_simp" : tactic =>
  `(tactic| simp [Pq.Leaf.peak, bodyPeak, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens,
    encodeTokens_length, Frag.p521, Frag.shrincs, Frag.sigVerify, Frag.hashVerify,
    PqChain.Script.Frag.sizedHashVerify, sizeTokens, Tail.p521, Tail.shrincs, Tail.sig,
    Tail.lock, PqChain.Script.Tail.sizedHash, Tail.ofCond, Cond.peak, Cond.tokens, Prim.spec,
    Prim.peak, Prim.tokens, pushToken, opToken, sigToken])

end PqChain.Know

/-! ## The channel's leaves -/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Know

variable {env : Env} {m : Material}

namespace FundingKeys

variable (f : FundingKeys)

/-- `funding_ecc` is ready when the material can sign for `P_agg`. -/
theorem ecc_ready (h : Able env m f.pAgg.1) : Ready f.ecc env m :=
  show Ready ⟨.ecc, [], f.pAgg.check⟩ env m from satisfy_ready (by exact one_nil)
    (by exact (tailOk_p521Key h)) (by leaf_simp)

/-- `funding_hybrid` is ready when the material can sign for `P_agg` and the
two SHRINCS funding keys. Its first fragment gives two items, `P_agg` and the
signature, so `satisfy_ready` does not apply. -/
theorem hybrid_ready (h : Able env m f.pAgg.1) (h1 : Able env m f.pq1.1)
    (h2 : Able env m f.pq2.1) : Ready f.hybrid env m := by
  obtain ⟨s0, hs0, ⟨n0, k0⟩, hf0⟩ := h
  obtain ⟨s1, hs1, ⟨n1, k1⟩, hf1⟩ := h1
  obtain ⟨s2, hs2, ⟨n2, k2⟩, hf2⟩ := h2
  show Ready ⟨.pqc, [f.pAgg.verifyByHash, f.pq1.verify], f.pq2.check⟩ env m
  have hf : Know.Short f.pAgg.1 := by show _ < _; rw [f.pAgg.2]; decide
  refine ⟨[f.pAgg.1, s0, s1, s2], ?_, ?_, List.forall_mem_cons.mpr ⟨hf,
    List.forall_mem_cons.mpr ⟨hf0, List.forall_mem_cons.mpr ⟨hf1,
      List.forall_mem_cons.mpr ⟨hf2, by simp⟩⟩⟩⟩⟩
  · simp [Pq.Leaf.satisfy, bodySatisfy, Frag.sigByHash, Frag.shrincs, Frag.sigVerify,
      Tail.shrincs, Tail.sig, hs0, hs1, hs2, n0, n1, n2, k0, k1, k2]
  · simp [Pq.Leaf.peak, bodyPeak, Frag.sigByHash, Frag.shrincs, Frag.sigVerify, Tail.shrincs,
      Tail.sig]

/-- The funding leaves' scripts fit a witness. -/
theorem ecc_script_short : Know.Short f.ecc.script := by
  show _ < _; rw [f.script_lengths.1]; decide

/-- The funding leaves' scripts fit a witness. -/
theorem hybrid_script_short : Know.Short f.hybrid.script := by
  show _ < _; rw [f.script_lengths.2]; decide

end FundingKeys

namespace PaymentKeys

variable (p : PaymentKeys)

/-- `to_remote_ecc` is ready when the material can sign for the P-521
payment key. -/
theorem ecc_ready (h : Able env m p.key.1) : Ready p.ecc env m := by
  rw [PaymentKeys.ecc_eq_core]
  exact satisfy_ready (by exact one_nil)
    (by exact (tailOk_p521Key h)) (by leaf_simp)

/-- `to_remote_hybrid` is ready when the material can sign for both payment
keys. -/
theorem hybrid_ready (h : Able env m p.key.1) (hq : Able env m p.pqKey.1) :
    Ready p.hybrid env m := by
  rw [PaymentKeys.hybrid_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key h) one_nil))
    (by exact (tailOk_shrincsKey hq)) (by leaf_simp)

/-- `to_remote_ecc`'s script fits a witness count. -/
theorem ecc_script_short : Know.Short p.ecc.script := by
  show _ < _; rw [PaymentKeys.ecc_script_length]; decide

/-- `to_remote_hybrid`'s script fits a witness count. -/
theorem hybrid_script_short : Know.Short p.hybrid.script := by
  show _ < _; rw [PaymentKeys.hybrid_script_length]; decide

end PaymentKeys

namespace CommitKeys

variable (k : CommitKeys) (hash : Hash256) (expiry : LockValue)

/-- `to_local_delay_ecc` is ready when the material can sign for the delayed
key, the spend meets `to_self_delay` and the delay is not zero. -/
theorem delayEcc_ready (h : Able env m k.localDelayed.1)
    (hseq : env.sequenceOk k.toSelfDelay.1 = true) (h0 : k.toSelfDelay.1 ≠ 0) :
    Ready k.toLocal.delayEcc env m := by
  rw [toLocal_delayEcc_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key h) one_nil))
    (by exact (tailOk_lock (csv := true) (hn := k.toSelfDelay.2) hseq h0))
    (by leaf_simp)

/-- `to_local_delay_hybrid` is ready when the material can sign for both
delayed keys, the spend meets `to_self_delay` and the delay is not zero. -/
theorem delayHybrid_ready (h : Able env m k.localDelayed.1) (hq : Able env m k.localPqDelayed.1)
    (hseq : env.sequenceOk k.toSelfDelay.1 = true) (h0 : k.toSelfDelay.1 ≠ 0) :
    Ready k.toLocal.delayHybrid env m := by
  rw [toLocal_delayHybrid_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key h) (one_cons (one_shrincsKey hq) one_nil)))
    (by exact (tailOk_lock (csv := true) (hn := k.toSelfDelay.2) hseq h0)) (by leaf_simp)

/-- `htlc_revoke_ecc` and `to_local_revoke_ecc` are ready when the material
can sign for the revocation key. -/
theorem revokeEcc_ready (h : Able env m k.revocation.1) : Ready k.revokeEcc env m := by
  rw [revokeEcc_eq_core]
  exact satisfy_ready (by exact one_nil)
    (by exact (tailOk_p521Key h)) (by leaf_simp)

/-- `htlc_revoke_hybrid` and `to_local_revoke_hybrid` are ready when the
material can sign for the revocation key and the remote node's SHRINCS
revocation key, and holds a preimage of `per_commitment_hash`, the
per-commitment secret. -/
theorem revokeHybrid_ready (hs : Small m) (h : Able env m k.revocation.1)
    (hsecret : ∃ x ∈ m.preimages, Sha256.sha256 x = k.perCommitmentHash.1)
    (hq : Able env m k.remotePqRevocation.1) : Ready k.revokeHybrid env m := by
  rw [revokeHybrid_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key h) (one_cons (one_hashVerify hs hsecret) one_nil)))
    (by exact (tailOk_shrincsKey hq)) (by leaf_simp)

/-- The ECC two-key leaf is ready when the material can sign for both HTLC
keys. -/
theorem timeoutEcc_ready (hl : Able env m k.localHtlc.1) (hr : Able env m k.remoteHtlc.1) :
    Ready k.timeoutEcc env m := by
  rw [timeoutEcc_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key hl) one_nil))
    (by exact (tailOk_p521Key hr)) (by leaf_simp)

/-- The hybrid two-key leaf is ready when the material can sign for both
HTLC keys and both per-commitment SHRINCS HTLC keys. -/
theorem timeoutHybrid_ready (hl : Able env m k.localHtlc.1) (hlq : Able env m k.localPqHtlc.1)
    (hr : Able env m k.remoteHtlc.1) (hrq : Able env m k.remotePqHtlc.1) :
    Ready k.timeoutHybrid env m := by
  rw [timeoutHybrid_eq_core]
  exact satisfy_ready
    (one_cons (one_p521Key hl) (one_cons (one_shrincsKey hlq) (one_cons (one_p521Key hr) one_nil)))
    (tailOk_shrincsKey hrq) (by leaf_simp)

/-- `offered_success_ecc` is ready when the material can sign for the remote
node's HTLC key and holds the payment preimage. -/
theorem offeredSuccessEcc_ready (hr : Able env m k.remoteHtlc.1) (hp : Opens m hash.1) :
    Ready (k.offeredSuccessEcc hash) env m := by
  rw [offeredSuccessEcc_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key hr) one_nil))
    (by exact (tailOk_sizedHash (hd := hash.2) hp)) (by leaf_simp)

/-- `offered_success_hybrid` is ready when the material can sign for the
remote node's HTLC key and SHRINCS payment key and holds the payment
preimage. -/
theorem offeredSuccessHybrid_ready (hr : Able env m k.remoteHtlc.1)
    (hrq : Able env m k.remotePqPayment.1) (hp : Opens m hash.1) :
    Ready (k.offeredSuccessHybrid hash) env m := by
  rw [offeredSuccessHybrid_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key hr) (one_cons (one_shrincsKey hrq) one_nil)))
    (by exact (tailOk_sizedHash (hd := hash.2) hp)) (by leaf_simp)

/-- `received_timeout_ecc` is ready when the material can sign for the remote
node's HTLC key, the spend meets `cltv_expiry` and the expiry is not zero. -/
theorem receivedTimeoutEcc_ready (hr : Able env m k.remoteHtlc.1)
    (hlock : env.lockTimeOk expiry.1 = true) (h0 : expiry.1 ≠ 0) :
    Ready (k.receivedTimeoutEcc expiry) env m := by
  rw [receivedTimeoutEcc_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key hr) one_nil))
    (by exact (tailOk_lock (csv := false) (hn := expiry.2) hlock h0))
    (by leaf_simp)

/-- `received_timeout_hybrid` is ready when the material can sign for the
remote node's HTLC key and SHRINCS payment key, the spend meets
`cltv_expiry` and the expiry is not zero. -/
theorem receivedTimeoutHybrid_ready (hr : Able env m k.remoteHtlc.1)
    (hrq : Able env m k.remotePqPayment.1) (hlock : env.lockTimeOk expiry.1 = true)
    (h0 : expiry.1 ≠ 0) : Ready (k.receivedTimeoutHybrid expiry) env m := by
  rw [receivedTimeoutHybrid_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key hr) (one_cons (one_shrincsKey hrq) one_nil)))
    (by exact (tailOk_lock (csv := false) (hn := expiry.2) hlock h0)) (by leaf_simp)

/-- `received_success_ecc` is ready when the material holds the payment
preimage and can sign for both HTLC keys. -/
theorem receivedSuccessEcc_ready (hp : Opens m hash.1) (hl : Able env m k.localHtlc.1)
    (hr : Able env m k.remoteHtlc.1) : Ready (k.receivedSuccessEcc hash) env m := by
  rw [receivedSuccessEcc_eq_core]
  exact satisfy_ready (by exact (one_cons (one_sizedHashVerify hp) (one_cons (one_p521Key hl) one_nil)))
    (by exact (tailOk_p521Key hr)) (by leaf_simp)

/-- `received_success_hybrid` is ready when the material holds the payment
preimage and can sign for both HTLC keys and both per-commitment SHRINCS
HTLC keys. -/
theorem receivedSuccessHybrid_ready (hp : Opens m hash.1) (hl : Able env m k.localHtlc.1)
    (hlq : Able env m k.localPqHtlc.1) (hr : Able env m k.remoteHtlc.1)
    (hrq : Able env m k.remotePqHtlc.1) : Ready (k.receivedSuccessHybrid hash) env m := by
  rw [receivedSuccessHybrid_eq_core]
  exact satisfy_ready
    (one_cons (one_sizedHashVerify hp)
      (one_cons (one_p521Key hl) (one_cons (one_shrincsKey hlq) (one_cons (one_p521Key hr) one_nil))))
    (tailOk_shrincsKey hrq) (by leaf_simp)

/-- `offered_ptlc_claim_ecc` is ready when the material can sign for both
HTLC keys: the owner's signature is the completed pre-signature. -/
theorem claimEcc_ready (hr : Able env m k.remoteHtlc.1) (hl : Able env m k.localHtlc.1) :
    Ready k.claimEcc env m := by
  rw [claimEcc_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key hr) one_nil))
    (by exact (tailOk_p521Key hl)) (by leaf_simp)

/-- `offered_ptlc_claim_hybrid` is ready when the material can sign for both
HTLC keys and the remote node's SHRINCS payment key. -/
theorem claimHybrid_ready (hr : Able env m k.remoteHtlc.1) (hrq : Able env m k.remotePqPayment.1)
    (hl : Able env m k.localHtlc.1) : Ready k.claimHybrid env m := by
  rw [claimHybrid_eq_core]
  exact satisfy_ready (by exact (one_cons (one_p521Key hr) (one_cons (one_shrincsKey hrq) one_nil)))
    (by exact (tailOk_p521Key hl)) (by leaf_simp)

/-! ### Scripts that fit -/

/-- `to_local_delay_ecc`'s script fits a witness count. -/
theorem delayEcc_script_short : Know.Short k.toLocal.delayEcc.script := by
  have := pushNum_data_length_le k.toSelfDelay.2
  rw [toLocal_delayEcc_eq_core]
  show _ < _
  leaf_simp
  omega

/-- `to_local_delay_hybrid`'s script fits a witness count. -/
theorem delayHybrid_script_short : Know.Short k.toLocal.delayHybrid.script := by
  have := pushNum_data_length_le k.toSelfDelay.2
  rw [toLocal_delayHybrid_eq_core]
  show _ < _
  leaf_simp
  omega

/-- `received_timeout_ecc`'s script fits a witness count. -/
theorem receivedTimeoutEcc_script_short : Know.Short (k.receivedTimeoutEcc expiry).script := by
  have := pushNum_data_length_le expiry.2
  rw [receivedTimeoutEcc_eq_core]
  show _ < _
  leaf_simp
  omega

/-- `received_timeout_hybrid`'s script fits a witness count. -/
theorem receivedTimeoutHybrid_script_short : Know.Short (k.receivedTimeoutHybrid expiry).script := by
  have := pushNum_data_length_le expiry.2
  rw [receivedTimeoutHybrid_eq_core]
  show _ < _
  leaf_simp
  omega

/-- The revocation leaves' scripts fit a witness. -/
theorem revokeEcc_script_short : Know.Short k.revokeEcc.script := by
  show _ < _; rw [revokeEcc_script_length]; decide

/-- The revocation leaves' scripts fit a witness. -/
theorem revokeHybrid_script_short : Know.Short k.revokeHybrid.script := by
  show _ < _; rw [revokeHybrid_script_length]; decide

/-- The two-key leaves' scripts fit a witness. -/
theorem timeoutEcc_script_short : Know.Short k.timeoutEcc.script := by
  show _ < _; rw [timeoutEcc_script_length]; decide

/-- The two-key leaves' scripts fit a witness. -/
theorem timeoutHybrid_script_short : Know.Short k.timeoutHybrid.script := by
  show _ < _; rw [timeoutHybrid_script_length]; decide

/-- The offered success leaves' scripts fit a witness. -/
theorem offeredSuccessEcc_script_short : Know.Short (k.offeredSuccessEcc hash).script := by
  show _ < _; rw [offeredSuccessEcc_script_length]; decide

/-- The offered success leaves' scripts fit a witness. -/
theorem offeredSuccessHybrid_script_short : Know.Short (k.offeredSuccessHybrid hash).script := by
  show _ < _; rw [offeredSuccessHybrid_script_length]; decide

/-- The received success leaves' scripts fit a witness. -/
theorem receivedSuccessEcc_script_short : Know.Short (k.receivedSuccessEcc hash).script := by
  show _ < _; rw [receivedSuccessEcc_script_length]; decide

/-- The received success leaves' scripts fit a witness. -/
theorem receivedSuccessHybrid_script_short : Know.Short (k.receivedSuccessHybrid hash).script := by
  show _ < _; rw [receivedSuccessHybrid_script_length]; decide

/-- The claim leaves' scripts fit a witness. -/
theorem claimEcc_script_short : Know.Short k.claimEcc.script := by
  show _ < _; rw [claimEcc_script_length]; decide

/-- The claim leaves' scripts fit a witness. -/
theorem claimHybrid_script_short : Know.Short k.claimHybrid.script := by
  show _ < _; rw [claimHybrid_script_length]; decide

end CommitKeys

end PqChain.Script

