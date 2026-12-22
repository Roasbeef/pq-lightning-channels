import PqGoose.Script.LeafPure
import PqGoose.Script.TreePure
import PqChain.Script.Core
/-!
  # The Go leaves are PqChain's leaves

  `pqscript`'s tree builders list each leaf as requirements in script
  order, and `Leaf.Script` assembles its script from them, which
  `PqGoose.Script.leafScript` models (`wpLeafScript`). This module writes
  down, for every builder, the requirement lists it builds, as functions of
  PqChain's key bundles, and checks them against the leaves of
  `PqChain.Script.Core`. It imports no Go semantics.

  Checked claims:

  * One lemma per distinct leaf, `leafScript_*`: `leafScript` of the Go
    leaf's requirements is the script of the PqChain leaf, for all keys,
    hashes and lock values. Each is `rfl`: both sides reduce to the same
    tokens.
  * `Matches`: a list of requirement lists and a list of leaf kinds match
    an output when they give its leaves' scripts and kinds, in order, and
    the output's tree is the balanced tree over those leaves. One lemma per
    output, `*_matches`, proves it for the builder's lists.
  * `root_build`, `root_balanced`: the root of a balanced tree is
    `rootRange` of its leaf hashes, the root the Go `Tree.Root` computes.
-/

namespace PqGoose.Script

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

/-! ## The requirement lists of the builders -/

/-- The requirements of `FundingKeys.Tree`'s leaves: `funding_ecc` and
`funding_hybrid`. -/
def fundingReqs (f : FundingKeys) : List (List Req) :=
  [[.sig f.pAgg.1],
    [.sigByHash f.pAgg.1 (Sha256.sha256 f.pAgg.1), .sig f.pq1.1, .sig f.pq2.1]]

/-- The requirements of `PaymentKeys.Tree`'s leaves: `to_remote_ecc` and
`to_remote_hybrid`. -/
def paymentReqs (p : PaymentKeys) : List (List Req) :=
  [[.sig p.key.1], [.sig p.key.1, .sig p.pqKey.1]]

/-- The requirements `CommitKeys.revokeEcc` builds. -/
def revokeEccReqs (k : CommitKeys) : List Req := [.sig k.revocation.1]

/-- The requirements `CommitKeys.revokeHybrid` builds. -/
def revokeHybridReqs (k : CommitKeys) : List Req :=
  [.sig k.revocation.1, .hashUnsized k.perCommitmentHash.1, .sig k.remotePqRevocation.1]

/-- The requirements of `CommitKeys.ToLocal`'s leaves. -/
def toLocalReqs (k : CommitKeys) : List (List Req) :=
  [[.sig k.localDelayed.1, .older k.toSelfDelay.1], revokeEccReqs k,
    [.sig k.localDelayed.1, .sig k.localPqDelayed.1, .older k.toSelfDelay.1],
    revokeHybridReqs k]

/-- The requirements of `CommitKeys.OfferedHtlc`'s leaves for a payment
hash. -/
def offeredHtlcReqs (k : CommitKeys) (h : Hash256) : List (List Req) :=
  [revokeEccReqs k, [.sig k.localHtlc.1, .sig k.remoteHtlc.1], [.sig k.remoteHtlc.1, .hash h.1],
    revokeHybridReqs k,
    [.sig k.localHtlc.1, .sig k.localPqHtlc.1, .sig k.remoteHtlc.1, .sig k.remotePqHtlc.1],
    [.sig k.remoteHtlc.1, .sig k.remotePqPayment.1, .hash h.1]]

/-- The requirements of `CommitKeys.ReceivedHtlc`'s leaves for a payment
hash and an expiry. -/
def receivedHtlcReqs (k : CommitKeys) (h : Hash256) (e : LockValue) : List (List Req) :=
  [revokeEccReqs k, [.sig k.remoteHtlc.1, .after e.1],
    [.hash h.1, .sig k.localHtlc.1, .sig k.remoteHtlc.1],
    revokeHybridReqs k, [.sig k.remoteHtlc.1, .sig k.remotePqPayment.1, .after e.1],
    [.hash h.1, .sig k.localHtlc.1, .sig k.localPqHtlc.1, .sig k.remoteHtlc.1,
      .sig k.remotePqHtlc.1]]

/-- The requirements of `CommitKeys.OfferedPtlc`'s leaves. -/
def offeredPtlcReqs (k : CommitKeys) : List (List Req) :=
  [revokeEccReqs k, [.sig k.localHtlc.1, .sig k.remoteHtlc.1],
    [.sig k.remoteHtlc.1, .sig k.localHtlc.1], revokeHybridReqs k,
    [.sig k.localHtlc.1, .sig k.localPqHtlc.1, .sig k.remoteHtlc.1, .sig k.remotePqHtlc.1],
    [.sig k.remoteHtlc.1, .sig k.remotePqPayment.1, .sig k.localHtlc.1]]

/-- The requirements of `CommitKeys.ReceivedPtlc`'s leaves for an expiry. -/
def receivedPtlcReqs (k : CommitKeys) (e : LockValue) : List (List Req) :=
  [revokeEccReqs k, [.sig k.remoteHtlc.1, .after e.1], [.sig k.localHtlc.1, .sig k.remoteHtlc.1],
    revokeHybridReqs k, [.sig k.remoteHtlc.1, .sig k.remotePqPayment.1, .after e.1],
    [.sig k.localHtlc.1, .sig k.localPqHtlc.1, .sig k.remoteHtlc.1, .sig k.remotePqHtlc.1]]

/-- The kinds of a two-leaf tree: an ECC leaf, then a PQC leaf. -/
def kinds2 : List LeafKind := [.ecc, .pqc]

/-- The kinds of `to_local`: two ECC leaves, then two PQC leaves. -/
def kinds4 : List LeafKind := [.ecc, .ecc, .pqc, .pqc]

/-- The kinds of a six-leaf tree: three ECC leaves, then three PQC
leaves. -/
def kinds6 : List LeafKind := [.ecc, .ecc, .ecc, .pqc, .pqc, .pqc]

/-! ## One lemma per leaf -/

section leaves

variable (f : FundingKeys) (p : PaymentKeys) (k : CommitKeys) (h : Hash256) (e : LockValue)

theorem leafScript_fundingEcc : leafScript [.sig f.pAgg.1] = f.ecc.script := rfl

theorem leafScript_fundingHybrid :
    leafScript [.sigByHash f.pAgg.1 (Sha256.sha256 f.pAgg.1), .sig f.pq1.1, .sig f.pq2.1] =
      f.hybrid.script := rfl

theorem leafScript_toRemoteEcc : leafScript [.sig p.key.1] = p.ecc.script := rfl

theorem leafScript_toRemoteHybrid :
    leafScript [.sig p.key.1, .sig p.pqKey.1] = p.hybrid.script := rfl

theorem leafScript_delayEcc :
    leafScript [.sig k.localDelayed.1, .older k.toSelfDelay.1] = k.toLocal.delayEcc.script := rfl

theorem leafScript_delayHybrid :
    leafScript [.sig k.localDelayed.1, .sig k.localPqDelayed.1, .older k.toSelfDelay.1] =
      k.toLocal.delayHybrid.script := rfl

theorem leafScript_revokeEcc : leafScript (revokeEccReqs k) = k.revokeEcc.script := rfl

theorem leafScript_revokeHybrid : leafScript (revokeHybridReqs k) = k.revokeHybrid.script := rfl

theorem leafScript_timeoutEcc :
    leafScript [.sig k.localHtlc.1, .sig k.remoteHtlc.1] = k.timeoutEcc.script := rfl

theorem leafScript_timeoutHybrid :
    leafScript [.sig k.localHtlc.1, .sig k.localPqHtlc.1, .sig k.remoteHtlc.1,
      .sig k.remotePqHtlc.1] = k.timeoutHybrid.script := rfl

theorem leafScript_offeredSuccessEcc :
    leafScript [.sig k.remoteHtlc.1, .hash h.1] = (k.offeredSuccessEcc h).script := rfl

theorem leafScript_offeredSuccessHybrid :
    leafScript [.sig k.remoteHtlc.1, .sig k.remotePqPayment.1, .hash h.1] =
      (k.offeredSuccessHybrid h).script := rfl

theorem leafScript_receivedTimeoutEcc :
    leafScript [.sig k.remoteHtlc.1, .after e.1] = (k.receivedTimeoutEcc e).script := rfl

theorem leafScript_receivedTimeoutHybrid :
    leafScript [.sig k.remoteHtlc.1, .sig k.remotePqPayment.1, .after e.1] =
      (k.receivedTimeoutHybrid e).script := rfl

theorem leafScript_receivedSuccessEcc :
    leafScript [.hash h.1, .sig k.localHtlc.1, .sig k.remoteHtlc.1] =
      (k.receivedSuccessEcc h).script := rfl

theorem leafScript_receivedSuccessHybrid :
    leafScript [.hash h.1, .sig k.localHtlc.1, .sig k.localPqHtlc.1, .sig k.remoteHtlc.1,
      .sig k.remotePqHtlc.1] = (k.receivedSuccessHybrid h).script := rfl

theorem leafScript_claimEcc :
    leafScript [.sig k.remoteHtlc.1, .sig k.localHtlc.1] = k.claimEcc.script := rfl

theorem leafScript_claimHybrid :
    leafScript [.sig k.remoteHtlc.1, .sig k.remotePqPayment.1, .sig k.localHtlc.1] =
      k.claimHybrid.script := rfl

end leaves

/-! ## The outputs -/

/-- The Go leaves, given by their requirement lists and kinds, are the
leaves of the output in order, and the output's tree is the balanced tree
over them, the shape the Go `Tree.Root` hashes. -/
def Matches (rss : List (List Req)) (kinds : List LeafKind) (d : Output) : Prop :=
  rss.map leafScript = d.leaves.map (·.script) ∧ kinds = d.leaves.map (·.kind) ∧
    TapTree.balanced d.leaves = some d.tree

/-- The balanced tree over an output's leaves, by unfolding `build`. -/
macro "balanced_tac" e:term : tactic => `(tactic| (
  rw [$e:term]
  simp [htlcTree, Output.leaves, TapTree.leaves, TapTree.balanced, TapTree.build]))

section outputs

variable (f : FundingKeys) (p : PaymentKeys) (k : CommitKeys) (h : Hash256) (e : LockValue)

theorem funding_matches : Matches (fundingReqs f) kinds2 f.output :=
  ⟨rfl, rfl, by balanced_tac FundingKeys.output_eq_core⟩

theorem toRemote_matches : Matches (paymentReqs p) kinds2 p.output :=
  ⟨rfl, rfl, by balanced_tac PaymentKeys.output_eq_core⟩

theorem toLocal_matches : Matches (toLocalReqs k) kinds4 k.toLocalOutput :=
  ⟨rfl, rfl, by balanced_tac CommitKeys.toLocalOutput_eq_core⟩

theorem secondLevel_matches : Matches (toLocalReqs k) kinds4 k.secondLevel :=
  toLocal_matches k

theorem offeredHtlc_matches :
    Matches (offeredHtlcReqs k h) kinds6 (k.offeredHtlc h) :=
  ⟨rfl, rfl, by balanced_tac CommitKeys.offeredHtlc_eq_htlcTree⟩

theorem receivedHtlc_matches :
    Matches (receivedHtlcReqs k h e) kinds6 (k.receivedHtlc h e) :=
  ⟨rfl, rfl, by balanced_tac CommitKeys.receivedHtlc_eq_htlcTree⟩

theorem offeredPtlc_matches : Matches (offeredPtlcReqs k) kinds6 k.offeredPtlc :=
  ⟨rfl, rfl, by balanced_tac CommitKeys.offeredPtlc_eq_htlcTree⟩

theorem receivedPtlc_matches :
    Matches (receivedPtlcReqs k e) kinds6 (k.receivedPtlc e) :=
  ⟨rfl, rfl, by balanced_tac CommitKeys.receivedPtlc_eq_htlcTree⟩

end outputs

/-! ## The root of a balanced tree -/

open BtcLean.Script.Taproot in
/-- The root of a tree built from leaves `xs` is `rootRange` of any leaf
hash function that gives leaf `i` of `xs` at index `lo + i`. -/
theorem root_build {α : Type} (key : α → UInt8 × List UInt8) :
    ∀ {n : Nat} {xs : List α} {t : TapTree α}, TapTree.build n xs = some t →
      ∀ (h : Nat → List UInt8) (lo : Nat),
        (∀ i (hi : i < xs.length), h (lo + i) = tapLeafHash (key xs[i]).1 (key xs[i]).2) →
        TapTree.root key t = rootRange h lo xs.length
  | _, [], _, hb => by simp [TapTree.build] at hb
  | _, [a], t, hb => by
    simp only [TapTree.build, Option.some.injEq] at hb
    subst hb
    intro h lo hh
    rw [List.length_singleton, rootRange_one, ← Nat.add_zero lo, hh 0 (by simp)]
    rfl
  | 0, _ :: _ :: _, _, hb => by simp [TapTree.build] at hb
  | n + 1, a :: b :: rest, t, hb => by
    simp only [TapTree.build, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨l, hl, r, hr, rfl⟩ := hb
    intro h lo hh
    have e1 := root_build key hl h lo (fun i hi => by
      simp only [List.length_take] at hi
      rw [hh i (by omega), List.getElem_take])
    have e2 := root_build key hr h (lo + (a :: b :: rest).length / 2) (fun i hi => by
      simp only [List.length_drop] at hi
      rw [Nat.add_assoc, hh _ (by omega), List.getElem_drop])
    rw [rootRange_split _ _ _ (by simp)]
    simp only [TapTree.root]
    rw [e1, e2, List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.div_le_self _ _)]

/-- The root of the balanced tree over `xs`. -/
theorem root_balanced {α : Type} (key : α → UInt8 × List UInt8) {xs : List α} {t : TapTree α}
    (hb : TapTree.balanced xs = some t) (h : Nat → List UInt8)
    (hh : ∀ i (hi : i < xs.length),
      h i = BtcLean.Script.Taproot.tapLeafHash (key xs[i]).1 (key xs[i]).2) :
    TapTree.root key t = rootRange h 0 xs.length :=
  root_build key hb h 0 (fun i hi => by rw [Nat.zero_add]; exact hh i hi)

/-! ## Script lengths -/

/-- A requirement the Go code can hold: a key or digest of at most 75
bytes that the script pushes directly, and a lock below 2^31. -/
def ReqSmall : Req → Prop
  | .sig k => k.length ≤ 75
  | .hash d => d.length ≤ 75
  | .hashUnsized d => d.length ≤ 75
  | .older n => n < 2 ^ 31
  | .after n => n < 2 ^ 31
  | .sigByHash _ d => d.length ≤ 75

/-- One requirement's bytes are at most 82. -/
theorem reqTokens_length (last : Bool) (r : Req) (h : ReqSmall r) :
    (encodeTokens (reqTokens last r)).length ≤ 82 := by
  cases r with
  | sig k => simp only [ReqSmall] at h; simp [reqTokens, encodeTokens_length, pushToken, opToken]; omega
  | hash d => simp only [ReqSmall] at h; simp [reqTokens, encodeTokens_length, pushToken, opToken]; omega
  | hashUnsized d =>
    simp only [ReqSmall] at h; simp [reqTokens, encodeTokens_length, pushToken, opToken]; omega
  | older n =>
    simp only [ReqSmall] at h
    have := pushNum_data_length h
    simp [reqTokens, encodeTokens_length, opToken]; omega
  | after n =>
    simp only [ReqSmall] at h
    have := pushNum_data_length h
    simp [reqTokens, encodeTokens_length, opToken]; omega
  | sigByHash k d =>
    simp only [ReqSmall] at h; simp [reqTokens, encodeTokens_length, pushToken, opToken]; omega

/-- A leaf's script is at most 82 bytes per requirement. -/
theorem leafTokensFrom_length (n : Nat) :
    ∀ (i : Nat) (rs : List Req), (∀ r ∈ rs, ReqSmall r) →
      (encodeTokens (leafTokensFrom n i rs)).length ≤ 82 * rs.length
  | _, [], _ => by simp [leafTokensFrom, encodeTokens]
  | i, r :: rs, h => by
    have h1 := reqTokens_length (i + 1 == n) r (h r (by simp))
    have h2 := leafTokensFrom_length n (i + 1) rs (fun x hx => h x (by simp [hx]))
    simp only [leafTokensFrom, encodeTokens, List.flatMap_append, List.length_append,
      List.length_cons] at h1 h2 ⊢
    omega

/-- The script of a leaf whose requirements are small, and which has at
most eight of them, is under 2^62 bytes, the bound `wpLeafHash` takes. -/
theorem leafScript_small (rs : List Req) (h : ∀ r ∈ rs, ReqSmall r) (hl : rs.length ≤ 8) :
    (leafScript rs).length < 2 ^ 62 := by
  have := leafTokensFrom_length rs.length 0 rs h
  unfold leafScript leafTokens
  omega

/-- Every leaf of an output the Go lists match has a script under 2^62
bytes, when the lists are small. -/
theorem Matches.small {rss : List (List Req)} {ks : List LeafKind} {d : Output}
    (hm : Matches rss ks d) (h : ∀ rs ∈ rss, (∀ r ∈ rs, ReqSmall r) ∧ rs.length ≤ 8) :
    ∀ l ∈ d.leaves, l.script.length < 2 ^ 62 := by
  intro l hl
  have : l.script ∈ rss.map leafScript := by
    rw [hm.1]; exact List.mem_map_of_mem hl
  obtain ⟨rs, hrs, he⟩ := List.mem_map.mp this
  rw [← he]
  exact leafScript_small rs (h rs hrs).1 (h rs hrs).2

/-- The facts each output's theorem needs: the lists match it, and its
leaves' scripts are under 2^62 bytes. -/
macro "small_tac" : tactic => `(tactic| (
  simp [fundingReqs, paymentReqs, toLocalReqs, offeredHtlcReqs, receivedHtlcReqs,
    offeredPtlcReqs, receivedPtlcReqs, revokeEccReqs, revokeHybridReqs, ReqSmall, Sha256.sha256_length]
  all_goals first
    | omega
    | simp_all
    | (constructor <;> simp_all)))

section outputs_small

variable (f : FundingKeys) (p : PaymentKeys) (k : CommitKeys) (h : Hash256) (e : LockValue)

theorem funding_small : ∀ l ∈ f.output.leaves, l.script.length < 2 ^ 62 :=
  (funding_matches f).small (by small_tac)

theorem toRemote_small : ∀ l ∈ p.output.leaves, l.script.length < 2 ^ 62 :=
  (toRemote_matches p).small (by small_tac)

theorem toLocal_small : ∀ l ∈ k.toLocalOutput.leaves, l.script.length < 2 ^ 62 :=
  (toLocal_matches k).small (by small_tac)

theorem offeredHtlc_small : ∀ l ∈ (k.offeredHtlc h).leaves, l.script.length < 2 ^ 62 :=
  (offeredHtlc_matches k h).small (by small_tac)

theorem receivedHtlc_small : ∀ l ∈ (k.receivedHtlc h e).leaves, l.script.length < 2 ^ 62 :=
  (receivedHtlc_matches k h e).small (by small_tac)

theorem offeredPtlc_small : ∀ l ∈ k.offeredPtlc.leaves, l.script.length < 2 ^ 62 :=
  (offeredPtlc_matches k).small (by small_tac)

theorem receivedPtlc_small : ∀ l ∈ (k.receivedPtlc e).leaves, l.script.length < 2 ^ 62 :=
  (receivedPtlc_matches k e).small (by small_tac)

end outputs_small

end PqGoose.Script
