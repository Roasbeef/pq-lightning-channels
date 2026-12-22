import PqChain.Flow.Run
import PqChain.Props.Tests

/-!
  # Resolution: which path each step takes, and what any spend contains

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  A published commitment leaves outputs, and the specification names, for
  each, the node that takes it and how. This module ties the steps of
  `PqChain/Flow/Machine.lean` to the spending paths of
  `PqChain/Props/Paths.lean`, in two directions that must not be confused.

  **About the builder.** `fire_path`: the witness a resolution step builds
  takes the one path the step is for. The path comes from the leaf index
  the builder chose, so there is no binding hypothesis.

  | Step | Output | Path of the built witness |
  |---|---|---|
  | `sweepLocal` | `to_local`, second level | `Delayed` |
  | `sweepRemote` | `to_remote`, PTLC claim | `Payment` |
  | `secondLevel` | offered HTLC, offered PTLC, received PTLC | `TwoKey` |
  | `secondLevel` | received HTLC | `OwnerSuccess` |
  | `remoteSuccess` | offered HTLC | `RemoteSuccess` |
  | `remoteTimeout` | received HTLC, received PTLC | `RemoteTimeout` |
  | `ptlcClaim` | offered PTLC | `Claim` |
  | `punish` | `to_local`, second level, any HTLC or PTLC output | `Revocation` |

  What a witness on each path must contain is the subject of
  `PqChain.Props` and is not restated: `toLocal_delay` and
  `secondLevel_delay` for `Delayed`, `Revocation.p521` and
  `Revocation.hybrid` for `Revocation`, `offeredHtlc_preimage` and
  `receivedHtlc_preimage` for the two success paths, `receivedHtlc_expiry`
  and `receivedPtlc_expiry` for `RemoteTimeout`, `TwoKey.presigned` for
  `TwoKey`, and `offeredPtlc_claim_reveals` for `Claim`.

  **About any witness.** `Kind.paths`: whoever built it, a witness the
  rule accepts for a channel output is on one of that output's paths.
  With `Run.lineage` this is what a reader can conclude about any accepted
  transaction that spends an output of a run: the output is the tree the
  run's transaction created, so the spend is one of `Kind.Paths`. It takes
  the tree's binding hypothesis and `Active`, as the theorems of
  `PqChain.Props` do. `funding_paths` adds the funding output, which
  `PqChain.Props` does not cover.

  **The revocation hand-off.** `update_hands_over`: after `update`, the
  channel holds, for each commitment the step revoked, a secret that
  hashes to that commitment's `per_commitment_hash`. `publishRevoked_secret`:
  when a revoked commitment is published, every output of it that has
  revocation leaves has that `per_commitment_hash`. `punish_needs`: the
  witness of a `punish` step has an item that verifies under
  `revocation_pubkey`, and through the hybrid leaf a preimage of
  `per_commitment_hash`.

  ## What these do not say

  * **No existence.** No theorem says a step can be taken. A step exists
    when the material makes a witness the rule accepts, and who can make
    that material is not modelled. `PqChain/Flow/Tests.lean` takes each
    step on the toy channel, whose schemes anyone can sign under.
  * **The hand-off is data.** `update_hands_over` says the secret is in
    the channel's state after the step. It does not say the other node
    lacked it before, or that nobody else has it.
  * **The revocation key is not derived.** `punish_needs` asks for a
    signature under `revocation_pubkey`. That this key's private half
    follows from the per-commitment secret and the remote node's
    revocation basepoint secret is rule KY1, which is not modelled, so
    nothing here connects the secret of `update_hands_over` to the ECC
    revocation leaf. The hybrid leaf checks the secret itself.
  * **A current commitment and the ECC revocation leaf.**
    `forceClose_unrevoked` says that no secret the channel holds hashes to
    the `per_commitment_hash` of a published current commitment, in every
    state a run reaches (`Run.current_unrevoked`). So a `punish` step on
    its outputs through the hybrid leaf needs a preimage that was not
    handed over. Through the ECC leaf the step needs only a signature
    under `revocation_pubkey`, and the machine refuses it only if the
    material makes none: that the key's private half is not known before
    the secret is handed over is rule KY1 and discrete logarithms, neither
    modelled. `PqChain.Props.Unrevoked.not_revocation` is the statement
    for that case, in its witness-content form.
-/

namespace PqChain.Flow

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChain.Props

variable {k : CommitKeys} {p : PaymentKeys} {f : FundingKeys} {rule : Rule} {flags : Flags}
  {ctx : SpendContext} {d : Output} {wit : List (List UInt8)} {hash : Digest} {expiry : LockTime}
  {l : Leaf} {proof : List UInt8}

/-! ## The funding output -/

/-- **A spend of the funding output**: through `funding_ecc` with the
signature of `P_agg`, or through `funding_hybrid` with a key that has the
SHA-256 of `P_agg`, the signature of that key, and a SHRINCS signature under
each node's `pq_funding_key` (FO3). `Funding.agg` names the key. -/
def Funding (f : FundingKeys) (rule : Rule) (ctx : SpendContext) (d : Output)
    (wit : List (List UInt8)) : Prop :=
  (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit f.ecc f.pAgg.1) ∨
  ((∃ key ∈ wit, key ≠ [] ∧ Sha256.sha256 key = Sha256.sha256 f.pAgg.1 ∧
      SignedThrough rule ctx d wit f.hybrid key) ∧
    SignedThrough rule ctx d wit f.hybrid f.pq1.1 ∧
    SignedThrough rule ctx d wit f.hybrid f.pq2.1)

/-- **Every funding spend is signed for `P_agg`**, when SHA-256 has no second
preimage at `P_agg`: through the ECC leaf, or through the hybrid leaf with
`P_agg` in the witness and both nodes' SHRINCS signatures. -/
theorem Funding.agg (hkey : KeyHashBinding f.pAgg.1) (h : Funding f rule ctx d wit) :
    (rule.eccDisabled = false ∧ SignedThrough rule ctx d wit f.ecc f.pAgg.1) ∨
    (f.pAgg.1 ∈ wit ∧ SignedThrough rule ctx d wit f.hybrid f.pAgg.1 ∧
      SignedThrough rule ctx d wit f.hybrid f.pq1.1 ∧
      SignedThrough rule ctx d wit f.hybrid f.pq2.1) := by
  rcases h with h | ⟨⟨key, hmem, -, hd, hs⟩, h1, h2⟩
  · exact .inl h
  · obtain rfl := hkey key hd
    exact .inr ⟨hmem, hs, h1, h2⟩

/-- **The paths of the funding output.** Every accepted spend carries the
signature of `P_agg` through the ECC leaf, or, through the hybrid leaf, a key
with the SHA-256 of `P_agg`, that key's signature and both nodes' SHRINCS
signatures.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem funding_paths (hbind : f.output.Binding rule) (hact : Active rule flags)
    (h : Accepts rule flags ctx wit f.output) : Funding f rule ctx f.output wit := by
  rcases (f.spend_iff rule hbind hact ctx wit).mp h with ⟨hen, sig, hvia, h0⟩ |
    ⟨s2, s1, s0, key, hvia, hne, hd, h0, h1, h2⟩
  · exact .inl ⟨hen, .intro hvia (by simp) h0⟩
  · refine .inr ⟨⟨key, ?_, hne, hd, .intro hvia (by simp) h0⟩, .intro hvia (by simp) h1,
      .intro hvia (by simp) h2⟩
    obtain ⟨proof, -, rfl⟩ := hvia
    simp

/-! ## What any accepted spend of a channel output contains -/

/-- **The paths of a channel output**: the spends the base-layer rule
accepts for it, by what the output is. The anchor has no tree and no
path. -/
def Kind.Paths (rule : Rule) (ctx : SpendContext) (wit : List (List UInt8)) : Kind → Prop
  | .funding f _ => Funding f rule ctx f.output wit
  | .toLocal k _ => Delayed k rule ctx k.toLocalOutput wit ∨ Revocation k rule ctx k.toLocalOutput wit
  | .toRemote p _ => Payment p rule ctx p.output wit
  | .entry k ⟨true, .hash h, _, _⟩ =>
    TwoKey k rule ctx (k.offeredHtlc h) wit ∨ RemoteSuccess k rule ctx (k.offeredHtlc h) wit h ∨
      Revocation k rule ctx (k.offeredHtlc h) wit
  | .entry k ⟨false, .hash h, _, expiry⟩ =>
    RemoteTimeout k rule ctx (k.receivedHtlc h expiry) wit expiry ∨
      OwnerSuccess k rule ctx (k.receivedHtlc h expiry) wit h ∨
      Revocation k rule ctx (k.receivedHtlc h expiry) wit
  | .entry k ⟨true, .point, _, _⟩ =>
    TwoKey k rule ctx k.offeredPtlc wit ∨ Claim k rule ctx k.offeredPtlc wit ∨
      Revocation k rule ctx k.offeredPtlc wit
  | .entry k ⟨false, .point, _, expiry⟩ =>
    RemoteTimeout k rule ctx (k.receivedPtlc expiry) wit expiry ∨
      TwoKey k rule ctx (k.receivedPtlc expiry) wit ∨
      Revocation k rule ctx (k.receivedPtlc expiry) wit
  | .anchor _ => True

/-- **Any accepted spend of a channel output is on one of its paths.** The
witness is any witness the rule accepts for the output's tree, whoever
built it.

Hypotheses: the tree's binding hypothesis and `Active`. -/
theorem Kind.paths {kind : Kind} (hd : kind.tree = some d) (hbind : d.Binding rule)
    (hact : Active rule flags) (h : Accepts rule flags ctx wit d) : kind.Paths rule ctx wit := by
  cases kind with
  | funding f value =>
    cases hd
    exact funding_paths hbind hact h
  | toLocal k value =>
    cases hd
    exact toLocal_paths hbind hact h
  | toRemote p value =>
    cases hd
    exact toRemote_paths hbind hact h
  | entry k e =>
    cases hd
    obtain ⟨offered, lock, amount, expiry⟩ := e
    cases offered <;> cases lock
    · exact receivedHtlc_paths hbind hact h
    · exact receivedPtlc_paths hbind hact h
    · exact offeredHtlc_paths hbind hact h
    · exact offeredPtlc_paths hbind hact h
  | anchor value => cases hd

/-! ## Which leaf is at which index -/

/-- The leaves of a six-leaf tree, in the order of its proofs: the
revocation leaf of each half first. -/
theorem htlcTree_leaf {a b c d' e f' : Leaf} {i : Nat}
    (h : ((htlcTree a b c d' e f').proofs rule)[i]? = some (l, proof)) :
    [c, a, b, f', d', e][i]? = some l := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp [htlcTree, Output.proofs, TapTree.paths] at h
    simp [h.1]
  | i + 6 => simp [htlcTree, Output.proofs, TapTree.paths] at h

/-- The leaves of a `to_local` tree, in the order of its proofs. -/
theorem toLocal_leaves {i : Nat} (h : (k.toLocalOutput.proofs rule)[i]? = some (l, proof)) :
    [k.toLocal.delayEcc, k.revokeEcc, k.toLocal.delayHybrid, k.revokeHybrid][i]? = some l := by
  match i with
  | 0 | 1 | 2 | 3 =>
    simp [CommitKeys.toLocalOutput_eq_core, Output.proofs, TapTree.paths] at h
    simp [h.1]
  | i + 4 => simp [CommitKeys.toLocalOutput_eq_core, Output.proofs, TapTree.paths] at h

/-- The leaves of a `to_remote` tree, in the order of its proofs. -/
theorem toRemote_leaves {i : Nat} (h : (p.output.proofs rule)[i]? = some (l, proof)) :
    [p.ecc, p.hybrid][i]? = some l := by
  match i with
  | 0 | 1 =>
    simp [PaymentKeys.output_eq_core, Output.proofs, TapTree.paths] at h
    simp [h.1]
  | i + 2 => simp [PaymentKeys.output_eq_core, Output.proofs, TapTree.paths] at h

/-! ## From a spend through a leaf to its path -/

theorem TwoKey.of_ecc (hoff : rule.eccDisabled = false)
    (h : SpendsLeaf rule ctx d wit k.timeoutEcc) : TwoKey k rule ctx d wit := by
  obtain ⟨r, l, hvia, hl, hr⟩ := CommitKeys.timeoutEcc_spends.mp h
  exact .inl ⟨hoff, .intro hvia (by simp) hl, .intro hvia (by simp) hr⟩

theorem TwoKey.of_hybrid (h : SpendsLeaf rule ctx d wit k.timeoutHybrid) :
    TwoKey k rule ctx d wit := by
  obtain ⟨pr, r, pl, l, hvia, hl, hpl, hr, hpr⟩ := CommitKeys.timeoutHybrid_spends.mp h
  exact .inr ⟨.intro hvia (by simp) hl, .intro hvia (by simp) hpl, .intro hvia (by simp) hr,
    .intro hvia (by simp) hpr⟩

theorem RemoteSuccess.of_ecc (hoff : rule.eccDisabled = false)
    (h : SpendsLeaf rule ctx d wit (k.offeredSuccessEcc hash)) :
    RemoteSuccess k rule ctx d wit hash := by
  obtain ⟨x, r, hvia, hr, hlen, hx⟩ := CommitKeys.offeredSuccessEcc_spends.mp h
  exact ⟨.inl ⟨hoff, .intro hvia (by simp) hr⟩, x, mem_of_via hvia (by simp), hlen, hx⟩

theorem RemoteSuccess.of_hybrid (h : SpendsLeaf rule ctx d wit (k.offeredSuccessHybrid hash)) :
    RemoteSuccess k rule ctx d wit hash := by
  obtain ⟨x, pr, r, hvia, hr, hpr, hlen, hx⟩ := CommitKeys.offeredSuccessHybrid_spends.mp h
  exact ⟨.inr ⟨.intro hvia (by simp) hr, .intro hvia (by simp) hpr⟩, x,
    mem_of_via hvia (by simp), hlen, hx⟩

theorem OwnerSuccess.of_ecc (hoff : rule.eccDisabled = false)
    (h : SpendsLeaf rule ctx d wit (k.receivedSuccessEcc hash)) :
    OwnerSuccess k rule ctx d wit hash := by
  obtain ⟨r, l, x, hvia, hlen, hx, hl, hr⟩ := CommitKeys.receivedSuccessEcc_spends.mp h
  exact ⟨.inl ⟨hoff, .intro hvia (by simp) hl, .intro hvia (by simp) hr⟩, x,
    mem_of_via hvia (by simp), hlen, hx⟩

theorem OwnerSuccess.of_hybrid (h : SpendsLeaf rule ctx d wit (k.receivedSuccessHybrid hash)) :
    OwnerSuccess k rule ctx d wit hash := by
  obtain ⟨pr, r, pl, l, x, hvia, hlen, hx, hl, hpl, hr, hpr⟩ :=
    CommitKeys.receivedSuccessHybrid_spends.mp h
  exact ⟨.inr ⟨.intro hvia (by simp) hl, .intro hvia (by simp) hpl, .intro hvia (by simp) hr,
    .intro hvia (by simp) hpr⟩, x, mem_of_via hvia (by simp), hlen, hx⟩

theorem RemoteTimeout.of_ecc (hoff : rule.eccDisabled = false)
    (h : SpendsLeaf rule ctx d wit (k.receivedTimeoutEcc expiry)) :
    RemoteTimeout k rule ctx d wit expiry := by
  obtain ⟨r, hvia, hr, hd, hok⟩ := CommitKeys.receivedTimeoutEcc_spends.mp h
  exact ⟨.inl ⟨hoff, .intro hvia (by simp) hr⟩, hd, (lockTimeOk_iff rule ctx _ _).mp hok⟩

theorem RemoteTimeout.of_hybrid (h : SpendsLeaf rule ctx d wit (k.receivedTimeoutHybrid expiry)) :
    RemoteTimeout k rule ctx d wit expiry := by
  obtain ⟨pr, r, hvia, hr, hpr, hd, hok⟩ := CommitKeys.receivedTimeoutHybrid_spends.mp h
  exact ⟨.inr ⟨.intro hvia (by simp) hr, .intro hvia (by simp) hpr⟩, hd,
    (lockTimeOk_iff rule ctx _ _).mp hok⟩

theorem Claim.of_ecc (hoff : rule.eccDisabled = false) (h : SpendsLeaf rule ctx d wit k.claimEcc) :
    Claim k rule ctx d wit := by
  obtain ⟨l, r, hvia, hr, hl⟩ := CommitKeys.claimEcc_spends.mp h
  exact .inl ⟨hoff, .intro hvia (by simp) hr, .intro hvia (by simp) hl⟩

theorem Claim.of_hybrid (h : SpendsLeaf rule ctx d wit k.claimHybrid) : Claim k rule ctx d wit := by
  obtain ⟨l, pr, r, hvia, hr, hpr, hl⟩ := CommitKeys.claimHybrid_spends.mp h
  exact .inr ⟨.intro hvia (by simp) hr, .intro hvia (by simp) hpr, .intro hvia (by simp) hl⟩

theorem Revocation.of_ecc (hoff : rule.eccDisabled = false)
    (h : SpendsLeaf rule ctx d wit k.revokeEcc) : Revocation k rule ctx d wit := by
  obtain ⟨sig, hvia, hs⟩ := CommitKeys.revokeEcc_spends.mp h
  exact .inl ⟨hoff, .intro hvia (by simp) hs⟩

theorem Revocation.of_hybrid (h : SpendsLeaf rule ctx d wit k.revokeHybrid) :
    Revocation k rule ctx d wit ∧ RevealsPreimage wit k.perCommitmentHash.1 := by
  obtain ⟨pq, x, sig, hvia, hs, hx, hpq⟩ := CommitKeys.revokeHybrid_spends.mp h
  exact ⟨.inr ⟨.intro hvia (by simp) hs, .intro hvia (by simp) hpq, x, mem_of_via hvia (by simp),
    hx⟩, x, mem_of_via hvia (by simp), hx⟩

theorem Payment.of_ecc (hoff : rule.eccDisabled = false) (h : SpendsLeaf rule ctx d wit p.ecc) :
    Payment p rule ctx d wit := by
  obtain ⟨stack, hev, hvia⟩ := h
  obtain ⟨sig, rfl, hs⟩ := p.ecc_eval.mp hev
  exact .inl ⟨hoff, .intro hvia (by simp) hs⟩

theorem Payment.of_hybrid (h : SpendsLeaf rule ctx d wit p.hybrid) : Payment p rule ctx d wit := by
  obtain ⟨stack, hev, hvia⟩ := h
  obtain ⟨s0, s1, rfl, h0, h1⟩ := p.hybrid_eval.mp hev
  exact .inr ⟨.intro hvia (by simp) h0, .intro hvia (by simp) h1⟩

/-- A leaf that is not a disabled ECC leaf, and is an ECC leaf, means ECC
leaves are enabled. -/
theorem enabled_of {l : Leaf} (hkind : l.kind = .ecc)
    (hen : ¬ (l.kind = .ecc ∧ rule.eccDisabled = true)) : rule.eccDisabled = false :=
  Bool.eq_false_iff.mpr fun hd => hen ⟨hkind, hd⟩

/-! ## The path each step takes -/

/-- **The path a step is for**, as a property of a witness of the output
it spends. A step with no path of its own (`fund`, `update`, `close`, the
two publications and `bump`) has `True`. -/
def Action.Takes (rule : Rule) (ctx : SpendContext) (wit : List (List UInt8)) :
    Action → Kind → Prop
  | .sweepLocal .., .toLocal k _ => Delayed k rule ctx k.toLocalOutput wit
  | .sweepRemote .., .toRemote p _ => Payment p rule ctx p.output wit
  | .secondLevel .., .entry k ⟨false, .hash h, _, expiry⟩ =>
    OwnerSuccess k rule ctx (k.receivedHtlc h expiry) wit h
  | .secondLevel .., .entry k e => TwoKey k rule ctx (e.tree k) wit
  | .remoteSuccess .., .entry k ⟨true, .hash h, _, _⟩ =>
    RemoteSuccess k rule ctx (k.offeredHtlc h) wit h
  | .remoteTimeout .., .entry k e => RemoteTimeout k rule ctx (e.tree k) wit e.expiry
  | .ptlcClaim .., .entry k _ => Claim k rule ctx k.offeredPtlc wit
  | .punish .., .toLocal k _ => Revocation k rule ctx k.toLocalOutput wit
  | .punish .., .entry k e => Revocation k rule ctx (e.tree k) wit
  | _, _ => True

variable {unspent : List Slot} {spent : List OutPoint} {i : Nat}
  {version lockTime sequence : UInt32} {hybrid : Bool} {material : Mat} {out : TxOut} {m : Move}
  {t : Tx}

/-- The spend of the one input of a step's transaction. -/
abbrev spendOf (rule : Rule) (slot : Slot) (t : Tx) : SpendContext :=
  ⟨[slot.kind.txOut rule], 0, t⟩

theorem sweepLocal_path (h : sweepLocal rule unspent i version lockTime hybrid material out = some m)
    (ht : m.tx = some t) :
    ∃ slot k value, m.spends = [slot] ∧ slot.kind = .toLocal k value ∧
      Delayed k rule (spendOf rule slot t) k.toLocalOutput (t.inputWitness 0) := by
  unfold sweepLocal at h
  split at h
  · rename_i prevout k value hget
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      cases ht
      exact ⟨_, k, value, rfl, rfl, Props.Tests.toLocalSweep_delay ht'⟩
    · cases h
  · cases h

theorem sweepRemote_path
    (h : sweepRemote rule unspent i version lockTime sequence hybrid material out = some m)
    (ht : m.tx = some t) :
    ∃ slot p value, m.spends = [slot] ∧ slot.kind = .toRemote p value ∧
      Payment p rule (spendOf rule slot t) p.output (t.inputWitness 0) := by
  unfold sweepRemote at h
  split at h
  · rename_i prevout p value hget
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      cases ht
      refine ⟨_, p, value, rfl, rfl, ?_⟩
      obtain ⟨l, proof, hget, hen, hsp⟩ :=
        assemble_spends ht' (d := p.output) (i := 0) (by simp) rfl
      cases hybrid
      · have hl := toRemote_leaves hget
        simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero,
          Option.some.injEq] at hl
        subst hl
        exact Payment.of_ecc (enabled_of rfl hen) hsp
      · have hl := toRemote_leaves hget
        simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hl
        subst hl
        exact Payment.of_hybrid hsp
    · cases h
  · cases h

theorem secondLevel_path (h : secondLevel rule unspent i hybrid material = some m)
    (ht : m.tx = some t) :
    ∃ slot k e, m.spends = [slot] ∧ slot.kind = .entry k e ∧
      (Action.secondLevel i hybrid material).Takes rule (spendOf rule slot t) (t.inputWitness 0)
        (.entry k e) := by
  unfold secondLevel at h
  split at h
  · rename_i prevout k e hget
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t', ht', rfl⟩ := h
    cases ht
    refine ⟨_, k, e, rfl, rfl, ?_⟩
    obtain ⟨l, proof, hget, hen, hsp⟩ :=
      assemble_spends ht' (d := e.tree k) (i := 0) (by simp) rfl
    obtain ⟨offered, lock, amount, expiry⟩ := e
    cases offered <;> cases lock <;> cases hybrid <;>
      (have hl := htlcTree_leaf hget
       simp only [secondLevelLeaf, List.getElem?_cons_succ, List.getElem?_cons_zero,
         Option.some.injEq] at hl
       subst hl)
    · exact OwnerSuccess.of_ecc (enabled_of rfl hen) hsp
    · exact OwnerSuccess.of_hybrid hsp
    · exact TwoKey.of_ecc (enabled_of rfl hen) hsp
    · exact TwoKey.of_hybrid hsp
    · exact TwoKey.of_ecc (enabled_of rfl hen) hsp
    · exact TwoKey.of_hybrid hsp
    · exact TwoKey.of_ecc (enabled_of rfl hen) hsp
    · exact TwoKey.of_hybrid hsp
  · cases h

theorem remoteSuccess_path
    (h : remoteSuccess rule unspent i version lockTime sequence hybrid material out = some m)
    (ht : m.tx = some t) :
    ∃ slot k hash amount expiry, m.spends = [slot] ∧
      slot.kind = .entry k ⟨true, .hash hash, amount, expiry⟩ ∧
      RemoteSuccess k rule (spendOf rule slot t) (k.offeredHtlc hash) (t.inputWitness 0) hash := by
  unfold remoteSuccess at h
  split at h
  · rename_i prevout k hash amount expiry hget
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      cases ht
      refine ⟨_, k, hash, amount, expiry, rfl, rfl, ?_⟩
      obtain ⟨l, proof, hget, hen, hsp⟩ :=
        assemble_spends ht' (d := k.offeredHtlc hash) (i := 0) (by simp) rfl
      cases hybrid <;>
        (have hl := htlcTree_leaf hget
         simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ,
           List.getElem?_cons_zero, Option.some.injEq] at hl
         subst hl)
      · exact RemoteSuccess.of_ecc (enabled_of rfl hen) hsp
      · exact RemoteSuccess.of_hybrid hsp
    · cases h
  · cases h

theorem remoteTimeout_path
    (h : remoteTimeout rule unspent i version lockTime sequence hybrid material out = some m)
    (ht : m.tx = some t) :
    ∃ slot k e, m.spends = [slot] ∧ slot.kind = .entry k e ∧
      RemoteTimeout k rule (spendOf rule slot t) (e.tree k) (t.inputWitness 0) e.expiry := by
  unfold remoteTimeout at h
  split at h
  · rename_i prevout k lock amount expiry hget
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      cases ht
      refine ⟨_, k, ⟨false, lock, amount, expiry⟩, rfl, rfl, ?_⟩
      obtain ⟨l, proof, hget, hen, hsp⟩ := assemble_spends ht'
        (d := Entry.tree k ⟨false, lock, amount, expiry⟩) (i := 0) (by simp) rfl
      cases lock <;> cases hybrid <;>
        (have hl := htlcTree_leaf hget
         simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ,
           List.getElem?_cons_zero, Option.some.injEq] at hl
         subst hl)
      · exact RemoteTimeout.of_ecc (enabled_of rfl hen) hsp
      · exact RemoteTimeout.of_hybrid hsp
      · exact RemoteTimeout.of_ecc (enabled_of rfl hen) hsp
      · exact RemoteTimeout.of_hybrid hsp
    · cases h
  · cases h

theorem ptlcClaim_path (h : ptlcClaim rule unspent i hybrid material = some m)
    (ht : m.tx = some t) :
    ∃ slot k amount expiry, m.spends = [slot] ∧
      slot.kind = .entry k ⟨true, .point, amount, expiry⟩ ∧
      Claim k rule (spendOf rule slot t) k.offeredPtlc (t.inputWitness 0) := by
  unfold ptlcClaim at h
  split at h
  · rename_i prevout k amount expiry hget
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t', ht', rfl⟩ := h
    cases ht
    refine ⟨_, k, amount, expiry, rfl, rfl, ?_⟩
    obtain ⟨l, proof, hget, hen, hsp⟩ :=
      assemble_spends ht' (d := k.offeredPtlc) (i := 0) (by simp) rfl
    cases hybrid <;>
      (have hl := htlcTree_leaf hget
       simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ,
         List.getElem?_cons_zero, Option.some.injEq] at hl
       subst hl)
    · exact Claim.of_ecc (enabled_of rfl hen) hsp
    · exact Claim.of_hybrid hsp
  · cases h

/-- The keys of the commitment an output belongs to, when the output has
revocation leaves: `to_local`, a second-level output, and an HTLC or PTLC
output. -/
def Kind.commitKeys : Kind → Option CommitKeys
  | .toLocal k _ => some k
  | .entry k _ => some k
  | _ => none

/-- **A `punish` step spends through the revocation leaf it chose.** Its
one input spends an output with revocation leaves, of a commitment with
keys `k`, through `htlc_revoke_hybrid` when asked for the hybrid leaf and
through `htlc_revoke_ecc` otherwise, in which case ECC leaves are
enabled. -/
theorem punish_spends
    (h : punish rule unspent i version lockTime sequence hybrid material out = some m)
    (ht : m.tx = some t) :
    ∃ slot k d, m.spends = [slot] ∧ slot.kind.commitKeys = some k ∧ slot.kind.tree = some d ∧
      SpendsLeaf rule (spendOf rule slot t) d (t.inputWitness 0)
        (if hybrid then k.revokeHybrid else k.revokeEcc) ∧
      (hybrid = false → rule.eccDisabled = false) := by
  unfold punish at h
  split at h
  · rename_i prevout k value hget
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      cases ht
      refine ⟨_, k, k.toLocalOutput, rfl, rfl, rfl, ?_⟩
      obtain ⟨l, proof, hget, hen, hsp⟩ :=
        assemble_spends ht' (d := k.toLocalOutput) (i := 0) (by simp) rfl
      cases hybrid <;>
        (have hl := toLocal_leaves hget
         simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ,
           List.getElem?_cons_zero, Option.some.injEq] at hl
         subst hl)
      · exact ⟨hsp, fun _ => enabled_of rfl hen⟩
      · exact ⟨hsp, by simp⟩
    · cases h
  · rename_i prevout k e hget
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      cases ht
      refine ⟨_, k, e.tree k, rfl, rfl, rfl, ?_⟩
      obtain ⟨l, proof, hget, hen, hsp⟩ :=
        assemble_spends ht' (d := e.tree k) (i := 0) (by simp) rfl
      obtain ⟨offered, lock, amount, expiry⟩ := e
      cases offered <;> cases lock <;> cases hybrid <;>
        (have hl := htlcTree_leaf hget
         simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ,
           List.getElem?_cons_zero, Option.some.injEq] at hl
         subst hl) <;>
        first
          | exact ⟨hsp, fun _ => enabled_of rfl hen⟩
          | exact ⟨hsp, by simp⟩
    · cases h
  · cases h

/-- **Every resolution step takes the path it is for.** In the
transaction of a step from a published commitment, the one channel output
the step spends is spent along the step's path: the witness the builder
made is `Delayed` for `sweepLocal`, `Payment` for `sweepRemote`, `TwoKey`
or `OwnerSuccess` for `secondLevel`, `RemoteSuccess`, `RemoteTimeout`,
`Claim` for `ptlcClaim`, and `Revocation` for `punish`.

Hypothesis: the step exists. No binding hypothesis: the leaf comes from
the builder's choice of index. -/
theorem fire_path {a : Action} (h : fire rule ⟨.published unspent, spent⟩ a = some m)
    (ht : m.tx = some t) :
    ∃ slot, m.spends = [slot] ∧
      a.Takes rule (spendOf rule slot t) (t.inputWitness 0) slot.kind := by
  replace h : step rule (.published unspent) a = some m := (fire_step h).1
  cases a with
  | fund | update | close | forceClose | publishRevoked => simp [step] at h
  | sweepLocal i version lockTime hybrid material out =>
    obtain ⟨slot, k, value, hs, hk, hp⟩ := sweepLocal_path h ht
    exact ⟨slot, hs, by rw [hk]; exact hp⟩
  | sweepRemote i version lockTime sequence hybrid material out =>
    obtain ⟨slot, p, value, hs, hk, hp⟩ := sweepRemote_path h ht
    exact ⟨slot, hs, by rw [hk]; exact hp⟩
  | secondLevel i hybrid material =>
    obtain ⟨slot, k, e, hs, hk, hp⟩ := secondLevel_path h ht
    exact ⟨slot, hs, by rw [hk]; exact hp⟩
  | remoteSuccess i version lockTime sequence hybrid material out =>
    obtain ⟨slot, k, hash, amount, expiry, hs, hk, hp⟩ := remoteSuccess_path h ht
    exact ⟨slot, hs, by rw [hk]; exact hp⟩
  | remoteTimeout i version lockTime sequence hybrid material out =>
    obtain ⟨slot, k, e, hs, hk, hp⟩ := remoteTimeout_path h ht
    exact ⟨slot, hs, by rw [hk]; exact hp⟩
  | ptlcClaim i hybrid material =>
    obtain ⟨slot, k, amount, expiry, hs, hk, hp⟩ := ptlcClaim_path h ht
    exact ⟨slot, hs, by rw [hk]; exact hp⟩
  | punish i version lockTime sequence hybrid material out =>
    obtain ⟨slot, k, d, hs, hk, hd, hsp, hoff⟩ := punish_spends h ht
    refine ⟨slot, hs, ?_⟩
    have hrev : Revocation k rule (spendOf rule slot t) d (t.inputWitness 0) := by
      cases hybrid
      · exact Revocation.of_ecc (hoff rfl) hsp
      · exact (Revocation.of_hybrid hsp).1
    obtain ⟨outpoint, kind⟩ := slot
    cases kind <;> simp only [Kind.commitKeys, Option.some.injEq, reduceCtorEq] at hk
    · subst hk
      cases hd
      exact hrev
    · subst hk
      cases hd
      exact hrev
  | bump i lockTime coin out =>
    have hb : bump rule unspent i lockTime coin out = some m := h
    unfold bump at hb
    split at hb
    · split at hb
      · simp only [Option.map_eq_some_iff] at hb
        obtain ⟨t', -, rfl⟩ := hb
        exact ⟨_, rfl, trivial⟩
      · cases hb
    · cases hb

/-! ## The revocation hand-off -/

variable {ch : Channel}

/-- **The revocation hand-off, as data** (MV1, MV3). After an `update`
step the channel's commitments are the new ones, and the channel holds,
for each of the two commitments the step revoked, a secret that hashes to
that commitment's `per_commitment_hash`. Everything it held before, it
still holds. -/
theorem update_hands_over {opener acceptor : Commitment} {openerSecret acceptorSecret : List UInt8}
    (h : fire rule ⟨.funded ch, spent⟩ (.update opener acceptor openerSecret acceptorSecret) =
      some m) :
    ∃ ch', m.next = .funded ch' ∧ m.tx = none ∧ ch'.opener = opener ∧ ch'.acceptor = acceptor ∧
      (⟨ch.opener, openerSecret⟩ : Revoked) ∈ ch'.revoked ∧
      (⟨ch.acceptor, acceptorSecret⟩ : Revoked) ∈ ch'.revoked ∧
      Channel.Reveals ch.opener openerSecret ∧ Channel.Reveals ch.acceptor acceptorSecret ∧
      ∀ r ∈ ch.revoked, r ∈ ch'.revoked := by
  have hu : ch.updated opener acceptor openerSecret acceptorSecret = some m := (fire_step h).1
  unfold Channel.updated at hu
  split at hu
  · rename_i hg
    cases hu
    exact ⟨_, rfl, rfl, rfl, rfl, by simp, by simp, hg.2.2.1, hg.2.2.2.1, fun r hr => by simp [hr]⟩
  · cases hu

/-- The outputs of a commitment that have revocation leaves carry the
commitment's keys. -/
theorem slots_commitKeys {c : Commitment} {txid : Hash256} {slot : Slot}
    (h : slot ∈ c.slots rule txid) {k : CommitKeys} (hk : slot.kind.commitKeys = some k) :
    k = c.keys := by
  simp only [Commitment.slots, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨p, -, kind, hkind, rfl⟩ := h
  cases hr : p.1.role <;> simp only [hr, Commitment.kindOf, Option.some.injEq,
    Option.map_eq_some_iff] at hkind
  · subst hkind
    simpa [Kind.commitKeys] using hk.symm
  · subst hkind
    simp [Kind.commitKeys] at hk
  · subst hkind
    simp [Kind.commitKeys] at hk
  · obtain ⟨e, -, rfl⟩ := hkind
    simpa [Kind.commitKeys] using hk.symm

/-- **A published revoked commitment is one whose secret the channel
holds.** When `publishRevoked n` is a step from a channel that satisfies
the invariant, the `n`th revoked commitment `r` is the one published, and
every output of the next state that has revocation leaves has
`per_commitment_hash` equal to the SHA-256 of `r.secret`, the secret its
owner handed over in the `update` step that revoked it. -/
theorem publishRevoked_secret {n leaf : Nat} (hwf : ch.Wf)
    (h : fire rule ⟨.funded ch, spent⟩ (.publishRevoked n leaf material) = some m) :
    ∃ r, ch.revoked[n]? = some r ∧ ∀ slot ∈ m.next.slots, ∀ k,
      slot.kind.commitKeys = some k → Sha256.sha256 r.secret = k.perCommitmentHash.1 := by
  have hp : (ch.revoked[n]?.bind fun r => ch.publish rule r.commitment leaf material) = some m :=
    (fire_step h).1
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨r, hr, hp⟩ := hp
  simp only [Channel.publish, Option.map_eq_some_iff] at hp
  obtain ⟨t, -, rfl⟩ := hp
  refine ⟨r, hr, ?_⟩
  intro slot hslot k hk
  rw [slots_commitKeys hslot hk]
  exact (hwf.revoked r (List.mem_of_getElem? hr)).2

/-- **What a `punish` step's witness needs** (FC6). The step spends an
output with revocation leaves, of a commitment with keys `k`. Its witness
has an item that verifies under `revocation_pubkey` on the transaction's
message for a revocation leaf, by `PqChain.Props.Revocation.p521`. When
the step goes through the hybrid leaf, the witness also has a preimage of
`per_commitment_hash`, which is what `publishRevoked_secret` says the
channel holds.

Hypothesis: the step exists. Nothing here says the signature under
`revocation_pubkey` can be made from the secret: rule KY1 is not
modelled. -/
theorem punish_needs
    (h : fire rule ⟨.published unspent, spent⟩
      (.punish i version lockTime sequence hybrid material out) = some m) (ht : m.tx = some t) :
    ∃ slot k, m.spends = [slot] ∧ slot.kind.commitKeys = some k ∧
      (∃ l, (l = k.revokeEcc ∨ l = k.revokeHybrid) ∧ ∃ item ∈ t.inputWitness 0,
        VerifiesP521 rule (spendOf rule slot t) l item k.revocation.1) ∧
      (hybrid = true → RevealsPreimage (t.inputWitness 0) k.perCommitmentHash.1) := by
  obtain ⟨slot, k, d, hs, hk, -, hsp, hoff⟩ := punish_spends (fire_step h).1 ht
  refine ⟨slot, k, hs, hk, ?_, ?_⟩
  · cases hybrid
    · exact (Revocation.of_ecc (hoff rfl) hsp).p521
    · exact (Revocation.of_hybrid hsp).1.p521
  · rintro rfl
    exact (Revocation.of_hybrid hsp).2

/-! ## A current commitment is not a revoked one -/

/-- The channel of a funded state a run reaches satisfies the channel's
invariant. -/
theorem Run.funded_wf {s : State} {ms : List Move} (h : Run rule .start ms s)
    (hp : s.phase = .funded ch) : ch.Wf := by
  have hwf := h.wf (show State.start.Wf from trivial)
  simp only [State.Wf, hp] at hwf
  exact hwf

/-- **No secret the channel holds is a current commitment's.** In every
funded state a run from the first state reaches, the two current
commitments have the same commitment number, every revoked commitment's
number is below it, and no secret the channel holds hashes to the
`per_commitment_hash` of a current commitment.

No hypothesis beyond the run: `update` advances each number by one and
refuses a `per_commitment_hash` the channel has used. -/
theorem Run.current_unrevoked {s : State} {ms : List Move} (h : Run rule .start ms s)
    (hp : s.phase = .funded ch) :
    ch.number ch.acceptor = ch.number ch.opener ∧
      ∀ r ∈ ch.revoked, ch.number r.commitment < ch.number ch.opener ∧
        Sha256.sha256 r.secret ≠ Channel.hashOf ch.opener ∧
        Sha256.sha256 r.secret ≠ Channel.hashOf ch.acceptor := by
  have hwf := h.funded_wf hp
  refine ⟨hwf.level, fun r hr => ⟨hwf.below r hr, ?_, ?_⟩⟩
  · exact fun e => (hwf.unrevoked r hr).1 ((hwf.revoked r hr).2.symm.trans e)
  · exact fun e => (hwf.unrevoked r hr).2 ((hwf.revoked r hr).2.symm.trans e)

/-- **A current commitment, published, has no secret in the channel.**
When `forceClose` is a step from a channel that satisfies the invariant,
no secret the channel holds hashes to the `per_commitment_hash` of an
output of the next state that has revocation leaves.

With `punish_needs`: a `punish` step on such an output through the hybrid
leaf needs a preimage of that `per_commitment_hash`, and none of the
secrets handed over in an `update` is one. Through the ECC leaf it needs
only a signature under `revocation_pubkey`, and what that key's private
half follows from is rule KY1, which is not modelled. -/
theorem forceClose_unrevoked {who : Node} {leaf : Nat} (hwf : ch.Wf)
    (h : fire rule ⟨.funded ch, spent⟩ (.forceClose who leaf material) = some m) :
    ∀ slot ∈ m.next.slots, ∀ k, slot.kind.commitKeys = some k →
      ∀ r ∈ ch.revoked, Sha256.sha256 r.secret ≠ k.perCommitmentHash.1 := by
  have hp : ch.publish rule (ch.current who) leaf material = some m := (fire_step h).1
  simp only [Channel.publish, Option.map_eq_some_iff] at hp
  obtain ⟨t, -, rfl⟩ := hp
  intro slot hslot k hk r hr e
  rw [slots_commitKeys hslot hk] at e
  have hrev : Sha256.sha256 r.secret = Channel.hashOf r.commitment := (hwf.revoked r hr).2
  cases who
  · exact (hwf.unrevoked r hr).1 (hrev.symm.trans e)
  · exact (hwf.unrevoked r hr).2 (hrev.symm.trans e)

end PqChain.Flow
