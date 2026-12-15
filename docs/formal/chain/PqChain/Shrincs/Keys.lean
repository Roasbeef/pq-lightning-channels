import PqChain.Shrincs.Leaves
import PqChain.Ecc.Derive
import PqChannels.Ledger.Properties
/-!
  # The SHRINCS keys of a node: generation and counters (KY3 to KY11)

  Document 2, section 2.2, of the spec gives each node five kinds of
  SHRINCS key. This module generates each with btclean's model of btcd's
  `GenerateKey` (`LayoutKey.generate`) and says which counter signs what,
  rule by rule. Where the spec does not fix a derivation, the derivation is
  a field of `Params`, a named parameter, and no value is chosen for it.

  | Rule | Key | Generated from | Counter | Here |
  |---|---|---|---|---|
  | KY3, KY4 | `pq_funding_key` | `Params.fixedSeed s .funding`, layout `fundingLayout`, both paths | the commitment number (LF1) | `fixedKey`; the signer is `PqChain.Shrincs.Signer` |
  | KY3, KY5, KY6 | `pq_revocation_key` | `fixedSeed s .revocation`, layout `fixedLayout`, both paths | the node's own, or stateless | `fixedKey`, `fixed_no_leaf_reuse`, `lost_stateless` |
  | KY3, KY5 | `pq_delayed_key` | `fixedSeed s .delayed`, as above | as above | as above |
  | KY3, KY5, KY11 | `pq_payment_key` | `fixedSeed s .payment`, as above | as above | as above; `commitKeysOf_keys` |
  | KY8, KY9 | the signer's `pq_htlc_key`, fresh for each commitment | `signerSeed s n (contentHash c)`, layout `signerLayout k` for `k` HTLC outputs | leaf `i` signs the `i`-th second-level transaction | `signerKey`, `signer_leaves`, `signerKey_of_hash`, `signer_no_leaf_reuse` |
  | KY10 | the owner's `local_pq_htlc_key` | `ownerSeed s n`, layout `ownerLayout` | as above | `ownerKey`, `owner_leaves`, `own_unique`, `owner_no_leaf_reuse` |

  ## The named parameters

  The spec leaves each of these open, and `Params` takes each as given:

  - `fixedSeed`: how a node's fixed keys are derived from its seed. KY3 says
    they are sent once and fixed; nothing says how they are made.
  - `contentHash`: the hash of rule KY9 over a commitment's contents other
    than the SHRINCS HTLC keys. KY9 says the encoding is the node's own.
  - `signerSeed`: KY9's derivation from the channel seed, the commitment
    number and that hash. KY9 names the inputs, not the function.
  - `ownerSeed`: KY10's derivation from a seed and the commitment number
    alone, again with the inputs named and the function not.
  - `fundingLayout`, `fixedLayout`, `signerLayout`, `ownerLayout`: the
    trees. Rule LF3 takes a balanced tree with a reserve at the top for the
    funding key, and `pqsig` proposes the closing layout instead
    (`PqChain.Shrincs.Closing`); KY8 says the signer's HTLC tree has exactly
    one leaf for each second-level transaction; KY10 sizes the owner's tree
    for the sum of the two nodes' `max_accepted_htlcs`; the fixed keys' depth
    is the size tables' (appendix A), not a rule. The fields carry only what
    the rules require: validity, and enough leaves.
  - `htlcMode`: whether the per-commitment HTLC keys also have the
    stateless path. KY8 calls them stateful and says no more.

  ## The named hypotheses

  The theorems that a fresh key does not share a leaf with another need the
  derivations to separate their inputs, which no theorem can give for a
  real hash. They are hypotheses of the theorems that use them, by name:

  - `HashSeparates`: two commitments signed at the same number with the
    same `contentHash` have the same contents.
  - `SignerSeparates`: two signer HTLC keys from different pairs of number
    and hash have different `(leafSeed, pkSeed)`, so no leaf of one is a
    leaf of the other. It stands for collision resistance of `signerSeed`
    and of btclean's `layoutLeafSeed`.
  - `OwnerSeparates`: the same for the owner's keys at different numbers.

  ## A finding about KY8

  `Layout.leaf` gives no stateful leaf to a layout with one leaf
  (`one_leaf_stateless`): the smallest tree with a stateful leaf has two. So
  a commitment with one HTLC output cannot have a `pq_htlc_key` whose tree
  has "exactly one leaf for each second-level transaction" as KY8 words it,
  under btcd's layouts. `Params.signerLayout_fits` asks only for at least
  as many leaves as outputs. This is reported, not decided.

  Nothing here says a signature cannot be forged, or that the keys are
  secret.
-/

namespace PqChain.Shrincs.Keys

open BtcLean.Shrincs

/-- The fixed SHRINCS keys of a node (rule KY3). -/
inductive Fixed where
  /-- `pq_funding_key` (KY4). -/
  | funding
  /-- `pq_revocation_key` (KY6). -/
  | revocation
  /-- `pq_delayed_key`. -/
  | delayed
  /-- `pq_payment_key` (KY11). -/
  | payment
  deriving DecidableEq, Repr

/-- One untrimmed HTLC or PTLC of a commitment, as rule KY9 lists what is
hashed. -/
structure Htlc where
  /-- The HTLC's id. -/
  id : Nat
  /-- Its direction: offered by the commitment's owner. -/
  offered : Bool
  /-- Its amount in millisatoshis. -/
  amount : Nat
  /-- The payment hash, or a PTLC's payment point (rule PT21). -/
  lock : List UInt8
  /-- `cltv_expiry`. -/
  expiry : Nat
  deriving DecidableEq, Repr

/-- The contents of a commitment that rule KY9 hashes: everything other
than the SHRINCS HTLC keys. -/
structure Contents where
  /-- The owner's balance. -/
  toLocal : Nat
  /-- The other node's balance. -/
  toRemote : Nat
  /-- The untrimmed HTLCs, in the order of their outputs. -/
  htlcs : List Htlc
  deriving DecidableEq, Repr

/-- The derivations and layouts the spec does not fix, each a named
parameter, with what the rules require of them. -/
structure Params where
  /-- The 48-byte seed of each fixed key, from a node's seed. Not specified
  (KY3). -/
  fixedSeed : List UInt8 → Fixed → List UInt8
  fixedSeed_length : ∀ s r, (fixedSeed s r).length = 48
  /-- The funding key's layout: LF3's balanced tree, or `pqsig`'s closing
  layout. -/
  fundingLayout : BtcLean.Shrincs.Layout
  fundingLayout_valid : fundingLayout.valid = true
  /-- The layout of `pq_revocation_key`, `pq_delayed_key` and
  `pq_payment_key`. -/
  fixedLayout : BtcLean.Shrincs.Layout
  fixedLayout_valid : fixedLayout.valid = true
  /-- The most HTLC outputs a commitment can hold: the sum of the two
  nodes' `max_accepted_htlcs` (KY10). -/
  maxHtlcs : Nat
  /-- KY9's hash of a commitment's contents. Its encoding is the node's own. -/
  contentHash : Contents → List UInt8
  /-- KY9's derivation of the signer's HTLC key seed from the channel seed,
  the commitment number and the hash. Not specified. -/
  signerSeed : List UInt8 → Nat → List UInt8 → List UInt8
  signerSeed_length : ∀ s n h, (signerSeed s n h).length = 48
  /-- KY8's tree for a commitment with `k` HTLC outputs. -/
  signerLayout : Nat → BtcLean.Shrincs.Layout
  signerLayout_valid : ∀ k, (signerLayout k).valid = true
  /-- Every HTLC output of a commitment with at most `maxHtlcs` of them has
  a stateful leaf. KY8 asks for exactly one leaf each, which
  `one_leaf_stateless` shows is not possible for one output. -/
  signerLayout_fits : ∀ k, 0 < k → k ≤ maxHtlcs →
    (signerLayout k).depth ≠ 0 ∧ k ≤ (signerLayout k).last + 1
  /-- KY10's derivation of the owner's HTLC key seed from a seed and the
  commitment number alone. Not specified. -/
  ownerSeed : List UInt8 → Nat → List UInt8
  ownerSeed_length : ∀ s n, (ownerSeed s n).length = 48
  /-- KY10's tree, one for every commitment. -/
  ownerLayout : BtcLean.Shrincs.Layout
  ownerLayout_valid : ownerLayout.valid = true
  /-- KY10: the owner's tree has a stateful leaf for each of `maxHtlcs`
  outputs. -/
  ownerLayout_fits : ownerLayout.depth ≠ 0 ∧ maxHtlcs ≤ ownerLayout.last + 1
  /-- The mode of the per-commitment HTLC keys, which sign statefully. -/
  htlcMode : Mode
  htlcMode_stateful : htlcMode.stateful = true

/-- `LayoutKey.generate` returns a key for a 48-byte seed and a valid
layout. -/
theorem generate_isSome {seed : List UInt8} {t : BtcLean.Shrincs.Layout} (mode : Mode)
    (hs : seed.length = 48) (hv : t.valid = true) :
    (LayoutKey.generate seed t mode).isSome := by
  simp [LayoutKey.generate, hs, hv]

/-- **A layout with one leaf has no stateful leaf.** The smallest tree with
a stateful leaf has two leaves, so KY8's "exactly one leaf for each
second-level transaction" cannot hold for one HTLC output. -/
theorem one_leaf_stateless (t : BtcLean.Shrincs.Layout) (h : t.last = 0) (c : Nat) :
    t.leaf c = none := by
  have hd : t.depth = 0 := by
    cases t with
    | unbalanced d => simpa [Layout.last, Layout.depth] using h
    | balanced d =>
      simp only [Layout.last] at h
      simp only [Layout.depth]
      rcases d with _ | d
      · rfl
      · have : 2 ≤ 2 ^ (d + 1) := by
          rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega
        omega
    | join l r => simp [Layout.last] at h
  simp [Layout.leaf, hd]

/-- A ledger run with every commitment the node has held as its own, newest
first. -/
inductive OwnLog : PqChannels.Ledger.Ledger → List PqChannels.Ledger.Commitment → Prop
  | new (lesser : Bool) :
      OwnLog (PqChannels.Ledger.Ledger.new lesser) [(PqChannels.Ledger.Ledger.new lesser).loc]
  | step {l l' : PqChannels.Ledger.Ledger} {s : PqChannels.Ledger.Step}
      {h : List PqChannels.Ledger.Commitment} (op : PqChannels.Ledger.Op) :
      OwnLog l h → l.exec op = .ok (l', s) → OwnLog l' (l'.loc :: h)

/-- The invariant of `OwnLog`: every held commitment is at most as high as
the current one and equal to it at its height, and the held commitments
have one commitment per height. -/
theorem ownLog_inv {l : PqChannels.Ledger.Ledger} {h : List PqChannels.Ledger.Commitment}
    (hr : OwnLog l h) :
    (∀ c ∈ h, c.height ≤ l.loc.height ∧ (c.height = l.loc.height → c = l.loc)) ∧
      ∀ c ∈ h, ∀ c' ∈ h, c.height = c'.height → c = c' := by
  induction hr with
  | new lesser =>
    refine ⟨fun c hc => ?_, fun c hc c' hc' _ => ?_⟩
    · simp only [List.mem_singleton] at hc; subst hc; exact ⟨le_rfl, fun _ => rfl⟩
    · simp only [List.mem_singleton] at hc hc'; rw [hc, hc']
  | @step l l' s h op _ he ih =>
    obtain ⟨hb, hu⟩ := ih
    by_cases hne : l'.loc = l.loc
    · rw [hne]
      refine ⟨fun c hc => ?_, fun c hc c' hc' hcc => ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨le_rfl, fun _ => rfl⟩
        · exact hb c hc
      · rcases List.mem_cons.1 hc with rfl | hc <;> rcases List.mem_cons.1 hc' with rfl | hc'
        · rfl
        · exact ((hb c' hc').2 hcc.symm).symm
        · exact (hb c hc).2 hcc
        · exact hu c hc c' hc' hcc
    · obtain ⟨m, -, -, hm, hl'⟩ := PqChannels.Ledger.both_halves he hne
      have hgt : l.loc.height < l'.loc.height := by omega
      refine ⟨fun c hc => ?_, fun c hc c' hc' hcc => ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨le_rfl, fun _ => rfl⟩
        · have := (hb c hc).1
          exact ⟨by omega, fun h => by omega⟩
      · rcases List.mem_cons.1 hc with rfl | hc <;> rcases List.mem_cons.1 hc' with rfl | hc'
        · rfl
        · have := (hb c' hc').1; omega
        · have := (hb c hc).1; omega
        · exact hu c hc c' hc' hcc

/-- **One own commitment per number, from the ledger model.** Over
every run of a node, under any peer messages and with a restart at any
point, two commitments the node has held as its own at the same number are
the same commitment. This is what KY10 takes from rule C7: "a node accepts
one commitment for each of its own commitment numbers". -/
theorem own_unique {l : PqChannels.Ledger.Ledger} {h : List PqChannels.Ledger.Commitment}
    (hr : OwnLog l h) {c c' : PqChannels.Ledger.Commitment} (hc : c ∈ h) (hc' : c' ∈ h)
    (hh : c.height = c'.height) : c = c' :=
  (ownLog_inv hr).2 c hc c' hc' hh

/-- A generated key has the mode it was generated with. -/
theorem generate_mode {seed : List UInt8} {t : BtcLean.Shrincs.Layout} {mode : Mode}
    {k : LayoutKey} (h : LayoutKey.generate seed t mode = some k) : k.mode = mode := by
  unfold LayoutKey.generate at h
  split at h
  · cases h
  · cases h; rfl

variable (P : Params)

namespace Params

/-! ## The fixed keys (KY3, KY4, KY5, KY11) -/

/-- A node's fixed key of a role, from its seed `s`. The funding key has the
funding layout; both paths are enabled, since rules LF8 and KY5 need the
stateless path. -/
def fixedKey (s : List UInt8) (r : Fixed) : Option LayoutKey :=
  LayoutKey.generate (P.fixedSeed s r)
    (if r = .funding then P.fundingLayout else P.fixedLayout) .both

/-- Every fixed key is generated, and has a valid layout. -/
theorem fixedKey_spec (s : List UInt8) (r : Fixed) :
    ∃ k, P.fixedKey s r = some k ∧ k.layout.valid = true := by
  have hv : (if r = .funding then P.fundingLayout else P.fixedLayout).valid = true := by
    split
    · exact P.fundingLayout_valid
    · exact P.fixedLayout_valid
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1
    (generate_isSome .both (P.fixedSeed_length s r) hv)
  exact ⟨k, hk, (generate_valid hk).1 ▸ hv⟩

/-- **KY5: with its own counter, a fixed key reuses no leaf.** A fixed key
that signs from a counter of its own, kept as the counter model of
`docs/formal/lean` keeps it (persist a higher counter before signing,
restart from the disk counter after a crash), never signs two messages with
one leaf, in any order of persist, sign and crash steps. -/
theorem fixed_no_leaf_reuse {s : List UInt8} {r : Fixed} {k : LayoutKey}
    (hk : P.fixedKey s r = some k) {run : PqChannels.Leaf.Raw (List UInt8)}
    (h : PqChannels.Leaf.Reach true run) : NoReuseOn (leafLog k run.log) := by
  have hv : k.layout.valid = true := by
    obtain ⟨k', hk', hv⟩ := P.fixedKey_spec s r
    rw [hk] at hk'; cases hk'; exact hv
  exact noReuse_leafLog hv (PqChannels.Leaf.no_leaf_reuse h)

/-- **KY5 and LF8: a node that may have lost its counter signs statelessly**,
and a fixed key can: with no counter, `LayoutKey.sign` makes the stateless
signature, which uses no one-time leaf. -/
theorem lost_stateless {s : List UInt8} {r : Fixed} {k : LayoutKey}
    (hk : P.fixedKey s r = some k) (m : List UInt8) {ctx : List UInt8}
    (hctx : ctx.length ≤ 255) : k.sign m ctx none = .ok (k.signStateless m ctx) := by
  have hmode : k.mode = .both := generate_mode hk
  unfold LayoutKey.sign
  simp [show ¬ 255 < ctx.length by omega, hmode, Mode.stateless]

/-! ## The signer's HTLC key, fresh for each commitment (KY8, KY9) -/

/-- The signer's `pq_htlc_key` for commitment number `n` with contents `c`,
from the channel seed `s` (KY9). Its tree has a leaf for each HTLC output
(KY8). -/
def signerKey (s : List UInt8) (n : Nat) (c : Contents) : Option LayoutKey :=
  LayoutKey.generate (P.signerSeed s n (P.contentHash c)) (P.signerLayout c.htlcs.length)
    P.htlcMode

/-- **KY9: a retransmission gets the same key.** The key depends on the
contents only through their hash and their number of HTLC outputs, so a
commitment signed again gets the same key and, the signer being a
function, the same signatures. -/
theorem signerKey_of_hash (s : List UInt8) (n : Nat) {c c' : Contents}
    (hh : P.contentHash c = P.contentHash c') (hl : c.htlcs.length = c'.htlcs.length) :
    P.signerKey s n c = P.signerKey s n c' := by
  simp only [signerKey, hh, hl]

/-- The signer's key for a commitment is generated, with its layout. -/
theorem signerKey_spec (s : List UInt8) (n : Nat) (c : Contents) :
    ∃ k, P.signerKey s n c = some k ∧ k.layout = P.signerLayout c.htlcs.length := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1
    (generate_isSome P.htlcMode (P.signerSeed_length s n _) (P.signerLayout_valid _))
  exact ⟨k, hk, (generate_valid hk).1⟩

/-- **KY8: each second-level transaction has its own stateful leaf.** For
`i` below the number of HTLC outputs, at most `maxHtlcs`, counter `i` of
the signer's key
selects a leaf, two such counters select different leaves, and the key
signs there statefully. -/
theorem signer_leaves (s : List UInt8) (n : Nat) (c : Contents) {k : LayoutKey}
    (hk : P.signerKey s n c = some k) (hc : c.htlcs.length ≤ P.maxHtlcs) {i : Nat}
    (hi : i < c.htlcs.length) :
    ∃ index depth, k.layout.leaf i = some (index, depth) ∧
      (∀ m ctx, ctx.length ≤ 255 → k.sign m ctx (some i) = k.signStateful m ctx index depth) ∧
      ∀ j x, leafId k i = some x → leafId k j = some x → i = j := by
  obtain ⟨k', hk', hl⟩ := P.signerKey_spec s n c
  rw [hk] at hk'; cases hk'
  have ⟨hd, hfit⟩ := P.signerLayout_fits c.htlcs.length (by omega) hc
  have hleaf : k.layout.leaf i = some (k.layout.leafAt i 0 0) := by
    rw [hl]
    have hn : ¬ ((P.signerLayout c.htlcs.length).depth = 0 ∨
        (P.signerLayout c.htlcs.length).last < i) := by omega
    simp only [Layout.leaf, hn, ↓reduceIte]
  have hmode : k.mode = P.htlcMode := generate_mode hk
  have hv : k.layout.valid = true := hl ▸ P.signerLayout_valid _
  refine ⟨_, _, hleaf, fun m ctx hctx => ?_, fun j x h₁ h₂ => leafId_injective hv h₁ h₂⟩
  exact (sign_leafId hctx (hmode ▸ P.htlcMode_stateful) hleaf).1

/-- The signing events of one commitment the signer signs: for its `i`-th
HTLC output, counter `i` of the commitment's key and `msg n c i`, the bytes
of the second-level transaction (a parameter: its signature hash). -/
def signerEvents (s : List UInt8) (msg : Nat → Contents → Nat → List UInt8) (n : Nat)
    (c : Contents) : List (LeafId × List UInt8) :=
  match P.signerKey s n c with
  | some k => leafLog k ((List.range c.htlcs.length).map fun i => (i, msg n c i))
  | none => []

/-- **Named hypothesis.** Two commitments of a list signed at the same
number with the same `contentHash` have the same contents: `contentHash`
has no collision among them. -/
def HashSeparates (cs : List (Nat × Contents)) : Prop :=
  ∀ a ∈ cs, ∀ b ∈ cs, a.1 = b.1 → P.contentHash a.2 = P.contentHash b.2 → a.2 = b.2

/-- **Named hypothesis.** Two signer keys of a list from different pairs of
number and hash have different `(leafSeed, pkSeed)`: the derivation and
btclean's `layoutLeafSeed` have no collision among them. -/
def SignerSeparates (s : List UInt8) (cs : List (Nat × Contents)) : Prop :=
  ∀ a ∈ cs, ∀ b ∈ cs, ∀ k k', P.signerKey s a.1 a.2 = some k → P.signerKey s b.1 b.2 = some k' →
    (a.1, P.contentHash a.2) ≠ (b.1, P.contentHash b.2) →
      (k.leafSeed, k.pkSeed) ≠ (k'.leafSeed, k'.pkSeed)

/-- An event of the signer's HTLC keys is counter `i` of the commitment's
key, for an HTLC output `i`, with that output's message. -/
theorem mem_signerEvents {s : List UInt8} {msg : Nat → Contents → Nat → List UInt8} {n : Nat}
    {c : Contents} {x : LeafId} {m : List UInt8} (h : (x, m) ∈ P.signerEvents s msg n c) :
    ∃ k i, P.signerKey s n c = some k ∧ i < c.htlcs.length ∧ leafId k i = some x ∧
      m = msg n c i := by
  unfold signerEvents at h
  split at h
  · rename_i k hk
    obtain ⟨i, hm, hx⟩ := mem_leafLog.1 h
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
    obtain ⟨j, hj, rfl, rfl⟩ := hm
    exact ⟨k, j, hk, hj, hx, rfl⟩
  · cases h

/-- **KY9: fresh keys reuse no leaf, whatever the signer signs.** Over any
list of commitments a signer signs, two at one number included, no
one-time leaf of the signer's HTLC keys signs two different second-level
transactions, under the named hypotheses `HashSeparates` and
`SignerSeparates`. This is KY9's argument: a different commitment at the
same number gets a different key. The ledger never releases two commitments
at one number (`ledger_no_leaf_reuse`); this theorem does not need that. -/
theorem signer_no_leaf_reuse (s : List UInt8) (msg : Nat → Contents → Nat → List UInt8)
    (cs : List (Nat × Contents)) (hh : P.HashSeparates cs) (hs : P.SignerSeparates s cs) :
    NoReuseOn (cs.flatMap fun a => P.signerEvents s msg a.1 a.2) := by
  intro x m m' h₁ h₂
  simp only [List.mem_flatMap] at h₁ h₂
  obtain ⟨a, ha, e₁⟩ := h₁
  obtain ⟨b, hb, e₂⟩ := h₂
  obtain ⟨k, i, hk, hi, hx, rfl⟩ := P.mem_signerEvents e₁
  obtain ⟨k', j, hk', hj, hx', rfl⟩ := P.mem_signerEvents e₂
  by_cases hab : (a.1, P.contentHash a.2) = (b.1, P.contentHash b.2)
  · simp only [Prod.mk.injEq] at hab
    have hc := hh a ha b hb hab.1 hab.2
    have hab' : a = b := Prod.ext hab.1 hc
    subst hab'
    rw [hk] at hk'; cases hk'
    have hv : k.layout.valid = true := (generate_valid hk).1 ▸ P.signerLayout_valid _
    rw [leafId_injective hv hx hx']
  · exfalso
    apply hs a ha b hb k k' hk hk' hab
    simp only [leafId, Option.map_eq_some_iff] at hx hx'
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, he⟩ := hx'
    simp only [LeafId.mk.injEq] at he
    rw [he.1, he.2.1]

/-! ## The owner's HTLC key (KY10) -/

/-- The owner's `local_pq_htlc_key` for its commitment number `n`, from the
seed `s` and `n` alone (KY10). -/
def ownerKey (s : List UInt8) (n : Nat) : Option LayoutKey :=
  LayoutKey.generate (P.ownerSeed s n) P.ownerLayout P.htlcMode

/-- **KY10: the owner's tree serves every commitment within the bound.** For
`i` below `maxHtlcs`, counter `i` of the owner's key selects a leaf, and the
key signs there statefully. -/
theorem owner_leaves (s : List UInt8) (n : Nat) :
    ∃ k, P.ownerKey s n = some k ∧ ∀ i < P.maxHtlcs, ∃ index depth,
      k.layout.leaf i = some (index, depth) ∧
      ∀ m ctx, ctx.length ≤ 255 → k.sign m ctx (some i) = k.signStateful m ctx index depth := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1
    (generate_isSome P.htlcMode (P.ownerSeed_length s n) P.ownerLayout_valid)
  have hl := (generate_valid hk).1
  have hmode : k.mode = P.htlcMode := generate_mode hk
  refine ⟨k, hk, fun i hi => ?_⟩
  have hn : ¬ (P.ownerLayout.depth = 0 ∨ P.ownerLayout.last < i) := by
    have := P.ownerLayout_fits; omega
  have hleaf : k.layout.leaf i = some (k.layout.leafAt i 0 0) := by
    rw [hl]; simp only [Layout.leaf, hn, ↓reduceIte]
  exact ⟨_, _, hleaf, fun m ctx hctx =>
    (sign_leafId hctx (hmode ▸ P.htlcMode_stateful) hleaf).1⟩

/-- The signing events of the owner's broadcast of its commitment `c`: for
its `i`-th HTLC output, `i` below `count c`, counter `i` of the key for
`c`'s number and `msg c i`. `count` and `msg` are parameters: the number of
HTLC outputs and the second-level transactions' bytes, both functions of
the ledger commitment (`PqChain.Flow.Ledger` builds the transaction from it
and the terms the ledger lacks). -/
def ownerEvents (s : List UInt8) (count : PqChannels.Ledger.Commitment → Nat)
    (msg : PqChannels.Ledger.Commitment → Nat → List UInt8) (c : PqChannels.Ledger.Commitment) :
    List (LeafId × List UInt8) :=
  match P.ownerKey s c.height with
  | some k => leafLog k ((List.range (count c)).map fun i => (i, msg c i))
  | none => []

/-- **Named hypothesis.** The owner's keys at two different numbers of a
list have different `(leafSeed, pkSeed)`. -/
def OwnerSeparates (s : List UInt8) (ns : List Nat) : Prop :=
  ∀ n ∈ ns, ∀ n' ∈ ns, ∀ k k', P.ownerKey s n = some k → P.ownerKey s n' = some k' → n ≠ n' →
    (k.leafSeed, k.pkSeed) ≠ (k'.leafSeed, k'.pkSeed)

/-- **KY10: the owner's HTLC keys reuse no leaf.** Over every run of the
ledger, whichever of the commitments the node has held it broadcasts, and
however many times, no one-time leaf of its HTLC keys signs two different
second-level transactions, under the named hypothesis `OwnerSeparates`.
That each number has one commitment is `own_unique`, from the ledger model. -/
theorem owner_no_leaf_reuse (s : List UInt8) (count : PqChannels.Ledger.Commitment → Nat)
    (msg : PqChannels.Ledger.Commitment → Nat → List UInt8) {l : PqChannels.Ledger.Ledger}
    {h : List PqChannels.Ledger.Commitment} (hr : OwnLog l h)
    (hs : P.OwnerSeparates s (h.map (·.height))) {bs : List PqChannels.Ledger.Commitment}
    (hbs : ∀ c ∈ bs, c ∈ h) : NoReuseOn (bs.flatMap (P.ownerEvents s count msg)) := by
  intro x m m' h₁ h₂
  simp only [List.mem_flatMap] at h₁ h₂
  obtain ⟨a, ha, e₁⟩ := h₁
  obtain ⟨b, hb, e₂⟩ := h₂
  have ev : ∀ {c : PqChannels.Ledger.Commitment} {m : List UInt8},
      (x, m) ∈ P.ownerEvents s count msg c → ∃ k i, P.ownerKey s c.height = some k ∧
        leafId k i = some x ∧ m = msg c i := by
    intro c m he
    unfold ownerEvents at he
    split at he
    · rename_i k hk
      obtain ⟨i, hm, hx⟩ := mem_leafLog.1 he
      simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨j, -, rfl, rfl⟩ := hm
      exact ⟨k, j, hk, hx, rfl⟩
    · cases he
  obtain ⟨k, i, hk, hx, rfl⟩ := ev e₁
  obtain ⟨k', j, hk', hx', rfl⟩ := ev e₂
  by_cases hn : a.height = b.height
  · have hab := own_unique hr (hbs a ha) (hbs b hb) hn
    subst hab
    rw [hk] at hk'; cases hk'
    have hv : k.layout.valid = true := (generate_valid hk).1 ▸ P.ownerLayout_valid
    rw [leafId_injective hv hx hx']
  · exfalso
    apply hs a.height (List.mem_map.2 ⟨a, hbs a ha, rfl⟩) b.height
      (List.mem_map.2 ⟨b, hbs b hb, rfl⟩) k k' hk hk' hn
    simp only [leafId, Option.map_eq_some_iff] at hx hx'
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, he⟩ := hx'
    simp only [LeafId.mk.injEq] at he
    rw [he.1, he.2.1]

end Params

/-! ## The keys in a commitment's trees (KY3, KY8, KY10, KY11) -/

/-- A generated key's public key as a script's 48-byte key. -/
def pub (k : LayoutKey) : LeanScript.Pq.ShrincsKey :=
  if h : k.pubkey.length = 48 then ⟨k.pubkey, h⟩ else ⟨List.replicate 48 0, by simp⟩

/-- A node's `PqChain.Ecc.NodeKeys` from its basepoints and its fixed
SHRINCS keys. -/
def nodeKeys (bp : PqChain.Ecc.Basepoints) (revocation delayed payment : LayoutKey) :
    PqChain.Ecc.NodeKeys :=
  ⟨bp, pub revocation, pub delayed, pub payment⟩

/-- **The keys of a commitment's trees with the SHRINCS HTLC keys
generated.** `PqChain.Ecc.commitKeys` takes the two per-commitment SHRINCS
HTLC keys as inputs; here they are the owner's key for the number (KY10) and
the signer's key for the number and contents (KY8, KY9). -/
def commitKeysOf (H : PqChain.Ecc.HashToScalar) (owner signer : PqChain.Ecc.NodeKeys)
    (point : _root_.P521.Spec.J) (hash : BtcLean.Hash256)
    (ownerHtlc signerHtlc : LayoutKey) (delay : LeanScript.Pq.LockValue) :
    PqChain.Script.CommitKeys :=
  PqChain.Ecc.commitKeys H owner signer point hash (pub ownerHtlc) (pub signerHtlc) delay

/-- In the trees, `local_pq_htlc_key` is the owner's key, `remote_pq_htlc_key`
the signer's, and `remote_pq_payment_key` the signer's fixed payment key,
which signs the remote node's direct HTLC spends (KY11). -/
theorem commitKeysOf_keys (H : PqChain.Ecc.HashToScalar) (owner signer : PqChain.Ecc.NodeKeys)
    (point : _root_.P521.Spec.J) (hash : BtcLean.Hash256)
    (ownerHtlc signerHtlc : LayoutKey) (delay : LeanScript.Pq.LockValue) :
    let k := commitKeysOf H owner signer point hash ownerHtlc signerHtlc delay
    k.localPqHtlc = pub ownerHtlc ∧ k.remotePqHtlc = pub signerHtlc ∧
      k.remotePqPayment = signer.pqPayment ∧ k.localPqDelayed = owner.pqDelayed ∧
      k.remotePqRevocation = signer.pqRevocation :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end PqChain.Shrincs.Keys
