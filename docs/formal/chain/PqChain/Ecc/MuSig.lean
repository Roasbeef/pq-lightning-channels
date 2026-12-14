import PqChain.Ecc.Verify
import PqChain.Script.Keys

/-!
  # The funding key as a MuSig2 aggregate, and the nonce flow

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure. libp521's MuSig2 draft is experimental, has no
  security proof, and omits key tweaks, which the funding leaves do not
  need.

  Every other Lean model takes the funding key `P_agg` as one P-521 key.
  Rule FO1 makes it `KeyAgg(KeySort(funding_pubkey_a, funding_pubkey_b))`.
  This module computes it with libp521's key aggregation, `roster`, over
  libp521's `KeySort`, `ordered`, and states the nonce flow of the spec's
  README ("Nonces") and rules KY12 and KY13 over libp521's session
  functions: `start`, `attempt` (which wraps `share`) and `combine`.

  ## What is here

  | Name | Rule | What it is |
  |---|---|---|
  | `keySort`, `aggregate` | FO1 | libp521's `ordered` and `roster` on the two 67-byte `funding_pubkey`s |
  | `fundingKeys` | FO1, FO2 | the funding tree's keys from the two nodes' keys |
  | `FundingLeaf` | README, nonces | the two sessions of each commitment, one for each funding leaf |
  | `NonceSeed` | KY13 | the derivation of a verification nonce's seed from a secret, the commitment number and the leaf, a parameter |
  | `verificationState` | KY13 | the verification nonce for commitment `k` and a leaf: libp521's `start` with no message and the derived seed |
  | `signingState` | KY13 | a signing nonce: `start` bound to the message, with fresh randomness |
  | `Store`, `signOnce`, `runSign` | KY12 | one node's secret nonces, one per commitment and leaf, each used through libp521's `attempt` |

  ## What is proved

  * `keySort_comm`, `aggregate_comm`, `fundingKeys_comm`: the funding key
    and the funding tree's keys do not depend on which node is "a", for
    two distinct keys.
  * `verificationState_message`: a verification nonce is made before the
    message is known, so its state is bound to no message, and
    `verification_pair_stable`: its public pair is a function of the
    secret, `k` and the leaf, by definition, so a node sends the same
    nonces for `k` after a reconnection (MC8, ME1).
  * `signingState_message`: a signing nonce is bound to its message, and
    with libp521's `wrong_message` it gives no partial signature on another.
  * `signOnce_twice`, `runSign_once`: through `attempt`, a node completes at
    most one partial signature for each commitment and leaf, in any order
    of requests. This is KY12's at-most-once rule for a node that takes a
    session's state only from its store, and it rests on libp521's
    `consumed`: `attempt` always returns the state `none`. A node that
    derives its verification nonce again after a reconnection (KY13) gets
    a fresh state and relies on MC8, which is not modelled.
  * `combine_verifies`: a signature libp521's `combine` returns verifies
    under the aggregate key.

  The flow is checked two ways and is not model checked: the theorems
  above, about one node's store over libp521's session functions, and the
  checks of `PqChain.Ecc.Tests`, which run two nodes' sessions for both
  funding leaves of a commitment with fixed keys and spend the funding
  output with the result under the rule with real P-521 verification.

  ## What is not modelled

  The derivation of the nonce seed is a parameter: the spec says only that
  it is deterministic in a secret, `k` and the leaf, "as the simple taproot
  channels BOLT recommends" (KY13), and how the seed is derived is part of
  open point 3. That the two sessions of one commitment get different
  seeds is a property of that parameter, `NonceSeed.Separates`, taken as a
  hypothesis where it is used. Nothing here says who can produce a
  signature under the aggregate key.
-/

namespace PqChain.Ecc

open _root_.P521 P521.Spec BtcLean LeanScript.Pq PqChain.Script

/-! ## The aggregate key -/

/-- libp521's `KeySort` on two keys: lexicographic order, lesser first. -/
def keySort (a b : P521.Bytes) : List P521.Bytes := ordered [a, b] true

/-- `keySort` on two keys is the comparison of their bytes. -/
theorem keySort_eq (a b : P521.Bytes) :
    keySort a b = if a.toList ≤ b.toList then [a, b] else [b, a] := by
  simp [keySort, ordered, List.mergeSort, List.merge]

/-- **The order of the two nodes does not matter** to `KeySort`, for two
distinct keys. -/
theorem keySort_comm {a b : P521.Bytes} (h : a ≠ b) : keySort a b = keySort b a := by
  rw [keySort_eq, keySort_eq]
  have hne : a.toList ≠ b.toList := fun e => h (by simpa using congrArg List.toArray e)
  by_cases hab : a.toList ≤ b.toList <;> by_cases hba : b.toList ≤ a.toList
  · exact absurd (List.le_antisymm hab hba) hne
  · simp [hab, hba]
  · simp [hab, hba]
  · exact absurd (List.le_of_lt (List.not_le.mp hab)) hba

/-- **FO1's aggregate**: libp521's key aggregation of the two sorted
67-byte `funding_pubkey`s. Its `pk` is the 66-byte `P_agg`. It is `none`
when a key is malformed, the keys are equal, or the aggregate is the point
at infinity. -/
def aggregate (a b : P521.Bytes) : Option Roster := roster shake (keySort a b)

/-- **The aggregate does not depend on the order of the two nodes.** -/
theorem aggregate_comm {a b : P521.Bytes} (h : a ≠ b) : aggregate a b = aggregate b a := by
  rw [aggregate, aggregate, keySort_comm h]

/-- FO2's order of the two `pq_funding_key`s, lesser first. -/
def pqOrder (a b : ShrincsKey) : ShrincsKey × ShrincsKey :=
  if a.1 ≤ b.1 then (a, b) else (b, a)

/-- FO2's order does not depend on the order of the two nodes, for two
distinct keys. -/
theorem pqOrder_comm {a b : ShrincsKey} (h : a ≠ b) : pqOrder a b = pqOrder b a := by
  unfold pqOrder
  have hne : a.1 ≠ b.1 := fun e => h (Subtype.ext e)
  by_cases hab : a.1 ≤ b.1 <;> by_cases hba : b.1 ≤ a.1
  · exact absurd (List.le_antisymm hab hba) hne
  · simp [hab, hba]
  · simp [hab, hba]
  · exact absurd (List.le_of_lt (List.not_le.mp hab)) hba

/-- **The funding tree's keys from the two nodes' keys** (FO1, FO2): the
MuSig2 aggregate of the two 67-byte `funding_pubkey`s, and the two
`pq_funding_key`s in byte order. -/
def fundingKeys (a b : P521.Bytes) (pqa pqb : ShrincsKey) : Option FundingKeys := do
  let g ← aggregate a b
  let pAgg ← Bytes.ofListExact? (n := 66) g.pk.toList
  let (pq1, pq2) := pqOrder pqa pqb
  pure ⟨pAgg, pq1, pq2⟩

/-- **The funding tree does not depend on which node is "a"**, for two
distinct P-521 keys and two distinct SHRINCS keys. -/
theorem fundingKeys_comm {a b : P521.Bytes} {pqa pqb : ShrincsKey} (h : a ≠ b)
    (hpq : pqa ≠ pqb) : fundingKeys a b pqa pqb = fundingKeys b a pqb pqa := by
  rw [fundingKeys, fundingKeys, aggregate_comm h, pqOrder_comm hpq]

/-! ## The nonce flow -/

/-- The two MuSig2 sessions of each commitment, one for each funding leaf
(README, "Nonces"). -/
inductive FundingLeaf where
  /-- The session for `funding_ecc`. -/
  | ecc
  /-- The session for `funding_hybrid`. -/
  | hybrid
  deriving DecidableEq, Repr

/-- **KY13's derivation**, a parameter: the 32-byte seed of a node's
verification nonce for commitment `k` and a funding leaf, from a secret of
the node. -/
structure NonceSeed where
  /-- The seed for a secret, a commitment number and a leaf. -/
  seed : List UInt8 → Nat → FundingLeaf → P521.Bytes

/-- The property of a seed derivation that KY12 needs of KY13: different
sessions get different seeds. It is a hypothesis about the parameter, as
the derivation is not specified. -/
def NonceSeed.Separates (N : NonceSeed) (secret : List UInt8) : Prop :=
  ∀ k k' l l', N.seed secret k l = N.seed secret k' l' → k = k' ∧ l = l'

/-- **A verification nonce** (KY13): libp521's `start` for the node at
position `i` of the roster, with secret key `d`, no message, and the seed
the derivation gives for commitment `k` and the leaf. It is sent ahead of
the commitment, so no message exists yet. -/
def verificationState (N : NonceSeed) (g : Roster) (i d : Nat) (secret : List UInt8) (k : Nat)
    (l : FundingLeaf) : Option Secrets :=
  start shake g i d none (N.seed secret k l)

/-- **A signing nonce**: `start` bound to the message, with fresh
randomness. KY13 says it MUST NOT be derived deterministically. -/
def signingState (g : Roster) (i d : Nat) (m fresh : P521.Bytes) : Option Secrets :=
  start shake g i d (some m) fresh

/-- What `start` returns, when it succeeds: its message field is the one
it was given. -/
theorem start_message {g : Roster} {i d : Nat} {m : Option P521.Bytes} {fresh : P521.Bytes}
    {st : Secrets} (h : start shake g i d m fresh = some st) : st.message = m := by
  simp only [start, guard, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, key, -, -, -, -, -, he⟩ := h
  cases he
  rfl

/-- **A verification nonce is bound to no message**, so it can be sent
before the commitment it will sign exists. -/
theorem verificationState_message {N : NonceSeed} {g : Roster} {i d : Nat} {secret : List UInt8}
    {k : Nat} {l : FundingLeaf} {st : Secrets} (h : verificationState N g i d secret k l = some st) :
    st.message = none :=
  start_message h

/-- **A signing nonce is bound to its message.** With libp521's
`wrong_message`, `attempt` gives no partial signature on any other. -/
theorem signingState_message {g : Roster} {i d : Nat} {m fresh : P521.Bytes} {st : Secrets}
    (h : signingState g i d m fresh = some st) : st.message = some m :=
  start_message h

/-- **The verification nonces for a commitment do not change** (MC8, ME1):
the public pair a node sends for commitment `k` and a leaf is a function of
its secret, `k` and the leaf, so it sends the same pair after a
reconnection, and stores no secret nonce. -/
theorem verification_pair_stable (N : NonceSeed) (g : Roster) (i d : Nat) (secret : List UInt8)
    (k : Nat) (l : FundingLeaf) :
    (verificationState N g i d secret k l).map Secrets.pair =
      (start shake g i d none (N.seed secret k l)).map Secrets.pair := rfl

/-- **Different sessions, different seeds** (KY12 with KY13), when the
derivation separates them: the two sessions of one commitment, and the
sessions of two commitments, start from different seeds. -/
theorem seeds_differ {N : NonceSeed} {secret : List UInt8} (hN : N.Separates secret)
    {k k' : Nat} {l l' : FundingLeaf} (h : (k, l) ≠ (k', l')) :
    N.seed secret k l ≠ N.seed secret k' l' := fun e => by
  obtain ⟨rfl, rfl⟩ := hN k k' l l' e
  exact h rfl

/-- One node's secret nonces: for each commitment number and funding leaf,
the state `start` returned, until it is used. -/
abbrev Store := Nat × FundingLeaf → Option Secrets

/-- **One partial signature through `attempt`** for commitment `k` and a
leaf, with secret key `d`, on message `m`, given the sessions' public
pairs. The state for that session is replaced by what `attempt` returns,
which is always `none`. -/
def signOnce (store : Store) (key : Nat × FundingLeaf) (d : Nat) (m : P521.Bytes)
    (pairs : List P521.Bytes) : Store × Option P521.Bytes :=
  let (st, out) := attempt shake (store key) d m pairs
  (Function.update store key st, out)

/-- **A session's secret nonce gives one partial signature.** After
`signOnce` for a session, a second `signOnce` for it gives none, whatever
the message and pairs. This is libp521's `consumed`. -/
theorem signOnce_twice (store : Store) (key : Nat × FundingLeaf) (d d' : Nat)
    (m m' : P521.Bytes) (pairs pairs' : List P521.Bytes) :
    (signOnce (signOnce store key d m pairs).1 key d' m' pairs').2 = none := by
  simp [signOnce, attempt, Function.update_self]

/-- A request to sign: the session, the secret key, the message and the
public pairs. -/
abbrev Request := (Nat × FundingLeaf) × Nat × P521.Bytes × List P521.Bytes

/-- A sequence of requests through `signOnce`: the final store and the
sessions for which a partial signature was produced, in order. -/
def runSign : Store → List Request → Store × List (Nat × FundingLeaf)
  | store, [] => (store, [])
  | store, (key, d, m, pairs) :: rest =>
    let (store', out) := signOnce store key d m pairs
    let (final, done) := runSign store' rest
    (final, if out.isSome then key :: done else done)

/-- Once a session has no state, no request produces a partial signature
for it, and it keeps no state. -/
private theorem runSign_none (store : Store) (reqs : List Request) (key : Nat × FundingLeaf)
    (h : store key = none) :
    key ∉ (runSign store reqs).2 ∧ (runSign store reqs).1 key = none := by
  induction reqs generalizing store with
  | nil => simp [runSign, h]
  | cons r rest ih =>
    obtain ⟨key', d, m, pairs⟩ := r
    have hs : (signOnce store key' d m pairs).1 key = none := by
      by_cases e : key = key'
      · subst e; simp [signOnce, attempt]
      · simp [signOnce, attempt, Function.update_of_ne e, h]
    obtain ⟨hn, hf⟩ := ih _ hs
    refine ⟨?_, hf⟩
    have hout : key = key' → (signOnce store key' d m pairs).2 = none := by
      rintro rfl; simp [signOnce, attempt, h]
    simp only [runSign]
    split
    · rename_i hsome
      intro hm
      rcases List.mem_cons.mp hm with e | e
      · rw [hout e] at hsome
        cases hsome
      · exact hn e
    · exact hn

/-- **KY12: at most one partial signature for each session**, in any
sequence of requests: the sessions for which `runSign` produced a partial
signature are pairwise distinct. -/
theorem runSign_once (store : Store) (reqs : List Request) : (runSign store reqs).2.Nodup := by
  induction reqs generalizing store with
  | nil => simp [runSign]
  | cons r rest ih =>
    obtain ⟨key, d, m, pairs⟩ := r
    simp only [runSign]
    split
    · refine List.nodup_cons.mpr ⟨?_, ih _⟩
      have hs : (signOnce store key d m pairs).1 key = none := by simp [signOnce, attempt]
      exact (runSign_none _ rest key hs).1
    · exact ih _

/-- **A combined signature verifies under the aggregate key.** This is the
last guard of libp521's `combine`. -/
theorem combine_verifies {g : Roster} {m : P521.Bytes} {pairs shares : List P521.Bytes}
    {sig : P521.Bytes} (h : combine shake g m pairs shares = some sig) :
    verify g.pk.toList m.toList sig.toList = true := by
  simp only [combine, guard, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, r, -, rs, -, u, hv, he⟩ := h
  cases he
  simp only [verify, Array.toArray_toList]
  split at hv
  · assumption
  · cases hv

end PqChain.Ecc
