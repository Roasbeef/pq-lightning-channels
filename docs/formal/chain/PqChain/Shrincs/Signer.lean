import PqChain.Shrincs.Leaves
import PqChannels.Ledger.Properties
/-!
  # The funding key's signer, with the ledger's height as its state (KY4, LF1)

  Rule KY4 makes `pq_funding_key` a stateful SHRINCS key whose leaf `n`
  signs the peer's commitment number `n`, and rule LF1 says there is no
  other counter: the commitment number is the state counter. The ledger
  model of `docs/formal/lean` proves `ledger_no_leaf_reuse`, that no two
  `commitment_signed` messages a node releases carry one number and two
  digests, over every run under any peer messages and with a restart at
  any point. Until this module nothing joined that theorem to a signer:
  the ledger's `commitment_signed` carries a digest and a `verified` bit,
  not a signature.

  `Funding` is the signer. It holds a key from btclean's model of btcd's
  `GenerateKey`, a context string, the number of commitment leaves, and the
  function from a ledger digest to the bytes signed; it holds no counter.
  `Reach` runs it beside the ledger: each step of the ledger is followed by
  a SHRINCS signature, made by `LayoutKey.sign` at the counter that is the
  message's height, for every `commitment_signed` the step releases. So the
  signer's state is the ledger's: what it signs at a counter is what the
  ledger released at that height.

  | Theorem | Statement |
  |---|---|
  | `reach_log` | the signer's log is the signatures of the ledger's log of released `(height, digest)` pairs |
  | `same_counter` | two signatures of a run at the same counter are the same entry: the same message and the same signature bytes |
  | `funding_no_leaf_reuse` | **in every reachable state, no one-time leaf of the funding key signs two different commitment messages** |
  | `same_leaf` | two signatures of a run made with the same one-time leaf are the same bytes |
  | `stateful_at_leaf` | below the number of commitment leaves, every signature is `signStateful` at the leaf its height selects |
  | `unguarded_closing` | why the signer refuses heights at and past the number of commitment leaves: with `pqsig`'s closing layout, height `2 ^ d` would select closing leaf 0 |

  ## What is a parameter

  - `Funding.msg`, the bytes signed for a ledger digest. In the channel it
    is the signature hash of the commitment transaction the digest
    describes (`PqChain.Flow.Ledger` builds that transaction from a ledger
    commitment and the terms the ledger lacks). The theorems hold for every
    function, since equal digests give equal bytes.
  - `Funding.bound`, the number of commitment leaves: `2 ^ d - R` for a
    balanced tree of depth `d` with a reserve of `R` (rules LF3 and LF4),
    or `2 ^ d` for `pqsig`'s closing layout. At and past it the signer
    makes no signature. Rule LF7 allows a splice or stateless signing
    there; how the nodes agree is open point 4, and neither is modelled.
    The theorems hold for any `bound`; that the counters below it are
    commitment leaves, and so disjoint from the closing leaves, is the
    caller's choice of `bound` (`unguarded_closing`).

  ## What is not covered

  A step of the ledger is atomic here, as in `ledger_no_leaf_reuse`: the
  write and the send happen together. The record model of
  `docs/formal/lean` is what covers a crash between them. The log holds
  commitment signatures only: closing signatures and the reserve of rules
  LF3 and LF5 also use funding-key leaves and are not in it. This signer
  never signs statelessly; that a funding key can (rule LF8) is
  `PqChain.Shrincs.Keys.Params.lost_stateless`. Nothing here says a
  signature cannot be forged.
-/

namespace PqChain.Shrincs.Signer

open BtcLean.Shrincs PqChannels.Ledger

/-- The funding key's signer. It holds no counter: the counter of each
signature is the height of the `commitment_signed` the ledger releases. -/
structure Funding where
  /-- The funding key, from `LayoutKey.generate`. -/
  key : LayoutKey
  /-- The key's layout is valid, as it is for every generated key
  (`generate_valid`). -/
  valid : key.layout.valid = true
  /-- The SHRINCS context string. -/
  ctx : List UInt8
  /-- The number of commitment leaves: counters below it sign commitments. -/
  bound : Nat
  /-- The bytes signed for a ledger digest. -/
  msg : Digest → List UInt8

/-- One signature the signer released: the counter, which is the
commitment number, the bytes signed, and what `LayoutKey.sign` returned. -/
structure Entry where
  /-- The state counter, the commitment number. -/
  counter : Nat
  /-- The bytes signed. -/
  message : List UInt8
  /-- The signature, or the signer's error. -/
  sig : Except LayoutSignError (List UInt8)

namespace Funding

variable (F : Funding)

/-- The signature of one released `(height, digest)` pair, or nothing at and
past the number of commitment leaves. -/
def signPair (p : Nat × Digest) : Option Entry :=
  if p.1 < F.bound then
    some ⟨p.1, F.msg p.2, F.key.sign (F.msg p.2) F.ctx (some p.1)⟩
  else none

/-- The signatures of the `commitment_signed` messages of one step. -/
def signStep (msgs : List Msg) : List Entry :=
  (sigsOf msgs).filterMap fun m => F.signPair (m.height, m.digest)

/-- The signatures of a log of released pairs. -/
def ofLog (g : List (Nat × Digest)) : List Entry := g.filterMap F.signPair

/-- The ledger and the signer's log of signatures, newest first, over every
run of the ledger under any inputs, including any peer messages and a
restart at any point. -/
inductive Reach : Ledger → List Entry → Prop
  | new (lesser : Bool) : Reach (Ledger.new lesser) []
  | step {l l' : Ledger} {s : Step} {log : List Entry} (op : Op) :
      Reach l log → l.exec op = .ok (l', s) → Reach l' (F.signStep s.send ++ log)

/-- The signer's log is the signatures of the ledger's log of released
pairs. -/
theorem reach_log {l : Ledger} {log : List Entry} (h : F.Reach l log) :
    ∃ g, ReachLog l g ∧ log = F.ofLog g := by
  induction h with
  | new lesser => exact ⟨[], .new lesser, rfl⟩
  | step op _ he ih =>
    obtain ⟨g, hg, rfl⟩ := ih
    refine ⟨_, .step op hg he, ?_⟩
    simp only [ofLog, signStep, released, List.filterMap_append, List.filterMap_map]
    rfl

/-- An entry of the signer's log over a ledger log is the signature of a
released pair below `bound`. -/
theorem mem_ofLog {g : List (Nat × Digest)} {e : Entry} :
    e ∈ F.ofLog g ↔ ∃ d, (e.counter, d) ∈ g ∧ e.counter < F.bound ∧
      e = ⟨e.counter, F.msg d, F.key.sign (F.msg d) F.ctx (some e.counter)⟩ := by
  simp only [ofLog, List.mem_filterMap, signPair]
  constructor
  · rintro ⟨⟨n, d⟩, hm, he⟩
    split at he
    · cases he
      exact ⟨d, hm, by assumption, rfl⟩
    · cases he
  · rintro ⟨d, hm, hb, he⟩
    refine ⟨(e.counter, d), hm, ?_⟩
    simp only [hb, ↓reduceIte]
    exact congrArg some he.symm

/-- **One signature per counter.** Two signatures of a run at the same
counter are the same entry: the same bytes signed and the same signature,
whether the second is a retransmission or not. -/
theorem same_counter {l : Ledger} {log : List Entry} (h : F.Reach l log) {e e' : Entry}
    (he : e ∈ log) (he' : e' ∈ log) (hc : e.counter = e'.counter) : e = e' := by
  obtain ⟨g, hg, rfl⟩ := F.reach_log h
  obtain ⟨d, hm, -, hd⟩ := (F.mem_ofLog).1 he
  obtain ⟨d', hm', -, hd'⟩ := (F.mem_ofLog).1 he'
  rw [hc] at hm
  have := ledger_no_leaf_reuse hg _ d d' hm hm'
  subst this
  rw [hd, hd', hc]

/-- **No leaf of the funding key signs two different messages.** In every
state the ledger reaches, under any peer messages and with a restart from
disk at any point, the one-time leaves the signer's counters select each
sign at most one message. -/
theorem funding_no_leaf_reuse {l : Ledger} {log : List Entry} (h : F.Reach l log) :
    NoReuseOn (leafLog F.key (log.map fun e => (e.counter, e.message))) := by
  apply noReuse_leafLog F.valid
  intro n m m' h₁ h₂
  simp only [List.mem_map] at h₁ h₂
  obtain ⟨e, he, hee⟩ := h₁
  obtain ⟨e', he', hee'⟩ := h₂
  simp only [Prod.mk.injEq] at hee hee'
  have := F.same_counter h he he' (hee.1.trans hee'.1.symm)
  rw [← hee.2, ← hee'.2, this]

/-- **One signature per leaf.** Two signatures of a run whose counters
select the same one-time leaf are the same entry. -/
theorem same_leaf {l : Ledger} {log : List Entry} (h : F.Reach l log) {e e' : Entry}
    (he : e ∈ log) (he' : e' ∈ log) {x : LeafId} (hx : leafId F.key e.counter = some x)
    (hx' : leafId F.key e'.counter = some x) : e = e' :=
  F.same_counter h he he' (leafId_injective F.valid hx hx')

/-- **Every signature is stateful at its leaf.** When the commitment leaves
are leaves of the layout (`bound ≤ last + 1` and a positive depth), the key
signs statefully and the context fits, every signature of a run is
`signStateful` at the leaf its counter selects. -/
theorem stateful_at_leaf {l : Ledger} {log : List Entry} (h : F.Reach l log)
    (hb : F.bound ≤ F.key.layout.last + 1) (hd : F.key.layout.depth ≠ 0)
    (hm : F.key.mode.stateful = true) (hctx : F.ctx.length ≤ 255) {e : Entry} (he : e ∈ log) :
    ∃ index depth, F.key.layout.leaf e.counter = some (index, depth) ∧
      e.sig = F.key.signStateful e.message F.ctx index depth := by
  obtain ⟨g, -, rfl⟩ := F.reach_log h
  obtain ⟨d, -, hlt, hd'⟩ := (F.mem_ofLog).1 he
  have hl : F.key.layout.leaf e.counter = some (F.key.layout.leafAt e.counter 0 0) := by
    have hn : ¬ F.key.layout.last < e.counter := by omega
    simp only [Layout.leaf, hd, false_or, hn, ↓reduceIte]
  refine ⟨_, _, hl, ?_⟩
  rw [hd']
  exact (sign_leafId hctx hm hl).1

end Funding

/-- **Why the signer stops at the commitment leaves.** In `pqsig`'s
closing layout the counter after the last commitment leaf, `2 ^ d`, is
closing leaf 0's counter, so a signer that signed commitment `2 ^ d` would
use the leaf that a closing signature uses. -/
theorem unguarded_closing (d c : Nat) (hc : 2 ≤ c) :
    (closingLayout d c).leaf (2 ^ d) = some (3, 2) := by
  have hpos := Nat.two_pow_pos d
  have h : (closingLayout d c).leaf (2 ^ d) = some (3, 2) := by
    have hn : ¬ (((Layout.balanced d).join (Layout.unbalanced (c - 1))).depth = 0 ∨
        ((Layout.balanced d).join (Layout.unbalanced (c - 1))).last < 2 ^ d) := by
      simp only [Layout.depth, Layout.last]; omega
    have := closing_leafAt_chain d c 0 (by omega)
    simp only [Nat.add_zero, closingLayout] at this
    simp only [Layout.leaf, closingLayout, hn, ↓reduceIte, this]
    rfl
  exact h

end PqChain.Shrincs.Signer
