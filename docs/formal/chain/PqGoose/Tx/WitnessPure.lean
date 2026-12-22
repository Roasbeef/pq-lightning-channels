import PqGoose.Script.LeavesPure
import PqGoose.Script.PathPure
import PqGoose.Tx.SigHashPure
import PqChain.Tx.Build
/-!
  # The Go leaf satisfier against btclean's, without Go semantics

  `pqtx.LeafWitness` walks a leaf's requirements in script order: a
  signature requirement takes the signer's item, a hash requirement the
  first secret that hashes to the digest, and a lock requirement checks the
  spend. btclean's `Leaf.satisfy` walks the leaf's fragments the same way,
  each fragment with its own satisfier. This module states both walks as
  one function of a requirement list, `reqsItems`, and relates them. It
  imports no Go semantics.

  * `reqsItems sigOf pre lockOk seqOk rs`: the items for the requirements
    `rs`, given what a signature item for a key is (`sigOf`), the secrets
    (`pre`) and the two lock checks. A signature item must be non-empty.
  * `envSig env m`: the material's signature for a key, kept only when the
    spend's signature check accepts it. `leaf_satisfy_reqs` reads
    `Leaf.satisfy` as `reqsItems` with `envSig`, for a leaf whose fragments
    are those of a requirement list (`ReqFrags`).
  * `SatAgree rss d`: each leaf of `d` is satisfied as its requirement list
    says, and the list with the leaf's peak fits the 1,000-item stack
    bound. One theorem per output of `PqChain.Script` proves it for the
    lists the Go tree builders use, the 18 leaf shapes among them.
  * `goLeafWitness`: the witness Go's `LeafWitness` returns, as a Lean
    function, with the signer's items from a `Keyring`.
  * `leafWitness_go`: **the refinement.** When PqChain's `leafWitness`
    returns a witness, `goLeafWitness` returns the same one.
  * `leafWitness_eq_go`: the two are equal when the leaf is not a disabled
    ECC leaf and the keyring's signatures verify (`KeyringSound`), a
    hypothesis about the signing oracles.

  Nothing here is about the security of a signature scheme. `KeyringSound`
  is stated, not proved, and holds only of correct signers.
-/

namespace PqGoose.Wit

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script
open PqGoose.Script

/-! ## The requirement walk -/

/-- The items one requirement adds, top first: a non-empty signature item
for the key, the first secret that hashes to the digest (of 32 bytes for a
sized hash), nothing for a lock that the spend meets and that is not zero, or
the key above its non-empty signature item for a signature by hash. -/
def reqItems (sigOf : List UInt8 → Option (List UInt8)) (pre : List (List UInt8))
    (lockOk seqOk : Int → Bool) : Req → Option (List (List UInt8))
  | .sig k => (sigOf k).bind fun s => if s ≠ [] then some [s] else none
  | .hash d => (pre.find? fun x => x.length == 32 && HashFn.sha256.apply x == d).map ([·])
  | .hashUnsized d => (pre.find? fun x => HashFn.sha256.apply x == d).map ([·])
  | .older n => if seqOk n = true ∧ n ≠ 0 then some [] else none
  | .after n => if lockOk n = true ∧ n ≠ 0 then some [] else none
  | .sigByHash k _ => (sigOf k).bind fun s => if s ≠ [] then some [k, s] else none

/-- The items of a requirement list, top first, if every requirement has
them. -/
def reqsItems (sigOf : List UInt8 → Option (List UInt8)) (pre : List (List UInt8))
    (lockOk seqOk : Int → Bool) : List Req → Option (List (List UInt8))
  | [] => some []
  | r :: rs => (reqItems sigOf pre lockOk seqOk r).bind fun a =>
      (reqsItems sigOf pre lockOk seqOk rs).map (a ++ ·)

/-- The material's signature for a key, kept when the spend's check accepts
it. -/
def envSig (env : Env) (m : Material) (key : List UInt8) : Option (List UInt8) :=
  (m.signature key).bind fun s => if env.sigOk s key = true then some s else none

/-- The walk with `envSig` and the spend's lock checks. -/
def envItems (env : Env) (m : Material) : List Req → Option (List (List UInt8)) :=
  reqsItems (envSig env m) m.preimages env.lockTimeOk env.sequenceOk

/-! ## Fragments as requirements -/

/-- A verify fragment is satisfied as the requirement says. -/
def FragReq (f : Frag) (r : Req) : Prop :=
  ∀ env m, f.satisfy env m = reqItems (envSig env m) m.preimages env.lockTimeOk env.sequenceOk r

/-- A final fragment is satisfied as the requirement says. -/
def TailReq (t : Tail) (r : Req) : Prop :=
  ∀ env m, t.satisfy env m = reqItems (envSig env m) m.preimages env.lockTimeOk env.sequenceOk r

theorem sigItems_eq (env : Env) (m : Material) (key : List UInt8) :
    ((m.signature key).bind fun s =>
        if s ≠ [] ∧ env.sigOk s key = true then some [s] else none) =
      reqItems (envSig env m) m.preimages env.lockTimeOk env.sequenceOk (.sig key) := by
  simp only [reqItems, envSig]
  cases m.signature key with
  | none => rfl
  | some s =>
    by_cases hs : s = []
    · subst hs
      by_cases hok : env.sigOk [] key = true <;> simp [hok]
    · by_cases hok : env.sigOk s key = true <;> simp [hs, hok]

theorem sigByHashItems_eq (env : Env) (m : Material) (key d : List UInt8) :
    ((m.signature key).bind fun s =>
        if s ≠ [] ∧ env.sigOk s key = true then some [key, s] else none) =
      reqItems (envSig env m) m.preimages env.lockTimeOk env.sequenceOk (.sigByHash key d) := by
  simp only [reqItems, envSig]
  cases m.signature key with
  | none => rfl
  | some s =>
    by_cases hs : s = []
    · subst hs
      by_cases hok : env.sigOk [] key = true <;> simp [hok]
    · by_cases hok : env.sigOk s key = true <;> simp [hs, hok]

theorem fragReq_sigVerify (key : List UInt8) (h1 : key.length ≤ 75) (h2 : key ≠ []) :
    FragReq (Frag.sigVerify key h1 h2) (.sig key) :=
  fun env m => sigItems_eq env m key

theorem fragReq_p521 (k : P521Key) : FragReq k.verify (.sig k.1) :=
  fragReq_sigVerify _ _ _

theorem fragReq_shrincs (k : ShrincsKey) : FragReq k.verify (.sig k.1) :=
  fragReq_sigVerify _ _ _

theorem tailReq_sig (key : List UInt8) (h1 : key.length ≤ 75) (h2 : key ≠ []) :
    TailReq (Tail.sig key h1 h2) (.sig key) :=
  fun env m => sigItems_eq env m key

theorem tailReq_p521 (k : P521Key) : TailReq k.check (.sig k.1) :=
  tailReq_sig _ _ _

theorem tailReq_shrincs (k : ShrincsKey) : TailReq k.check (.sig k.1) :=
  tailReq_sig _ _ _

theorem fragReq_hashVerify (d : List UInt8) (h : d.length ≤ 75) :
    FragReq (Frag.hashVerify .sha256 d h) (.hashUnsized d) :=
  fun _ _ => rfl

theorem fragReq_sizedHashVerify (d : List UInt8) (h : d.length ≤ 75) :
    FragReq (PqChain.Script.Frag.sizedHashVerify .sha256 d h) (.hash d) :=
  fun _ _ => rfl

theorem tailReq_sizedHash (d : List UInt8) (h : d.length = 32) :
    TailReq (PqChain.Script.Tail.sizedHash d h) (.hash d) :=
  fun _ _ => rfl

theorem tailReq_older (n : Nat) (h : n < 2 ^ 31) : TailReq (Tail.lock true n h) (.older n) :=
  fun _ _ => rfl

theorem tailReq_after (n : Nat) (h : n < 2 ^ 31) : TailReq (Tail.lock false n h) (.after n) :=
  fun _ _ => rfl

/-- A leaf's fragments are a requirement list's: its verify fragments
those of all but the last requirement, and its final fragment the last's. -/
def ReqFrags (l : Leaf) (rs : List Req) : Prop :=
  List.Forall₂ FragReq l.body rs.dropLast ∧ ∃ last, rs.getLast? = some last ∧ TailReq l.last last

theorem reqsItems_append (sigOf : List UInt8 → Option (List UInt8)) (pre : List (List UInt8))
    (lockOk seqOk : Int → Bool) (xs ys : List Req) :
    reqsItems sigOf pre lockOk seqOk (xs ++ ys) =
      (reqsItems sigOf pre lockOk seqOk xs).bind fun a =>
        (reqsItems sigOf pre lockOk seqOk ys).map (a ++ ·) := by
  induction xs with
  | nil => simp [reqsItems]
  | cons x xs ih =>
    simp only [List.cons_append, reqsItems, ih]
    cases reqItems sigOf pre lockOk seqOk x with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      cases reqsItems sigOf pre lockOk seqOk xs with
      | none => rfl
      | some b =>
        simp only [Option.bind_some, Option.map_some]
        cases reqsItems sigOf pre lockOk seqOk ys <;> simp

theorem bodySatisfy_reqs (env : Env) (m : Material) :
    ∀ {fs : List Frag} {rs : List Req}, List.Forall₂ FragReq fs rs →
      bodySatisfy env m fs = envItems env m rs
  | [], [], .nil => rfl
  | f :: fs, r :: rs, .cons hf hr => by
    simp only [bodySatisfy, envItems, reqsItems, hf env m]
    rw [← envItems, ← bodySatisfy_reqs env m hr]

/-- A leaf whose fragments are a requirement list's is satisfied by the
requirement walk with `envSig`. -/
theorem leaf_satisfy_reqs {l : Leaf} {rs : List Req} (h : ReqFrags l rs) (env : Env)
    (m : Material) : l.satisfy env m = envItems env m rs := by
  obtain ⟨hb, last, hl, ht⟩ := h
  have hrs : rs = rs.dropLast ++ [last] := by
    rw [← List.dropLast_append_getLast? last hl]
    simp
  rw [hrs]
  generalize rs.dropLast = body at hb
  rw [Leaf.satisfy, bodySatisfy_reqs env m hb, envItems, reqsItems_append, ← envItems]
  congr 1
  funext a
  rw [ht env m]
  cases h : reqItems (envSig env m) m.preimages env.lockTimeOk env.sequenceOk last <;>
    simp [envItems, reqsItems, h]

/-! ## The leaves of the channel -/

/-- Each leaf of `d` is satisfied as its requirement list says, and has
room on the stack: twice the list's length, since a requirement adds at most
two items, with the leaf's peak is at most 1,000 items. -/
structure SatAgree (rss : List (List Req)) (d : Output) : Prop where
  /-- One list per leaf. -/
  length : rss.length = d.leaves.length
  /-- The fragments of each leaf are its list's. -/
  frags : ∀ i (h1 : i < rss.length) (h2 : i < d.leaves.length), ReqFrags d.leaves[i] rss[i]
  /-- The stack bound. -/
  room : ∀ i (h1 : i < rss.length) (h2 : i < d.leaves.length),
    2 * rss[i].length + d.leaves[i].peak ≤ 1000

/-- `SatAgree` from the leaves listed one by one. -/
theorem satAgree_of {rss : List (List Req)} {d : Output} {ls : List Leaf} (hd : d.leaves = ls)
    (h : List.Forall₂ (fun l rs => ReqFrags l rs ∧ 2 * rs.length + l.peak ≤ 1000) ls rss) :
    SatAgree rss d := by
  subst hd
  refine ⟨(List.Forall₂.length_eq h).symm, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · exact (List.forall₂_iff_get.mp h).2 i h2 h1 |>.1
  · exact (List.forall₂_iff_get.mp h).2 i h2 h1 |>.2

/-- Prove `ReqFrags` and the stack bound of one concrete leaf. -/
macro "req_leaf" : tactic => `(tactic| (
  refine ⟨⟨?_, _, rfl, ?_⟩, ?_⟩
  · repeat' first
      | exact List.Forall₂.nil
      | refine List.Forall₂.cons ?_ ?_
      | (intro env m; rfl)
      | (intro env m; exact sigItems_eq env m _)
      | (intro env m; exact sigByHashItems_eq env m _ _)
  · first
      | (intro env m; rfl)
      | (intro env m; exact sigItems_eq env m _)
  · exact Nat.le_of_ble_eq_true rfl))

/-- Prove `SatAgree` of an output whose leaves reduce to a list. -/
macro "sat_agree" : tactic => `(tactic| (
  refine satAgree_of rfl ?_
  repeat' first
    | exact List.Forall₂.nil
    | refine List.Forall₂.cons ?_ ?_
    | req_leaf))


section outputs

variable (f : FundingKeys) (p : PaymentKeys) (k : CommitKeys) (h : BtcLean.Hash256) (e : LockValue)

theorem funding_agree : SatAgree (fundingReqs f) f.output := by sat_agree

theorem toRemote_agree : SatAgree (paymentReqs p) p.output := by sat_agree

theorem toLocal_agree : SatAgree (toLocalReqs k) k.toLocalOutput := by sat_agree

theorem secondLevel_agree : SatAgree (toLocalReqs k) k.secondLevel := by sat_agree

theorem offeredHtlc_agree : SatAgree (offeredHtlcReqs k h) (k.offeredHtlc h) := by sat_agree

theorem receivedHtlc_agree : SatAgree (receivedHtlcReqs k h e) (k.receivedHtlc h e) := by
  sat_agree

theorem offeredPtlc_agree : SatAgree (offeredPtlcReqs k) k.offeredPtlc := by sat_agree

theorem receivedPtlc_agree : SatAgree (receivedPtlcReqs k e) (k.receivedPtlc e) := by sat_agree

end outputs

/-! ## The proofs of a balanced tree -/

open BtcLean.Script.Taproot in
/-- In a tree built from leaves `xs`, path `j` is leaf `j` of `xs` with
`pathRange` of any leaf hash function that gives leaf `i` at `lo + i`. -/
theorem paths_build {α : Type} (key : α → UInt8 × List UInt8) :
    ∀ {n : Nat} {xs : List α} {t : TapTree α}, TapTree.build n xs = some t →
      ∀ (h : Nat → List UInt8) (lo : Nat),
        (∀ i (hi : i < xs.length), h (lo + i) = tapLeafHash (key xs[i]).1 (key xs[i]).2) →
        (TapTree.paths key t).length = xs.length ∧
          ∀ j (hj : j < xs.length),
            (TapTree.paths key t)[j]? = some (xs[j], pathRange h lo xs.length ((lo + j : Nat) : Int))
  | _, [], _, hb => by simp [TapTree.build] at hb
  | _, [a], t, hb => by
    simp only [TapTree.build, Option.some.injEq] at hb
    subst hb
    intro h lo _
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    simp [TapTree.paths, pathRange_one]
  | 0, _ :: _ :: _, _, hb => by simp [TapTree.build] at hb
  | n + 1, a :: b :: rest, t, hb => by
    simp only [TapTree.build, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨l, hl, r, hr, rfl⟩ := hb
    intro h lo hh
    set xs := a :: b :: rest with hxs
    set m := xs.length / 2 with hm
    have hlen : 2 ≤ xs.length := by simp [xs]
    have hhl : ∀ i (hi : i < (xs.take m).length),
        h (lo + i) = tapLeafHash (key (xs.take m)[i]).1 (key (xs.take m)[i]).2 := by
      intro i hi
      simp only [List.length_take] at hi
      rw [hh i (by omega), List.getElem_take]
    have hhr : ∀ i (hi : i < (xs.drop m).length),
        h (lo + m + i) = tapLeafHash (key (xs.drop m)[i]).1 (key (xs.drop m)[i]).2 := by
      intro i hi
      simp only [List.length_drop] at hi
      rw [Nat.add_assoc, hh _ (by omega), List.getElem_drop]
    obtain ⟨pl, ql⟩ := paths_build key hl h lo hhl
    obtain ⟨pr, qr⟩ := paths_build key hr h (lo + m) hhr
    have rl := PqGoose.Script.root_build key hl h lo hhl
    have rr := PqGoose.Script.root_build key hr h (lo + m) hhr
    have htl : (xs.take m).length = m := by simp only [List.length_take]; omega
    have hdl : (xs.drop m).length = xs.length - m := by simp only [List.length_drop]
    simp only [htl, hdl] at pl pr rl rr ql qr
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [TapTree.paths, List.length_append, List.length_map, pl, pr]; omega
    · simp only [TapTree.paths, rl, rr]
      rw [pathRange_split _ _ _ _ hlen]
      by_cases hjm : j < m
      · rw [List.getElem?_append_left (by simp [pl]; omega), List.getElem?_map, ql j hjm]
        split_ifs <;> first | omega | simp only [Option.map_some, List.getElem_take, hm]
      · rw [List.getElem?_append_right (by simp [pl]; omega), List.getElem?_map,
          List.length_map, pl, qr (j - m) (by omega)]
        have h3 : lo + m + (j - m) = lo + j := by omega
        have h4 : m + (j - m) = j := by omega
        simp only [Option.map_some, List.getElem_drop, h3, h4]
        split_ifs <;> first | omega | simp only [hm]

/-- The proofs of an output whose tree is balanced over its leaves: proof
`j` is leaf `j` with its leaf version and `pathRange` over the leaf
hashes. -/
theorem proofs_balanced {d : Output} {rule : Rule} (hb : TapTree.balanced d.leaves = some d.tree)
    (h : Nat → List UInt8)
    (hh : ∀ i (hi : i < d.leaves.length), h i =
      BtcLean.Script.Taproot.tapLeafHash (Output.leafKey rule d.leaves[i]).1
        (Output.leafKey rule d.leaves[i]).2) :
    (d.proofs rule).length = d.leaves.length ∧
      ∀ j (hj : j < d.leaves.length), (d.proofs rule)[j]? =
        some (d.leaves[j], MerkleProof.encode
          ⟨rule.leafVersion d.leaves[j].kind, pathRange h 0 d.leaves.length (j : Int)⟩) := by
  obtain ⟨hl, hp⟩ := paths_build (Output.leafKey rule) hb h 0
    (fun i hi => by rw [Nat.zero_add]; exact hh i hi)
  refine ⟨by simp [Output.proofs, hl], fun j hj => ?_⟩
  simp only [Output.proofs, List.getElem?_map, hp j hj, Option.map_some, Nat.zero_add]

/-- The leaves of a tree's paths are the tree's leaves. -/
theorem paths_fst {α : Type} (key : α → UInt8 × List UInt8) :
    ∀ t : TapTree α, (TapTree.paths key t).map Prod.fst = t.leaves
  | .leaf _ => rfl
  | .branch l r => by
    simp only [TapTree.paths, List.map_append, List.map_map, TapTree.leaves]
    rw [← paths_fst key l, ← paths_fst key r]
    rfl

/-- Proof `i` of an output is of leaf `i`. -/
theorem proofs_getElem?_fst (d : Output) (rule : Rule) (i : Nat) :
    ((d.proofs rule)[i]?).map Prod.fst = d.leaves[i]? := by
  rw [← List.getElem?_map]
  simp only [Output.proofs, List.map_map]
  rw [show (Prod.fst ∘ fun p : Leaf × List (List UInt8) =>
      (p.1, MerkleProof.encode ⟨rule.leafVersion p.1.kind, p.2⟩)) = Prod.fst from rfl,
    paths_fst]
  rfl

/-! ## The Go satisfier -/

/-- The items Go's loop collects for a leaf's requirements: the keyring's
signature items, the secrets, and btclean's lock checks of the spend. -/
def goItems (rule : Rule) (ring : PqChain.Tx.Keyring) (pre : List (List UInt8))
    (ctx : SpendContext) (l : Leaf) : List Req → Option (List (List UInt8)) :=
  reqsItems (ring.item rule ctx l) pre ctx.checkLockTime ctx.checkSequence

/-- The witness Go's `LeafWitness` returns for leaf `i` of an output whose
leaves Go holds as the requirement lists `rss`. -/
def goLeafWitness (rss : List (List Req)) (rule : Rule) (d : Output) (i : Nat)
    (ring : PqChain.Tx.Keyring) (pre : List (List UInt8)) (ctx : SpendContext) :
    Option (List (List UInt8)) :=
  match (d.proofs rule)[i]? with
  | none => none
  | some (l, proof) => (goItems rule ring pre ctx l (rss.getD i [])).map fun st =>
      Output.witness st l proof

/-- A walk that succeeds with fewer signature items also succeeds with
more. -/
theorem reqsItems_mono {sig sig' : List UInt8 → Option (List UInt8)}
    (h : ∀ k s, sig' k = some s → sig k = some s) (pre : List (List UInt8))
    (lockOk seqOk : Int → Bool) :
    ∀ {rs : List Req} {st : List (List UInt8)}, reqsItems sig' pre lockOk seqOk rs = some st →
      reqsItems sig pre lockOk seqOk rs = some st
  | [], _, hs => hs
  | r :: rs, st, hs => by
    simp only [reqsItems, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    refine ⟨a, ?_, b, reqsItems_mono h pre lockOk seqOk hb, rfl⟩
    cases r with
    | sig k =>
      simp only [reqItems, Option.bind_eq_some_iff] at ha ⊢
      obtain ⟨s, hs, hs2⟩ := ha
      exact ⟨s, h k s hs, hs2⟩
    | sigByHash k d =>
      simp only [reqItems, Option.bind_eq_some_iff] at ha ⊢
      obtain ⟨s, hs, hs2⟩ := ha
      exact ⟨s, h k s hs, hs2⟩
    | _ => exact ha

/-- Two signature-item functions give the same walk when they agree on
every non-empty item. -/
theorem reqsItems_congr {sig sig' : List UInt8 → Option (List UInt8)}
    (h : ∀ k s, s ≠ [] → (sig' k = some s ↔ sig k = some s)) (pre : List (List UInt8))
    (lockOk seqOk : Int → Bool) :
    ∀ rs : List Req, reqsItems sig' pre lockOk seqOk rs = reqsItems sig pre lockOk seqOk rs
  | [] => rfl
  | r :: rs => by
    simp only [reqsItems, reqsItems_congr h pre lockOk seqOk rs]
    congr 1
    cases r with
    | sig k | sigByHash k d =>
      simp only [reqItems]
      cases h1 : sig' k with
      | none =>
        cases h2 : sig k with
        | none => rfl
        | some s =>
          by_cases hs : s = []
          · simp [hs]
          · exact absurd ((h k s hs).2 h2) (by simp [h1])
      | some s =>
        by_cases hs : s = []
        · cases h2 : sig k with
          | none => simp [hs]
          | some s' =>
            by_cases hs' : s' = []
            · simp [hs, hs']
            · exact absurd ((h k s' hs').2 h2) (by simp [h1, hs, hs'])
        · rw [(h k s hs).1 h1]
    | _ => rfl

/-- A walk returns at most two items per requirement: a signature by hash
adds its key and its signature, and every other requirement at most one. -/
theorem reqsItems_length {sig : List UInt8 → Option (List UInt8)} {pre : List (List UInt8)}
    {lockOk seqOk : Int → Bool} :
    ∀ {rs : List Req} {st : List (List UInt8)}, reqsItems sig pre lockOk seqOk rs = some st →
      st.length ≤ 2 * rs.length
  | [], st, hs => by simp only [reqsItems, Option.some.injEq] at hs; subst hs; simp
  | r :: rs, st, hs => by
    simp only [reqsItems, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    have := reqsItems_length hb
    have ha1 : a.length ≤ 2 := by
      cases r with
      | sig k =>
        simp only [reqItems, Option.bind_eq_some_iff] at ha
        obtain ⟨s, -, hs⟩ := ha
        split at hs <;> cases hs; simp
      | hash d =>
        simp only [reqItems, Option.map_eq_some_iff] at ha
        obtain ⟨x, -, rfl⟩ := ha; simp
      | hashUnsized d =>
        simp only [reqItems, Option.map_eq_some_iff] at ha
        obtain ⟨x, -, rfl⟩ := ha; simp
      | older n =>
        simp only [reqItems] at ha
        split at ha <;> cases ha; simp
      | after n =>
        simp only [reqItems] at ha
        split at ha <;> cases ha; simp
      | sigByHash k d =>
        simp only [reqItems, Option.bind_eq_some_iff] at ha
        obtain ⟨s, -, hs⟩ := ha
        split at hs <;> cases hs; simp
    simp only [List.length_append, List.length_cons]
    omega

/-- The material a keyring makes, seen by the leaf's spend: `envSig` keeps
an item of `Keyring.item` when the spend's check accepts it. -/
theorem envItems_material (rule : Rule) (ring : PqChain.Tx.Keyring) (pre : List (List UInt8))
    (ctx : SpendContext) (l : Leaf) (rs : List Req) :
    envItems (Output.leafEnv rule ctx l) (ring.material rule pre ctx l) rs =
      reqsItems (envSig (Output.leafEnv rule ctx l) (ring.material rule pre ctx l)) pre
        ctx.checkLockTime ctx.checkSequence rs := rfl

/-- **The refinement.** When PqChain's `leafWitness` returns a witness for
leaf `i`, with material from a keyring, Go's loop over the leaf's
requirement list returns the same witness, for requirement lists that
agree with the output's leaves. -/
theorem leafWitness_go {rss : List (List Req)} {d : Output} (hagree : SatAgree rss d)
    {rule : Rule} {i : Nat} {ring : PqChain.Tx.Keyring} {pre : List (List UInt8)}
    {ctx : SpendContext} {w : List (List UInt8)}
    (h : PqChain.Tx.leafWitness rule d i (ring.material rule pre) ctx = some w) :
    goLeafWitness rss rule d i ring pre ctx = some w := by
  unfold PqChain.Tx.leafWitness at h
  unfold goLeafWitness
  split at h
  · cases h
  rename_i l proof hget
  rw [hget]
  split at h
  · cases h
  split at h
  · cases h
  rename_i stack hsat
  split at h
  · cases h
    have hl : d.leaves[i]? = some l := by
      rw [← proofs_getElem?_fst, hget]; rfl
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    have hir : i < rss.length := by rw [hagree.length]; exact hi
    rw [leaf_satisfy_reqs (hagree.frags i hir hi)] at hsat
    unfold goItems
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir, Option.getD_some]
    have hsat' : reqsItems (envSig (Output.leafEnv rule ctx d.leaves[i])
        (ring.material rule pre ctx d.leaves[i])) pre ctx.checkLockTime ctx.checkSequence rss[i] =
        some stack := hsat
    have hgo := reqsItems_mono (sig := ring.item rule ctx d.leaves[i]) ?_ pre _ _ hsat'
    · simp only [hgo, Option.map_some]
    · intro k s hs
      simp only [envSig, Option.bind_eq_some_iff] at hs
      obtain ⟨s', hs', hok⟩ := hs
      split at hok
      · cases hok; exact hs'
      · cases hok
  · cases h

/-- What a correct keyring's oracles return: a P-521 signature is 132 bytes
and verifies, and a SHRINCS signature verifies, each under the rule's
verification for its key and message. This is a hypothesis about the
signing oracles, not a property this development proves of any signer. -/
def KeyringSound (rule : Rule) (ring : PqChain.Tx.Keyring) : Prop :=
  (∀ key msg sig, ring.signers.p521 key msg = some sig →
    sig.length = 132 ∧ rule.schemes.verify .p521 key msg sig = true) ∧
  (∀ key msg sig, ring.signers.shrincs key msg = some sig →
    rule.schemes.verify .shrincs key msg sig = true)

/-- A sound keyring's items are accepted by the leaf's signature check. -/
theorem item_sigOk {rule : Rule} {ring : PqChain.Tx.Keyring} (hs : KeyringSound rule ring)
    {ctx : SpendContext} {l : Leaf} {key s : List UInt8}
    (h : ring.item rule ctx l key = some s) : (Output.leafEnv rule ctx l).sigOk s key = true := by
  rw [Output.leafEnv_sigOk_iff]
  simp only [PqChain.Tx.Keyring.item, Option.bind_eq_some_iff] at h
  obtain ⟨sh, hmsg, hitem⟩ := h
  split at hitem
  · rename_i hsch
    simp only [Option.map_eq_some_iff] at hitem
    obtain ⟨sig, hsig, rfl⟩ := hitem
    obtain ⟨hlen, hver⟩ := hs.1 key _ sig hsig
    by_cases h0 : ring.hashType key = 0
    · refine ⟨.p521, 0, sig, sh, hsch, ?_, ?_, hver⟩
      · simp only [h0, ite_true]
        exact (sigItem_p521_eq_some_iff _ _ _).2 (.inl ⟨hlen, rfl, rfl⟩)
      · rw [← h0]; exact hmsg
    · refine ⟨.p521, ring.hashType key, sig, sh, hsch, ?_, hmsg, hver⟩
      simp only [h0, ite_false]
      exact (sigItem_p521_eq_some_iff _ _ _).2 (.inr ⟨by simp [hlen], h0, rfl⟩)
  · rename_i hsch
    simp only [Option.map_eq_some_iff] at hitem
    obtain ⟨sig, hsig, rfl⟩ := hitem
    exact ⟨.shrincs, ring.hashType key, sig, sh, hsch,
      (sigItem_shrincs_eq_some_iff _ _ _).2 rfl, hmsg, hs.2 key _ sig hsig⟩
  · cases hitem

/-- The witness Go returns is the witness PqChain's `leafWitness` returns,
when the keyring is sound and leaf `i` is not an ECC leaf under a rule that
disables ECC. -/
theorem leafWitness_eq_go {rss : List (List Req)} {d : Output} (hagree : SatAgree rss d)
    {rule : Rule} {i : Nat} {ring : PqChain.Tx.Keyring} (hsound : KeyringSound rule ring)
    (hecc : ∀ h : i < d.leaves.length, d.leaves[i].kind = .ecc → rule.eccDisabled = false)
    (pre : List (List UInt8)) (ctx : SpendContext) :
    PqChain.Tx.leafWitness rule d i (ring.material rule pre) ctx =
      goLeafWitness rss rule d i ring pre ctx := by
  unfold PqChain.Tx.leafWitness goLeafWitness
  cases hget : (d.proofs rule)[i]? with
  | none => rfl
  | some lp =>
    obtain ⟨l, proof⟩ := lp
    have hl : d.leaves[i]? = some l := by
      rw [← proofs_getElem?_fst, hget]; rfl
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    have hir : i < rss.length := by rw [hagree.length]; exact hi
    simp only
    rw [ite_eq_right (fun h => by simp [hecc hi h.1] at h)]
    rw [leaf_satisfy_reqs (hagree.frags i hir hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hir, Option.getD_some, goItems]
    have he : envItems (Output.leafEnv rule ctx d.leaves[i]) (ring.material rule pre ctx d.leaves[i])
        rss[i] = reqsItems (ring.item rule ctx d.leaves[i]) pre ctx.checkLockTime
          ctx.checkSequence rss[i] := by
      rw [envItems_material]
      apply reqsItems_congr
      intro k s hs
      simp only [envSig, PqChain.Tx.Keyring.material, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨s', hs', hok⟩
        split at hok
        · cases hok; exact hs'
        · cases hok
      · intro h
        exact ⟨s, h, by rw [ite_eq_left (item_sigOk hsound h)]⟩
    rw [he]
    cases hgo : reqsItems (ring.item rule ctx d.leaves[i]) pre ctx.checkLockTime
        ctx.checkSequence rss[i] with
    | none => rfl
    | some st =>
      have hlen : st.length ≤ 2 * rss[i].length := reqsItems_length hgo
      have hroom := hagree.room i hir hi
      simp only [Option.map_some]
      rw [ite_eq_left (by omega)]

end PqGoose.Wit
