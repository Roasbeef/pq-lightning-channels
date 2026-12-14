import PqVcv.Shrincs.Hash

/-!
# Output trees and the collision extractor

A channel output commits to a tree of leaves with BIP 341's tagged hashes:
a leaf hashes to `H_TapLeaf(version ‖ compact_size(len) ‖ script)` and an
inner node to `H_TapBranch(min(a, b) ‖ max(a, b))`, where
`H_tag(m) = SHA-256(SHA-256(tag) ‖ SHA-256(tag) ‖ m)`. A spend reveals a leaf
and the sibling hashes on its path, and the base-layer rule checks that
climbing the path from the leaf's hash reaches the output's root.

The chain package (`docs/formal/chain`, through btclean's
`LeanScript.Pq.Output.Binding`) assumes that no tagged-hash input of the
output's tree has a second preimage, and under that hypothesis proves that
the leaf of an accepted spend is a leaf of the tree. This module replaces
the hypothesis by a computation: `extract` takes the tree and the revealed
leaf and path and returns a pair of byte strings, and
`mem_paths_of_extract_eq_none` and `collision_of_extract_eq_some` prove that when the climb reaches the root, either the
revealed leaf and path are one of the tree's own, or `extract` returns two
different inputs on which SHA-256 agrees.

The definitions restate the byte layout of BIP 341 over VCVio's SHA-256.
btclean cannot be imported at this toolchain, so the restatement is
compared with it by hand and by the vectors at the end, which are BIP 341's
own tap leaf and tap branch values.
-/

namespace PqVcv.Channel

open PqVcv.Shrincs (toBA ofBA)
open VCVio.Algorithms.Sha2 (sha256)

/-- A 32-byte hash. -/
abbrev Hash32 := Vector UInt8 32

/-- SHA-256 of a byte string, as 32 bytes. -/
def sha (m : List UInt8) : Hash32 := Vector.ofFn fun i => (ofBA (sha256 (toBA m))).getD i 0

/-- A SHA-256 collision: two different byte strings with the same hash. -/
def IsCollision (p : List UInt8 × List UInt8) : Prop := p.1 ≠ p.2 ∧ sha p.1 = sha p.2

instance (p : List UInt8 × List UInt8) : Decidable (IsCollision p) := by
  unfold IsCollision; infer_instance

/-- The bytes of the tag `TapLeaf`. -/
def tagLeaf : List UInt8 := [84, 97, 112, 76, 101, 97, 102]

/-- The bytes of the tag `TapBranch`. -/
def tagBranch : List UInt8 := [84, 97, 112, 66, 114, 97, 110, 99, 104]

/-- The prefix `SHA-256(tag) ‖ SHA-256(tag)` of a tagged hash's input. -/
def tagPrefix (tag : List UInt8) : List UInt8 := (sha tag).toList ++ (sha tag).toList

/-- Bitcoin's compact size encoding of a length. -/
def compactSize (n : ℕ) : List UInt8 :=
  if n < 253 then [UInt8.ofNat n]
  else if n < 2 ^ 16 then 253 :: (List.range 2).map fun i => UInt8.ofNat (n / 256 ^ i)
  else if n < 2 ^ 32 then 254 :: (List.range 4).map fun i => UInt8.ofNat (n / 256 ^ i)
  else 255 :: (List.range 8).map fun i => UInt8.ofNat (n / 256 ^ i)

/-- A leaf of an output tree: a leaf version and a script. -/
structure Leaf where
  /-- The leaf version, which selects the leaf's kind. -/
  version : UInt8
  /-- The leaf's script. -/
  script : List UInt8
  deriving DecidableEq

/-- The SHA-256 input of a leaf's tagged hash. -/
def leafInput (l : Leaf) : List UInt8 :=
  tagPrefix tagLeaf ++ (l.version :: compactSize l.script.length ++ l.script)

/-- Lexicographic order on byte strings. -/
def lexLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLe as bs else decide (a < b)

/-- Two 32-byte hashes in BIP 341's sorted order. -/
def sorted (a b : Hash32) : List UInt8 :=
  if lexLe a.toList b.toList then a.toList ++ b.toList else b.toList ++ a.toList

/-- The SHA-256 input of the tagged hash of an inner node with children `a`
and `b`. -/
def branchInput (a b : Hash32) : List UInt8 := tagPrefix tagBranch ++ sorted a b

/-- An output tree. -/
inductive Tree where
  /-- A leaf. -/
  | leaf (l : Leaf)
  /-- An inner node. -/
  | branch (left right : Tree)

namespace Tree

/-- The SHA-256 input of a tree's root hash, with the root itself. -/
def inputAndRoot : Tree → List UInt8 × Hash32
  | .leaf l => (leafInput l, sha (leafInput l))
  | .branch a b =>
    let i := branchInput a.inputAndRoot.2 b.inputAndRoot.2
    (i, sha i)

/-- The SHA-256 input of a tree's root hash. -/
def input (t : Tree) : List UInt8 := t.inputAndRoot.1

/-- The root of a tree. -/
def root (t : Tree) : Hash32 := t.inputAndRoot.2

theorem root_eq (t : Tree) : t.root = sha t.input := by
  cases t <;> rfl

@[simp] theorem input_leaf (l : Leaf) : (Tree.leaf l).input = leafInput l := rfl

@[simp] theorem input_branch (a b : Tree) :
    (Tree.branch a b).input = branchInput a.root b.root := rfl

/-- Each leaf with its path, siblings listed from the root down. -/
def paths : Tree → List (Leaf × List Hash32)
  | .leaf l => [(l, [])]
  | .branch a b =>
    a.paths.map (fun p => (p.1, b.root :: p.2)) ++ b.paths.map (fun p => (p.1, a.root :: p.2))

/-- The leaves of a tree. -/
def leaves (t : Tree) : List Leaf := t.paths.map Prod.fst

end Tree

/-- The SHA-256 input at the top of the climb from leaf `l` along a path
whose siblings are listed from the root down. -/
def climbInput (l : Leaf) : List Hash32 → List UInt8
  | [] => leafInput l
  | s :: rest => branchInput (sha (climbInput l rest)) s

/-- The root that a spend of leaf `l` with the given path claims. -/
def climb (l : Leaf) (path : List Hash32) : Hash32 := sha (climbInput l path)

/-- **The collision extractor.** Compare the climb's inputs with the tree's
from the root down. The first place they differ is a collision, since the
hashes above it agree. Where they agree but the shapes differ, one is a
leaf input and the other a branch input with the same first 32 bytes, so the
tags collide. -/
def extract (t : Tree) (l : Leaf) (path : List Hash32) : Option (List UInt8 × List UInt8) :=
  if climbInput l path ≠ t.input then some (climbInput l path, t.input)
  else
    match t, path with
    | .leaf _, [] => none
    | .leaf _, _ :: _ => some (tagBranch, tagLeaf)
    | .branch _ _, [] => some (tagLeaf, tagBranch)
    | .branch a b, _ :: rest =>
      if sha (climbInput l rest) = a.root then extract a l rest else extract b l rest

/-! ## The encodings are injective -/

theorem tagLeaf_ne_tagBranch : tagLeaf ≠ tagBranch := by decide

theorem compactSize_length_pos (n : ℕ) : 0 < (compactSize n).length := by
  unfold compactSize; split_ifs <;> simp

/-- The first byte of a compact size encoding. -/
theorem compactSize_head (n : ℕ) :
    (compactSize n).head? =
      some (if n < 253 then UInt8.ofNat n else if n < 2 ^ 16 then 253
        else if n < 2 ^ 32 then 254 else 255) := by
  unfold compactSize; split_ifs <;> simp

theorem compactSize_length (n : ℕ) :
    (compactSize n).length =
      if n < 253 then 1 else if n < 2 ^ 16 then 3 else if n < 2 ^ 32 then 5 else 9 := by
  unfold compactSize; split_ifs <;> simp

theorem ofNat_toNat_of_lt {n : ℕ} (h : n < 253) : (UInt8.ofNat n).toNat = n := by
  simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]; omega

/-- Compact size encodings whose first bytes agree have the same length. -/
theorem compactSize_length_eq_of_head {n m : ℕ}
    (h : (compactSize n).head? = (compactSize m).head?) :
    (compactSize n).length = (compactSize m).length := by
  rw [compactSize_head, compactSize_head, Option.some.injEq] at h
  rw [compactSize_length, compactSize_length]
  by_cases hn : n < 253 <;> by_cases hm : m < 253
  · simp [hn, hm]
  · exfalso
    simp only [hn, hm, ↓reduceIte] at h
    have := congrArg UInt8.toNat h
    rw [ofNat_toNat_of_lt hn] at this
    split_ifs at this <;> simp at this <;> omega
  · exfalso
    simp only [hn, hm, ↓reduceIte] at h
    have := congrArg UInt8.toNat h
    rw [ofNat_toNat_of_lt hm] at this
    split_ifs at this <;> simp at this <;> omega
  · simp only [hn, hm, ↓reduceIte] at h ⊢
    split_ifs at h ⊢ <;> first | rfl | (exfalso; revert h; decide)

/-- A script determines and is determined by its length-prefixed encoding. -/
theorem compactSize_append_injective {s s' : List UInt8}
    (h : compactSize s.length ++ s = compactSize s'.length ++ s') : s = s' := by
  have hh := congrArg List.head? h
  have hne : ∀ n, compactSize n ≠ [] := fun n hn => by
    have := compactSize_length_pos n; rw [hn] at this; simp at this
  rw [List.head?_append_of_ne_nil _ (hne _), List.head?_append_of_ne_nil _ (hne _)] at hh
  exact (List.append_inj h (compactSize_length_eq_of_head hh)).2

theorem leafInput_injective {l l' : Leaf} (h : leafInput l = leafInput l') : l = l' := by
  unfold leafInput at h
  have h1 := List.append_cancel_left h
  simp only [List.cons_append, List.cons.injEq] at h1
  obtain ⟨hv, hs⟩ := h1
  have := compactSize_append_injective hs
  cases l; cases l'; simp_all

theorem sorted_eq {a b c d : Hash32} (h : sorted a b = sorted c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sorted at h
  have hl : ∀ x y : Hash32, x.toList.length = y.toList.length := by simp
  split_ifs at h
  · obtain ⟨h1, h2⟩ := List.append_inj h (hl _ _)
    exact Or.inl ⟨Vector.toList_inj.mp h1, Vector.toList_inj.mp h2⟩
  · obtain ⟨h1, h2⟩ := List.append_inj h (hl _ _)
    exact Or.inr ⟨Vector.toList_inj.mp h1, Vector.toList_inj.mp h2⟩
  · obtain ⟨h1, h2⟩ := List.append_inj h (hl _ _)
    exact Or.inr ⟨Vector.toList_inj.mp h2, Vector.toList_inj.mp h1⟩
  · obtain ⟨h1, h2⟩ := List.append_inj h (hl _ _)
    exact Or.inl ⟨Vector.toList_inj.mp h2, Vector.toList_inj.mp h1⟩

theorem branchInput_eq {a b c d : Hash32} (h : branchInput a b = branchInput c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  sorted_eq (List.append_cancel_left h)

/-- A leaf input and a branch input with the same bytes share their first 32
bytes, which are the hashes of the two tags. -/
theorem tag_collision_of_leafInput_eq_branchInput {l : Leaf} {a b : Hash32}
    (h : leafInput l = branchInput a b) : IsCollision (tagLeaf, tagBranch) := by
  refine ⟨tagLeaf_ne_tagBranch, ?_⟩
  unfold leafInput branchInput tagPrefix at h
  simp only [List.append_assoc] at h
  have hl : (sha tagLeaf).toList.length = (sha tagBranch).toList.length := by simp
  exact Vector.toList_inj.mp (List.append_inj h hl).1

/-! ## The extractor's specification -/

/-- When the extractor finds nothing, the spend's leaf and path are one of
the tree's own. -/
theorem mem_paths_of_extract_eq_none (t : Tree) (l : Leaf) (path : List Hash32)
    (hnone : extract t l path = none) : (l, path) ∈ t.paths := by
  induction t generalizing path with
  | leaf l₀ =>
    rw [extract.eq_def] at hnone
    split_ifs at hnone with hne
    rw [not_not] at hne
    cases path with
    | nil =>
      have : l = l₀ := leafInput_injective hne
      subst this
      simp [Tree.paths]
    | cons s rest => cases hnone
  | branch a b iha ihb =>
    rw [extract.eq_def] at hnone
    split_ifs at hnone with hne
    rw [not_not] at hne
    cases path with
    | nil => cases hnone
    | cons s rest =>
      simp only [climbInput, Tree.input_branch] at hne
      have hpaths : ∀ x, (x ∈ (Tree.branch a b).paths ↔
          x ∈ a.paths.map (fun p => (p.1, b.root :: p.2)) ∨
            x ∈ b.paths.map (fun p => (p.1, a.root :: p.2))) := by
        intro x; simp [Tree.paths]
      rw [hpaths]
      by_cases ha : sha (climbInput l rest) = a.root
      · simp only [ha, ↓reduceIte] at hnone
        have hm := iha rest hnone
        have hs : s = b.root := by
          rcases branchInput_eq hne with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · rw [h2, ← ha, h1]
        left
        exact List.mem_map.mpr ⟨(l, rest), hm, by simp [hs]⟩
      · simp only [ha, ↓reduceIte] at hnone
        have hm := ihb rest hnone
        rcases branchInput_eq hne with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 ha
        · right
          exact List.mem_map.mpr ⟨(l, rest), hm, by simp [h2]⟩

/-- When the climb reaches the root and the extractor returns a pair, the
pair is a SHA-256 collision. -/
theorem collision_of_extract_eq_some (t : Tree) (l : Leaf) (path : List Hash32)
    (h : climb l path = t.root) {p : List UInt8 × List UInt8}
    (hsome : extract t l path = some p) : IsCollision p := by
  induction t generalizing path with
  | leaf l₀ =>
    rw [extract.eq_def] at hsome
    split_ifs at hsome with hne
    · rw [Option.some.injEq] at hsome
      subst hsome
      exact ⟨hne, by rw [← Tree.root_eq]; exact h⟩
    rw [not_not] at hne
    cases path with
    | nil => cases hsome
    | cons s rest =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      simp only [climbInput, Tree.input_leaf] at hne
      have := tag_collision_of_leafInput_eq_branchInput hne.symm
      exact ⟨this.1.symm, this.2.symm⟩
  | branch a b iha ihb =>
    rw [extract.eq_def] at hsome
    split_ifs at hsome with hne
    · rw [Option.some.injEq] at hsome
      subst hsome
      exact ⟨hne, by rw [← Tree.root_eq]; exact h⟩
    rw [not_not] at hne
    cases path with
    | nil =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      simp only [climbInput, Tree.input_branch] at hne
      exact tag_collision_of_leafInput_eq_branchInput hne
    | cons s rest =>
      simp only [climbInput, Tree.input_branch] at hne
      by_cases ha : sha (climbInput l rest) = a.root
      · simp only [ha, ↓reduceIte] at hsome
        exact iha rest ha hsome
      · simp only [ha, ↓reduceIte] at hsome
        rcases branchInput_eq hne with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 ha
        · exact ihb rest h1 hsome

/-- The spent leaf of a spend whose climb reaches the root is a leaf of the
tree, or `extract` returns a SHA-256 collision. -/
theorem mem_leaves_or_collision {t : Tree} {l : Leaf} {path : List Hash32}
    (h : climb l path = t.root) :
    l ∈ t.leaves ∨ ∃ p, extract t l path = some p ∧ IsCollision p := by
  cases he : extract t l path with
  | none => exact Or.inl (List.mem_map.mpr ⟨_, mem_paths_of_extract_eq_none t l path he, rfl⟩)
  | some p => exact Or.inr ⟨p, rfl, collision_of_extract_eq_some t l path h he⟩

/-! ## BIP 341 vectors

The guards below check the restatement against BIP 341's wallet test
vectors (`bip-0341/wallet-test-vectors.json`, as btclean's
`Tests/Taproot.lean` carries them): each leaf's `TapLeaf` hash, the tree's
merkle root, and the climb along each published control block's path. They
run when the module builds. -/

/-- Decode hex digits into bytes. -/
def hexBytes (s : String) : List UInt8 :=
  let digit (c : Char) : ℕ :=
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * digit a + digit b) :: go rest
    | _ => []
  go s.toList

/-- A 32-byte hash from hex. -/
def hex32 (s : String) : Hash32 := Vector.ofFn fun i => (hexBytes s).getD i 0

/-- The path of a control block, from the root down: the 32-byte chunks after
the first 33 bytes, reversed. -/
def controlPath (cb : String) : List Hash32 :=
  let bs := (hexBytes cb).drop 33
  ((List.range (bs.length / 32)).map fun i => Vector.ofFn fun j : Fin 32 =>
    bs.getD (32 * i + j.val) 0).reverse

/-- The script tree of BIP 341 wallet vector `scriptPubKey[3]`. -/
def bip341Tree3 : Tree :=
  (.branch ((.leaf ⟨192, hexBytes "20387671353e273264c495656e27e39ba899ea8fee3bb69fb2a680e22093447d48ac"⟩)) ((.leaf ⟨250, hexBytes "06424950333431"⟩)))

#guard (bip341Tree3).root = hex32 "6c2dc106ab816b73f9d07e3cd1ef2c8c1256f519748e0813e4edd2405d277bef"
#guard sha (leafInput ⟨192, hexBytes "20387671353e273264c495656e27e39ba899ea8fee3bb69fb2a680e22093447d48ac"⟩) = hex32 "8ad69ec7cf41c2a4001fd1f738bf1e505ce2277acdcaa63fe4765192497f47a7"
#guard sha (leafInput ⟨250, hexBytes "06424950333431"⟩) = hex32 "f224a923cd0021ab202ab139cc56802ddb92dcfc172b9212261a539df79a112a"
#guard climb ⟨192, hexBytes "20387671353e273264c495656e27e39ba899ea8fee3bb69fb2a680e22093447d48ac"⟩ (controlPath "c0ee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf3786592f224a923cd0021ab202ab139cc56802ddb92dcfc172b9212261a539df79a112a") = (bip341Tree3).root
#guard extract bip341Tree3 ⟨192, hexBytes "20387671353e273264c495656e27e39ba899ea8fee3bb69fb2a680e22093447d48ac"⟩ (controlPath "c0ee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf3786592f224a923cd0021ab202ab139cc56802ddb92dcfc172b9212261a539df79a112a") = none
#guard climb ⟨250, hexBytes "06424950333431"⟩ (controlPath "faee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf37865928ad69ec7cf41c2a4001fd1f738bf1e505ce2277acdcaa63fe4765192497f47a7") = (bip341Tree3).root
#guard extract bip341Tree3 ⟨250, hexBytes "06424950333431"⟩ (controlPath "faee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf37865928ad69ec7cf41c2a4001fd1f738bf1e505ce2277acdcaa63fe4765192497f47a7") = none

/-- The script tree of BIP 341 wallet vector `scriptPubKey[4]`. -/
def bip341Tree4 : Tree :=
  (.branch ((.leaf ⟨192, hexBytes "2044b178d64c32c4a05cc4f4d1407268f764c940d20ce97abfd44db5c3592b72fdac"⟩)) ((.leaf ⟨192, hexBytes "07546170726f6f74"⟩)))

#guard (bip341Tree4).root = hex32 "ab179431c28d3b68fb798957faf5497d69c883c6fb1e1cd9f81483d87bac90cc"
#guard sha (leafInput ⟨192, hexBytes "2044b178d64c32c4a05cc4f4d1407268f764c940d20ce97abfd44db5c3592b72fdac"⟩) = hex32 "64512fecdb5afa04f98839b50e6f0cb7b1e539bf6f205f67934083cdcc3c8d89"
#guard sha (leafInput ⟨192, hexBytes "07546170726f6f74"⟩) = hex32 "2cb2b90daa543b544161530c925f285b06196940d6085ca9474d41dc3822c5cb"
#guard climb ⟨192, hexBytes "2044b178d64c32c4a05cc4f4d1407268f764c940d20ce97abfd44db5c3592b72fdac"⟩ (controlPath "c1f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8dd82cb2b90daa543b544161530c925f285b06196940d6085ca9474d41dc3822c5cb") = (bip341Tree4).root
#guard extract bip341Tree4 ⟨192, hexBytes "2044b178d64c32c4a05cc4f4d1407268f764c940d20ce97abfd44db5c3592b72fdac"⟩ (controlPath "c1f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8dd82cb2b90daa543b544161530c925f285b06196940d6085ca9474d41dc3822c5cb") = none
#guard climb ⟨192, hexBytes "07546170726f6f74"⟩ (controlPath "c1f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8dd864512fecdb5afa04f98839b50e6f0cb7b1e539bf6f205f67934083cdcc3c8d89") = (bip341Tree4).root
#guard extract bip341Tree4 ⟨192, hexBytes "07546170726f6f74"⟩ (controlPath "c1f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8dd864512fecdb5afa04f98839b50e6f0cb7b1e539bf6f205f67934083cdcc3c8d89") = none

/-- The script tree of BIP 341 wallet vector `scriptPubKey[5]`. -/
def bip341Tree5 : Tree :=
  (.branch ((.leaf ⟨192, hexBytes "2072ea6adcf1d371dea8fba1035a09f3d24ed5a059799bae114084130ee5898e69ac"⟩)) (.branch ((.leaf ⟨192, hexBytes "202352d137f2f3ab38d1eaa976758873377fa5ebb817372c71e2c542313d4abda8ac"⟩)) ((.leaf ⟨192, hexBytes "207337c0dd4253cb86f2c43a2351aadd82cccb12a172cd120452b9bb8324f2186aac"⟩))))

#guard (bip341Tree5).root = hex32 "ccbd66c6f7e8fdab47b3a486f59d28262be857f30d4773f2d5ea47f7761ce0e2"
#guard sha (leafInput ⟨192, hexBytes "2072ea6adcf1d371dea8fba1035a09f3d24ed5a059799bae114084130ee5898e69ac"⟩) = hex32 "2645a02e0aac1fe69d69755733a9b7621b694bb5b5cde2bbfc94066ed62b9817"
#guard sha (leafInput ⟨192, hexBytes "202352d137f2f3ab38d1eaa976758873377fa5ebb817372c71e2c542313d4abda8ac"⟩) = hex32 "ba982a91d4fc552163cb1c0da03676102d5b7a014304c01f0c77b2b8e888de1c"
#guard sha (leafInput ⟨192, hexBytes "207337c0dd4253cb86f2c43a2351aadd82cccb12a172cd120452b9bb8324f2186aac"⟩) = hex32 "9e31407bffa15fefbf5090b149d53959ecdf3f62b1246780238c24501d5ceaf6"
#guard climb ⟨192, hexBytes "2072ea6adcf1d371dea8fba1035a09f3d24ed5a059799bae114084130ee5898e69ac"⟩ (controlPath "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6fffe578e9ea769027e4f5a3de40732f75a88a6353a09d767ddeb66accef85e553") = (bip341Tree5).root
#guard extract bip341Tree5 ⟨192, hexBytes "2072ea6adcf1d371dea8fba1035a09f3d24ed5a059799bae114084130ee5898e69ac"⟩ (controlPath "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6fffe578e9ea769027e4f5a3de40732f75a88a6353a09d767ddeb66accef85e553") = none
#guard climb ⟨192, hexBytes "202352d137f2f3ab38d1eaa976758873377fa5ebb817372c71e2c542313d4abda8ac"⟩ (controlPath "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6f9e31407bffa15fefbf5090b149d53959ecdf3f62b1246780238c24501d5ceaf62645a02e0aac1fe69d69755733a9b7621b694bb5b5cde2bbfc94066ed62b9817") = (bip341Tree5).root
#guard extract bip341Tree5 ⟨192, hexBytes "202352d137f2f3ab38d1eaa976758873377fa5ebb817372c71e2c542313d4abda8ac"⟩ (controlPath "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6f9e31407bffa15fefbf5090b149d53959ecdf3f62b1246780238c24501d5ceaf62645a02e0aac1fe69d69755733a9b7621b694bb5b5cde2bbfc94066ed62b9817") = none
#guard climb ⟨192, hexBytes "207337c0dd4253cb86f2c43a2351aadd82cccb12a172cd120452b9bb8324f2186aac"⟩ (controlPath "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6fba982a91d4fc552163cb1c0da03676102d5b7a014304c01f0c77b2b8e888de1c2645a02e0aac1fe69d69755733a9b7621b694bb5b5cde2bbfc94066ed62b9817") = (bip341Tree5).root
#guard extract bip341Tree5 ⟨192, hexBytes "207337c0dd4253cb86f2c43a2351aadd82cccb12a172cd120452b9bb8324f2186aac"⟩ (controlPath "c0e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6fba982a91d4fc552163cb1c0da03676102d5b7a014304c01f0c77b2b8e888de1c2645a02e0aac1fe69d69755733a9b7621b694bb5b5cde2bbfc94066ed62b9817") = none

/-- The script tree of BIP 341 wallet vector `scriptPubKey[6]`. -/
def bip341Tree6 : Tree :=
  (.branch ((.leaf ⟨192, hexBytes "2071981521ad9fc9036687364118fb6ccd2035b96a423c59c5430e98310a11abe2ac"⟩)) (.branch ((.leaf ⟨192, hexBytes "20d5094d2dbe9b76e2c245a2b89b6006888952e2faa6a149ae318d69e520617748ac"⟩)) ((.leaf ⟨192, hexBytes "20c440b462ad48c7a77f94cd4532d8f2119dcebbd7c9764557e62726419b08ad4cac"⟩))))

#guard (bip341Tree6).root = hex32 "2f6b2c5397b6d68ca18e09a3f05161668ffe93a988582d55c6f07bd5b3329def"
#guard sha (leafInput ⟨192, hexBytes "2071981521ad9fc9036687364118fb6ccd2035b96a423c59c5430e98310a11abe2ac"⟩) = hex32 "f154e8e8e17c31d3462d7132589ed29353c6fafdb884c5a6e04ea938834f0d9d"
#guard sha (leafInput ⟨192, hexBytes "20d5094d2dbe9b76e2c245a2b89b6006888952e2faa6a149ae318d69e520617748ac"⟩) = hex32 "737ed1fe30bc42b8022d717b44f0d93516617af64a64753b7a06bf16b26cd711"
#guard sha (leafInput ⟨192, hexBytes "20c440b462ad48c7a77f94cd4532d8f2119dcebbd7c9764557e62726419b08ad4cac"⟩) = hex32 "d7485025fceb78b9ed667db36ed8b8dc7b1f0b307ac167fa516fe4352b9f4ef7"
#guard climb ⟨192, hexBytes "2071981521ad9fc9036687364118fb6ccd2035b96a423c59c5430e98310a11abe2ac"⟩ (controlPath "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312d3cd369a528b326bc9d2133cbd2ac21451acb31681a410434672c8e34fe757e91") = (bip341Tree6).root
#guard extract bip341Tree6 ⟨192, hexBytes "2071981521ad9fc9036687364118fb6ccd2035b96a423c59c5430e98310a11abe2ac"⟩ (controlPath "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312d3cd369a528b326bc9d2133cbd2ac21451acb31681a410434672c8e34fe757e91") = none
#guard climb ⟨192, hexBytes "20d5094d2dbe9b76e2c245a2b89b6006888952e2faa6a149ae318d69e520617748ac"⟩ (controlPath "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312dd7485025fceb78b9ed667db36ed8b8dc7b1f0b307ac167fa516fe4352b9f4ef7f154e8e8e17c31d3462d7132589ed29353c6fafdb884c5a6e04ea938834f0d9d") = (bip341Tree6).root
#guard extract bip341Tree6 ⟨192, hexBytes "20d5094d2dbe9b76e2c245a2b89b6006888952e2faa6a149ae318d69e520617748ac"⟩ (controlPath "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312dd7485025fceb78b9ed667db36ed8b8dc7b1f0b307ac167fa516fe4352b9f4ef7f154e8e8e17c31d3462d7132589ed29353c6fafdb884c5a6e04ea938834f0d9d") = none
#guard climb ⟨192, hexBytes "20c440b462ad48c7a77f94cd4532d8f2119dcebbd7c9764557e62726419b08ad4cac"⟩ (controlPath "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312d737ed1fe30bc42b8022d717b44f0d93516617af64a64753b7a06bf16b26cd711f154e8e8e17c31d3462d7132589ed29353c6fafdb884c5a6e04ea938834f0d9d") = (bip341Tree6).root
#guard extract bip341Tree6 ⟨192, hexBytes "20c440b462ad48c7a77f94cd4532d8f2119dcebbd7c9764557e62726419b08ad4cac"⟩ (controlPath "c155adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312d737ed1fe30bc42b8022d717b44f0d93516617af64a64753b7a06bf16b26cd711f154e8e8e17c31d3462d7132589ed29353c6fafdb884c5a6e04ea938834f0d9d") = none

end PqVcv.Channel
