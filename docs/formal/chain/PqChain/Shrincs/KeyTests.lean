import PqChain.Shrincs.Keys
import PqChain.Shrincs.Game
/-!
  # The key model's parameters can be met

  A structure of parameters whose requirements no value meets would make
  every theorem about it vacuous. `specShaped` shows `Params` is inhabited:
  it is one value of
  `PqChain.Shrincs.Keys.Params`, with the trees the spec and its size tables
  describe: a balanced funding tree of depth 20 (rule LF6), fixed keys of
  depth 1 (appendix A), and per-commitment HTLC trees of depth 7 for the
  128 HTLC outputs the size tables take (rule KY10, resolution 5 of
  appendix B). Its derivations are placeholders, constant seeds and an empty
  hash, chosen only so the value exists. They are not a proposal for the
  derivations the spec leaves open, and with them the named hypotheses
  `SignerSeparates` and `OwnerSeparates` fail, as they should for a
  derivation that ignores its inputs.

  The `#guard`s check the layout facts the module's prose quotes.
-/

namespace PqChain.Shrincs.KeyTests

open BtcLean.Shrincs PqChain.Shrincs.Keys

/-- One value of the parameters, with placeholder derivations. -/
def specShaped : Params where
  fixedSeed _ _ := List.replicate 48 0
  fixedSeed_length _ _ := by simp
  fundingLayout := .balanced 20
  fundingLayout_valid := by decide
  fixedLayout := .balanced 1
  fixedLayout_valid := by decide
  maxHtlcs := 128
  contentHash _ := []
  signerSeed _ _ _ := List.replicate 48 1
  signerSeed_length _ _ _ := by simp
  signerLayout _ := .balanced 7
  signerLayout_valid _ := by decide
  signerLayout_fits _ _ hk := ⟨by decide, by simp only [Layout.last]; omega⟩
  ownerSeed _ _ := List.replicate 48 2
  ownerSeed_length _ _ := by simp
  ownerLayout := .balanced 7
  ownerLayout_valid := by decide
  ownerLayout_fits := ⟨by decide, by decide⟩
  htlcMode := .statefulOnly
  htlcMode_stateful := rfl

/-- KY10's figures: a tree of depth 7 has 128 leaves, and one of depth 8
has 256, enough for two limits of 114. -/
example : (Layout.balanced 7).last + 1 = 128 ∧ 228 ≤ (Layout.balanced 8).last + 1 := by decide

/- One leaf gives no stateful leaf; two leaves give two. -/
#guard (Layout.unbalanced 0).leaf 0 == none
#guard (Layout.balanced 0).leaf 0 == none
#guard (Layout.unbalanced 1).leaf 0 == some (1, 1) && (Layout.unbalanced 1).leaf 1 == some (0, 1)

/- An unbalanced chain of depth `k - 1` has exactly `k` stateful leaves, at
distinct positions, for `k = 3`. -/
#guard ((List.range 3).map (Layout.unbalanced 2).leaf) == [some (1, 1), some (1, 2), some (0, 2)]
#guard (Layout.unbalanced 2).leaf 3 == none

/- The funding signer's counter is the game's leaf index, in a balanced tree
and under `pqsig`'s closing layout. -/
#guard ((List.range 4).map (Layout.balanced 2).leaf) ==
  [some (0, 2), some (1, 2), some (2, 2), some (3, 2)]
#guard ((List.range 4).map (closingLayout 2 2).leaf) ==
  [some (0, 3), some (1, 3), some (2, 3), some (3, 3)]

end PqChain.Shrincs.KeyTests
