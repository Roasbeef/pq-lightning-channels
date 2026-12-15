import PqGoose.Base
import Perennial.Proof.encoding.binary.Base
/-!
  # The `Append` methods of `encoding/binary`'s byte orders

  `pqwire.AppendBigSize` appends a big-endian payload with
  `binary.BigEndian.AppendUint16`, `AppendUint32` and `AppendUint64`, and
  `pqscript.appendCompactSize` a little-endian one with the same methods of
  `binary.LittleEndian`. Perennial translates `encoding/binary` and proves
  its `Put` and `Uint` methods, but not its `Append` methods, so this module
  proves them from their translation. Each one builds a slice literal of the
  value's bytes and appends it, so each specification says the result holds
  the old bytes and then the value's bytes, in the order the method writes
  them.

  Checked claims:

  * `wpBigEndianAppendUint16`, `wpBigEndianAppendUint32`,
    `wpBigEndianAppendUint64`: the method on the global `BigEndian` appends
    the value's bytes, high byte first.
  * `wpLittleEndianAppendUint16`, `wpLittleEndianAppendUint32`,
    `wpLittleEndianAppendUint64`: the method on the global `LittleEndian`
    appends the value's bytes, low byte first.

  Each takes `isPkgInit pkg_id.encoding.binary`, the precondition of
  Perennial's own specifications of the package's methods on its globals.
-/

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions]

-- Keep slice literals folded so that `wp_slice_literal` applies.
attribute [-instance] go.SliceSemantics.composite_literal_slice

set_option hygiene false in
/-- The body of every `Append` method: build the literal, append it, and
return the result. -/
macro "append_body" : tactic => `(tactic| (
  wp_start as ⟨Hs, Hcap⟩
  wp_auto
  wp_apply wp_slice_literal (V := w8) _
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_auto
  wp_apply (wp_slice_append (V := w8) (t := go.byte) s bs _ _ (DFrac.own 1))
    $$ [Hs Hcap Hlit] as %s' ⟨Hs', Hcap', -⟩
  · iframe
  try wp_auto
  iapply HΦ
  iframe))

set_option hygiene false in
/-- A method on the global `BigEndian`: read the package's initialised state,
which holds the global, load it and call the value method. -/
macro "be_body" spec:term : tactic => `(tactic| (
  wp_start as ⟨Hs, Hcap⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hinit := encoding.binary.isInit_access $$ Hpkg
  icases Hinit with ⟨-, #Hg, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hg
  wp_auto
  wp_apply ($spec) $$ [Hs Hcap] as %s' Hs'
  · iframe
  iapply HΦ $$ Hs'))

set_option hygiene false in
/-- A method on the global `LittleEndian`, as `be_body`. -/
macro "le_body" spec:term : tactic => `(tactic| (
  wp_start as ⟨Hs, Hcap⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hinit := encoding.binary.isInit_access $$ Hpkg
  icases Hinit with ⟨#Hg, -, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hg
  wp_auto
  wp_apply ($spec) $$ [Hs Hcap] as %s' Hs'
  · iframe
  iapply HΦ $$ Hs'))

/-- `bigEndian.AppendUint16`, the value method. -/
theorem wp_bigEndian_AppendUint16 (be : encoding.binary.bigEndian) (s : GoSlice) (bs : List w8)
    (v : w16) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val (be @!! encoding.binary.bigEndian.ty @!! go!"AppendUint16")) (Val #s)) (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  append_body

/-- `bigEndian.AppendUint32`, the value method. -/
theorem wp_bigEndian_AppendUint32 (be : encoding.binary.bigEndian) (s : GoSlice) (bs : List w8)
    (v : w32) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val (be @!! encoding.binary.bigEndian.ty @!! go!"AppendUint32")) (Val #s)) (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 16)),
          W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  append_body

/-- `bigEndian.AppendUint64`, the value method. -/
theorem wp_bigEndian_AppendUint64 (be : encoding.binary.bigEndian) (s : GoSlice) (bs : List w8)
    (v : w64) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val (be @!! encoding.binary.bigEndian.ty @!! go!"AppendUint64")) (Val #s)) (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z (v >>> W64 56)), W8 (uint.Z (v >>> W64 48)),
          W8 (uint.Z (v >>> W64 40)), W8 (uint.Z (v >>> W64 32)),
          W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 16)),
          W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  append_body

/-- `littleEndian.AppendUint16`, the value method. -/
theorem wp_littleEndian_AppendUint16 (le : encoding.binary.littleEndian) (s : GoSlice)
    (bs : List w8) (v : w16) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val (le @!! encoding.binary.littleEndian.ty @!! go!"AppendUint16")) (Val #s))
        (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8))]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  append_body

/-- `littleEndian.AppendUint32`, the value method. -/
theorem wp_littleEndian_AppendUint32 (le : encoding.binary.littleEndian) (s : GoSlice)
    (bs : List w8) (v : w32) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val (le @!! encoding.binary.littleEndian.ty @!! go!"AppendUint32")) (Val #s))
        (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8)),
          W8 (uint.Z (v >>> W64 16)), W8 (uint.Z (v >>> W64 24))]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  append_body

/-- `littleEndian.AppendUint64`, the value method. -/
theorem wp_littleEndian_AppendUint64 (le : encoding.binary.littleEndian) (s : GoSlice)
    (bs : List w8) (v : w64) :
    {{ (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val (le @!! encoding.binary.littleEndian.ty @!! go!"AppendUint64")) (Val #s))
        (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8)),
          W8 (uint.Z (v >>> W64 16)), W8 (uint.Z (v >>> W64 24)),
          W8 (uint.Z (v >>> W64 32)), W8 (uint.Z (v >>> W64 40)),
          W8 (uint.Z (v >>> W64 48)), W8 (uint.Z (v >>> W64 56))]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  append_body

/-- `binary.BigEndian.AppendUint16`. -/
theorem wpBigEndianAppendUint16 (s : GoSlice) (bs : List w8) (v : w16) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val ((globalAddr encoding.binary.BigEndian) @!!
        go.GoType.PointerType encoding.binary.bigEndian.ty @!! go!"AppendUint16")) (Val #s)) (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  be_body (wp_bigEndian_AppendUint16 _ s bs v)

/-- `binary.BigEndian.AppendUint32`. -/
theorem wpBigEndianAppendUint32 (s : GoSlice) (bs : List w8) (v : w32) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val ((globalAddr encoding.binary.BigEndian) @!!
        go.GoType.PointerType encoding.binary.bigEndian.ty @!! go!"AppendUint32")) (Val #s)) (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 16)),
          W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  be_body (wp_bigEndian_AppendUint32 _ s bs v)

/-- `binary.BigEndian.AppendUint64`. -/
theorem wpBigEndianAppendUint64 (s : GoSlice) (bs : List w8) (v : w64) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val ((globalAddr encoding.binary.BigEndian) @!!
        go.GoType.PointerType encoding.binary.bigEndian.ty @!! go!"AppendUint64")) (Val #s)) (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z (v >>> W64 56)), W8 (uint.Z (v >>> W64 48)),
          W8 (uint.Z (v >>> W64 40)), W8 (uint.Z (v >>> W64 32)),
          W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 16)),
          W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  be_body (wp_bigEndian_AppendUint64 _ s bs v)

/-- `binary.LittleEndian.AppendUint16`. -/
theorem wpLittleEndianAppendUint16 (s : GoSlice) (bs : List w8) (v : w16) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val ((globalAddr encoding.binary.LittleEndian) @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"AppendUint16")) (Val #s))
        (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8))]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  le_body (wp_littleEndian_AppendUint16 _ s bs v)

/-- `binary.LittleEndian.AppendUint32`. -/
theorem wpLittleEndianAppendUint32 (s : GoSlice) (bs : List w8) (v : w32) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val ((globalAddr encoding.binary.LittleEndian) @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"AppendUint32")) (Val #s))
        (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8)),
          W8 (uint.Z (v >>> W64 16)), W8 (uint.Z (v >>> W64 24))]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  le_body (wp_littleEndian_AppendUint32 _ s bs v)

/-- `binary.LittleEndian.AppendUint64`. -/
theorem wpLittleEndianAppendUint64 (s : GoSlice) (bs : List w8) (v : w64) :
    {{ (isPkgInit pkg_id.encoding.binary ∗ s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) }}
      (App (App (Val ((globalAddr encoding.binary.LittleEndian) @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"AppendUint64")) (Val #s))
        (Val #v))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (bs ++ [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8)),
          W8 (uint.Z (v >>> W64 16)), W8 (uint.Z (v >>> W64 24)),
          W8 (uint.Z (v >>> W64 32)), W8 (uint.Z (v >>> W64 40)),
          W8 (uint.Z (v >>> W64 48)), W8 (uint.Z (v >>> W64 56))]) ∗
        ownSliceCap w8 s' (DFrac.own 1) }} := by
  le_body (wp_littleEndian_AppendUint64 _ s bs v)

end

end PqGoose
end Perennial
