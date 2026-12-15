import PqGoose.Base
import BtcLean.Transaction.Txid
/-!
  # btclean's transaction codecs, field by field

  btclean derives each transaction codec by transport and products. These
  lemmas unfold the ones pqtx's serializers write, so the Go proofs can
  compare byte lists: little-endian integers, a length-prefixed script, an
  outpoint, an output, an input, a counted list and a body.
-/

namespace Perennial
namespace PqGoose

open BtcLean BtcLean.Serialize

/-- A `UInt32` field is its four little-endian bytes, as
`binary.LittleEndian.AppendUint32` writes them. -/
theorem encode_u32 (v : w32) :
    ofU8 (Codec.encode (UInt32.ofBitVec v)) =
      [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8)), W8 (uint.Z (v >>> W64 16)),
        W8 (uint.Z (v >>> W64 24))] := by
  show ofU8 (encodeBitVecLE 4 v) = _
  simp only [encodeBitVecLE, ofU8, List.map_cons, List.map_nil]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    try omega

/-- A `UInt64` field is its eight little-endian bytes, as
`binary.LittleEndian.AppendUint64` writes them. -/
theorem encode_u64 (v : w64) :
    ofU8 (Codec.encode (UInt64.ofBitVec v)) =
      [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8)), W8 (uint.Z (v >>> W64 16)),
        W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 32)), W8 (uint.Z (v >>> W64 40)),
        W8 (uint.Z (v >>> W64 48)), W8 (uint.Z (v >>> W64 56))] := by
  show ofU8 (encodeBitVecLE 8 v) = _
  simp only [encodeBitVecLE, ofU8, List.map_cons, List.map_nil]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_
    (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))))))) <;>
  · apply BitVec.eq_of_toNat_eq
    simp [uint.Z, W8, W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    try omega

/-- btclean's `encodeElems` is a `flatMap` of the element encoder. -/
theorem encodeElems_eq {α : Type} [Codec α] (l : List α) :
    encodeElems l = l.flatMap Codec.encode := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [encodeElems, ih]

/-- A counted list is its CompactSize length, then its elements. -/
theorem encode_countedList {α : Type} [Codec α] (cl : CountedList α) :
    Codec.encode cl = CompactSize.encode (UInt64.ofNat cl.1.length) ++ cl.1.flatMap Codec.encode := by
  show encodeCountedList cl = _
  rw [encodeCountedList, encodeElems_eq]

/-- A script is its CompactSize length, then its bytes. -/
theorem encode_script (sc : BtcLean.Script) :
    Codec.encode sc = CompactSize.encode (UInt64.ofNat sc.code.1.length) ++ sc.code.1 := by
  show Codec.encode sc.code = _
  rw [encode_countedList]
  congr 1
  induction sc.code.1 with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, ih]; rfl

/-- An outpoint is its 32 txid bytes, then its index. -/
theorem encode_outPoint (o : OutPoint) :
    Codec.encode o = o.txid.1 ++ Codec.encode o.vout := rfl

/-- An output is its value, then its script. -/
theorem encode_txOut (o : TxOut) :
    Codec.encode o = Codec.encode o.value ++ Codec.encode o.scriptPubKey := rfl

/-- An input is its outpoint, its `scriptSig` and its sequence. -/
theorem encode_txIn (i : TxIn) :
    Codec.encode i = Codec.encode i.prevout ++ (Codec.encode i.scriptSig ++ Codec.encode i.sequence) :=
  rfl

/-- A body is its version, its input and output vectors, and its lock
time. -/
theorem encode_body (b : TxBody) :
    Codec.encode b = Codec.encode b.version ++ (Codec.encode b.inputs ++
      (Codec.encode b.outputs ++ Codec.encode b.lockTime)) := rfl

/-- The bytes of an input with an empty `scriptSig`, the only kind pqtx
writes, as pqtx's serializer appends them. -/
theorem encode_txIn_empty (i : TxIn) (h : i.scriptSig.code.1 = []) :
    ofU8 (Codec.encode i) = ofU8 (Codec.encode i.prevout) ++
      (ofU8 (CompactSize.encode (UInt64.ofNat ([] : List w8).length) ++ toU8 [])) ++
      [W8 (uint.Z i.sequence.toBitVec), W8 (uint.Z (i.sequence.toBitVec >>> W64 8)),
        W8 (uint.Z (i.sequence.toBitVec >>> W64 16)), W8 (uint.Z (i.sequence.toBitVec >>> W64 24))] := by
  rw [encode_txIn, encode_script, h, ← encode_u32]
  simp [ofU8_append, toU8]

/-- One more element's bytes on a prefix of a list, for any byte map. -/
theorem flatMap_take_succ_of {α : Type} (f : α → List UInt8) (l : List α) (k : Nat)
    (hk : k < l.length) :
    ofU8 ((l.take (k + 1)).flatMap f) = ofU8 ((l.take k).flatMap f) ++ ofU8 (f l[k]) := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append, ofU8_append]
  simp

/-- One more element's bytes on a prefix of a list. -/
theorem flatMap_take_succ {α : Type} [Codec α] (l : List α) (k : Nat) (hk : k < l.length) :
    ofU8 ((l.take (k + 1)).flatMap Codec.encode) =
      ofU8 ((l.take k).flatMap Codec.encode) ++ ofU8 (Codec.encode l[k]) := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append, ofU8_append]
  simp

/-- A SegWit transaction's bytes: version, marker and flag, the body's input
and output vectors, every input's witness stack, and the lock time. -/
theorem encode_segwit (v : UInt32) (ins : CountedList SegwitInput) (outs : CountedList TxOut)
    (lt : UInt32) (h : ∃ input, input ∈ ins.val ∧ input.witness.NonEmpty) :
    Codec.encode (Tx.segwit v ins outs lt h) =
      Codec.encode v ++ 0x00 :: 0x01 :: (Codec.encode (Tx.segwit v ins outs lt h).body.inputs ++
        Codec.encode outs ++ (segwitWitnesses ins).flatMap Codec.encode ++ Codec.encode lt) := by
  show encodeTx _ = _
  simp only [encodeTx, encodeSegwitBody, encodeElems_eq]
  rfl

/-- The bytes of one witness item: its length, then its bytes. -/
def itemBytes (it : CountedList UInt8) : List UInt8 :=
  CompactSize.encode (UInt64.ofNat it.1.length) ++ it.1

/-- A witness stack's bytes: the item count, then each item with its
length. -/
theorem encode_witness (w : WitnessStack) :
    Codec.encode w = CompactSize.encode (UInt64.ofNat w.1.length) ++ w.1.flatMap itemBytes := by
  rw [encode_countedList]
  congr 1
  apply List.flatMap_congr
  intro it _
  rw [encode_countedList, itemBytes]
  congr 1
  induction it.1 with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, ih]; rfl

end PqGoose
end Perennial
