import PqGoose.Tx.CodecPure
import BtcLean.Script.Sighash.Taproot
/-!
  # btclean's BIP 341 signature message, laid out as pqtx writes it

  Pure lemmas for `Tx/SigHash.lean`. `sigHashPreimage` is btclean's
  `preimage` with no annex and the BIP 342 extension of a leaf, taking a
  Go `int` index, which is `none` when negative. The lemmas give each case
  in which it is `none`, its bytes otherwise, and those bytes regrouped in
  the order `SigHash` appends them (`preimage_layout`), with a length
  bound (`layout_length`).
-/

namespace Perennial
namespace PqGoose

open BtcLean BtcLean.Serialize BtcLean.Script.Sighash BtcLean.Script.Sighash.Taproot

/-- btclean's `isValidHashType` as the range test `validHashType` makes. -/
theorem isValidHashType_ofBitVec (ht : BitVec 8) :
    isValidHashType (UInt8.ofBitVec ht) =
      (decide (ht.toNat ≤ 3) || (decide (129 ≤ ht.toNat) && decide (ht.toNat ≤ 131))) := by
  revert ht; decide

/-- `SIGHASH_ANYONECANPAY` is the bit Go tests with `hashType&0x80`. -/
theorem anyoneCanPay_ofBitVec (ht : BitVec 8) :
    anyoneCanPay (UInt8.ofBitVec ht) = !decide (ht &&& W8 128 = W8 0) := by
  revert ht; decide

/-- `SIGHASH_NONE` is the output type Go tests with `hashType&0x03 == 0x02`. -/
theorem isNone_ofBitVec (ht : BitVec 8) :
    isNone (UInt8.ofBitVec ht) = decide (ht &&& W8 3 = W8 2) := by
  revert ht; decide

/-- `SIGHASH_SINGLE` is the output type Go tests with `hashType&0x03 == 0x03`. -/
theorem isSingle_ofBitVec (ht : BitVec 8) :
    isSingle (UInt8.ofBitVec ht) = decide (ht &&& W8 3 = W8 3) := by
  revert ht; decide

/-- The BIP 342 extension `SigHash` signs: the leaf hash, key version 0
and no code separator. -/
def leafExt (leaf : Hash256) : ScriptPathExtension := { tapleafHash := leaf }

/-- The bytes `SigHash` hashes, by btclean: `preimage` with no annex and the
leaf's extension, and none for a negative index. -/
def sigHashPreimage (tx : Tx) (spent : List TxOut) (index : Int) (ht : UInt8)
    (leaf : Hash256) : Option (List UInt8) :=
  if 0 ≤ index then preimage tx index.toNat spent ht none (some (leafExt leaf)) else none

/-- An invalid hash type has no preimage. -/
theorem sigHashPreimage_invalid {tx : Tx} {spent : List TxOut} {index : Int} {ht : UInt8}
    (leaf : Hash256) (h : isValidHashType ht = false) :
    sigHashPreimage tx spent index ht leaf = none := by
  unfold sigHashPreimage
  split
  · simp [preimage, sigMsg, MessageDefined, h]
  · rfl

/-- A spent-output list of the wrong length has no preimage. -/
theorem sigHashPreimage_length {tx : Tx} {spent : List TxOut} {index : Int} {ht : UInt8}
    (leaf : Hash256) (h : spent.length ≠ tx.body.inputs.val.length) :
    sigHashPreimage tx spent index ht leaf = none := by
  unfold sigHashPreimage
  split
  · simp [preimage, sigMsg, MessageDefined, h]
  · rfl

/-- An index out of the inputs' range has no preimage. -/
theorem sigHashPreimage_index {tx : Tx} {spent : List TxOut} {index : Int} {ht : UInt8}
    (leaf : Hash256) (h : index < 0 ∨ (tx.body.inputs.val.length : Int) ≤ index) :
    sigHashPreimage tx spent index ht leaf = none := by
  unfold sigHashPreimage
  split
  · have hle : tx.body.inputs.val.length ≤ index.toNat := by omega
    have hnone : (inputCommitments tx.body)[index.toNat]? = none := by
      simp [inputCommitments_getElem?, List.getElem?_eq_none hle]
    simp only [preimage, sigMsg, hnone]
    split <;> simp
  · rfl

/-- `SIGHASH_SINGLE` with no output at the index has no preimage. -/
theorem sigHashPreimage_single {tx : Tx} {spent : List TxOut} {index : Int} {ht : UInt8}
    (leaf : Hash256) (hs : isSingle ht = true)
    (h : (tx.body.outputs.val.length : Int) ≤ index) :
    sigHashPreimage tx spent index ht leaf = none := by
  unfold sigHashPreimage
  split
  · have hle : tx.body.outputs.val.length ≤ index.toNat := by omega
    simp only [preimage, sigMsg]
    rw [ite_eq_right]
    · rfl
    · intro hd; have := hd.2.2 hs; omega
  · rfl

/-- When every check passes, the bytes are the epoch byte, the hash type,
btclean's `sigMsgFields` for the input at the index with extension flag 1,
and the leaf's extension. -/
theorem sigHashPreimage_some {tx : Tx} {spent : List TxOut} {n : Nat} {ht : UInt8}
    (leaf : Hash256) (hv : isValidHashType ht = true)
    (hl : spent.length = tx.body.inputs.val.length) (hi : n < tx.body.inputs.val.length)
    (hs : isSingle ht = true → n < tx.body.outputs.val.length) :
    sigHashPreimage tx spent (n : Int) ht leaf =
      some (0x00 :: (ht :: sigMsgFields tx.body spent n
        (tx.body.inputs.val[n].prevout, tx.body.inputs.val[n].sequence) (spent[n]'(by omega))
        ht none 1 ++ (leafExt leaf).encode)) := by
  have hd : MessageDefined tx.body spent n ht := ⟨hv, hl, hs⟩
  have hin : (inputCommitments tx.body)[n]? =
      some (tx.body.inputs.val[n].prevout, tx.body.inputs.val[n].sequence) := by
    simp [inputCommitments_getElem?, List.getElem?_eq_getElem hi]
  have hsp : spent[n]? = some (spent[n]'(by omega)) := List.getElem?_eq_getElem _
  simp [sigHashPreimage, preimage, sigMsg_eq_some _ _ hd hin hsp]

/-- The four input hashes, present unless `SIGHASH_ANYONECANPAY`. -/
def acpFields (body : TxBody) (spent : List TxOut) (ht : UInt8) : List UInt8 :=
  if anyoneCanPay ht then []
  else shaPrevouts (inputCommitments body) ++ shaAmounts spent ++ shaScriptPubKeys spent ++
    shaSequences (inputCommitments body)

/-- The hash of every output, absent under `SIGHASH_NONE` and
`SIGHASH_SINGLE`. -/
def outFields (body : TxBody) (ht : UInt8) : List UInt8 :=
  if isNone ht || isSingle ht then [] else shaOutputs body.outputs.val

/-- The signed input: its outpoint, spent output and sequence under
`SIGHASH_ANYONECANPAY`, otherwise its index. -/
def inFields (n : Nat) (input : OutPoint × UInt32) (spentOutput : TxOut) (ht : UInt8) :
    List UInt8 :=
  if anyoneCanPay ht then
    Codec.encode input.1 ++ Codec.encode spentOutput.value ++
      Codec.encode spentOutput.scriptPubKey ++ Codec.encode input.2
  else Codec.encode (UInt32.ofNat n)

/-- The hash of the output at the signed index, under `SIGHASH_SINGLE`. -/
def singleFields (body : TxBody) (n : Nat) (ht : UInt8) : List UInt8 :=
  if isSingle ht then shaSingleOutput body.outputs.val n else []

/-- btclean's preimage with no annex and a leaf's extension, laid out in the
order `SigHash` appends it. -/
theorem preimage_layout (body : TxBody) (spent : List TxOut) (n : Nat)
    (input : OutPoint × UInt32) (spentOutput : TxOut) (ht : UInt8) (leaf : Hash256) :
    0x00 :: (ht :: sigMsgFields body spent n input spentOutput ht none 1 ++ (leafExt leaf).encode) =
      [0x00, ht] ++ Codec.encode body.version ++ Codec.encode body.lockTime ++
        acpFields body spent ht ++ outFields body ht ++ [0x02] ++
        inFields n input spentOutput ht ++ singleFields body n ht ++ leaf.1 ++ [0x00] ++
        Codec.encode (0xffffffff : UInt32) := by
  have h2 : (1 : UInt8) * 2 + (if (none : Option (List UInt8)).isSome then 1 else 0) = 2 := by
    decide
  simp only [sigMsgFields, h2, acpFields, outFields, inFields, singleFields, leafExt,
    ScriptPathExtension.encode, Hash256.bytes]
  simp [List.append_assoc]

/-- The four hashes `SigHash` computes in its loop over the parts are
btclean's `sha_prevouts`, `sha_amounts`, `sha_scriptpubkeys` and
`sha_sequences`. -/
theorem inputHashes (body : TxBody) (spent : List TxOut) :
    Sha256.sha256 (body.inputs.val.flatMap fun x => Codec.encode x.prevout) ++
      (Sha256.sha256 (spent.flatMap fun o => Codec.encode o.value) ++
      (Sha256.sha256 (spent.flatMap fun o => Codec.encode o.scriptPubKey) ++
      Sha256.sha256 (body.inputs.val.flatMap fun x => Codec.encode x.sequence))) =
      shaPrevouts (inputCommitments body) ++ shaAmounts spent ++ shaScriptPubKeys spent ++
        shaSequences (inputCommitments body) := by
  simp [shaPrevouts, shaAmounts, shaScriptPubKeys, shaSequences, inputCommitments,
    encodeElems_eq, List.flatMap_map, List.append_assoc, Function.comp_def]

/-- The bytes `SigHash` hashes are at most 400 bytes longer than the spent
output's script. -/
theorem layout_length (body : TxBody) (spent : List TxOut) (n : Nat)
    (input : OutPoint × UInt32) (spentOutput : TxOut) (ht : UInt8) (leaf : Hash256) :
    ([0x00, ht] ++ Codec.encode body.version ++ Codec.encode body.lockTime ++
        acpFields body spent ht ++ outFields body ht ++ [0x02] ++
        inFields n input spentOutput ht ++ singleFields body n ht ++ leaf.1 ++ [0x00] ++
        Codec.encode (0xffffffff : UInt32)).length ≤
      400 + spentOutput.scriptPubKey.code.1.length := by
  have e4 : ∀ v : UInt32, (Codec.encode v).length = 4 := fun v => by
    simp [Codec.encode, encodeBitVecLE_length]
  have e8 : ∀ v : UInt64, (Codec.encode v).length = 8 := fun v => by
    simp [Codec.encode, encodeBitVecLE_length]
  have eo : ∀ o : OutPoint, (Codec.encode o).length = 36 := fun o => by
    rw [encode_outPoint]; simp [o.txid.2, e4]
  have es : (Codec.encode spentOutput.scriptPubKey).length ≤
      9 + spentOutput.scriptPubKey.code.1.length := by
    rw [encode_script]
    have := CompactSize.encode_length_le (UInt64.ofNat spentOutput.scriptPubKey.code.1.length)
    simp; omega
  have h1 : (acpFields body spent ht).length ≤ 128 := by
    unfold acpFields; split <;>
      simp [shaPrevouts, shaAmounts, shaScriptPubKeys, shaSequences, Sha256.sha256_length]
  have h2 : (outFields body ht).length ≤ 32 := by
    unfold outFields; split <;> simp [shaOutputs, Sha256.sha256_length]
  have h3 : (inFields n input spentOutput ht).length ≤
      57 + spentOutput.scriptPubKey.code.1.length := by
    unfold inFields; split <;> simp [e4, e8, eo] <;> omega
  have h4 : (singleFields body n ht).length ≤ 32 := by
    unfold singleFields shaSingleOutput; split
    · split <;> simp [Sha256.sha256_length]
    · simp
  simp only [List.length_append, List.length_cons, List.length_nil, e4, leaf.2]
  omega

end PqGoose
end Perennial
