package pqtx

import (
	"crypto/sha256"
	"encoding/binary"
	"errors"
)

const (
	// SigHashDefault is SIGHASH_DEFAULT: the signature item carries no
	// hash type byte for a P-521 key.
	SigHashDefault uint8 = 0x00

	// SigHashSingleAnyoneCanPay is SIGHASH_SINGLE|SIGHASH_ANYONECANPAY,
	// the hash type of the remote node's second-level signatures (HT6) and
	// of the owner's PTLC-claim signature (PT13).
	SigHashSingleAnyoneCanPay uint8 = 0x83

	// codeSeparatorNone is the code separator position of BIP 342 when no
	// OP_CODESEPARATOR has run.
	codeSeparatorNone uint32 = 0xffffffff
)

// ErrSigHash is returned where BIP 341 defines no signature message: an
// invalid hash type, a spent-output list whose length is not the number of
// inputs, or SIGHASH_SINGLE at an index with no output.
var ErrSigHash = errors.New("pqtx: signature message undefined")

// taggedHash is BIP 340's tagged hash. It hashes one concatenation with
// sha256.Sum256 rather than streaming through sha256.New, so that its
// translation into Lean names no hash.Hash interface, which the Goose
// snapshot cannot resolve.
func taggedHash(tag string, msg []byte) [32]byte {
	t := sha256.Sum256([]byte(tag))
	buf := make([]byte, 0, 64+len(msg))
	buf = append(buf, t[:]...)
	buf = append(buf, t[:]...)
	buf = append(buf, msg...)

	return sha256.Sum256(buf)
}

// validHashType reports whether BIP 341 accepts a hash type.
func validHashType(ht uint8) bool {
	return ht <= 0x03 || (ht >= 0x81 && ht <= 0x83)
}

// SigHash returns the BIP 341 signature hash of input index of tx, which
// spends the outputs spent (one per input, in input order), under hashType,
// with no annex and with BIP 342's extension for a leaf: its TapLeaf hash,
// key version 0 and no code separator. It is the TapSighash tagged hash of
// btclean's Sighash.Taproot.preimage with that extension, which is what
// btclean's sigMessage computes for the base layer's signature check (BL5).
func SigHash(tx *Tx, spent []TxOut, index int, hashType uint8,
	leafHash [32]byte) ([32]byte, error) {

	outType := hashType & 0x03
	anyoneCanPay := hashType&0x80 != 0
	single := outType == 0x03
	none := outType == 0x02

	switch {
	case !validHashType(hashType):
		return [32]byte{}, ErrSigHash
	case len(spent) != len(tx.Inputs):
		return [32]byte{}, ErrSigHash
	case index < 0 || index >= len(tx.Inputs):
		return [32]byte{}, ErrSigHash
	case single && index >= len(tx.Outputs):
		return [32]byte{}, ErrSigHash
	}

	msg := []byte{0x00, hashType}
	msg = binary.LittleEndian.AppendUint32(msg, tx.Version)
	msg = binary.LittleEndian.AppendUint32(msg, tx.LockTime)

	if !anyoneCanPay {
		var prevouts, amounts, scripts, sequences []byte
		for i, in := range tx.Inputs {
			prevouts = appendOutPoint(prevouts, in.PrevOut)
			amounts = binary.LittleEndian.AppendUint64(amounts,
				spent[i].Value)
			scripts = appendVarBytes(scripts, spent[i].Script)
			sequences = binary.LittleEndian.AppendUint32(sequences,
				in.Sequence)
		}
		for _, part := range [][]byte{prevouts, amounts, scripts, sequences} {
			h := sha256.Sum256(part)
			msg = append(msg, h[:]...)
		}
	}

	if !none && !single {
		var outs []byte
		for _, o := range tx.Outputs {
			outs = appendTxOut(outs, o)
		}
		h := sha256.Sum256(outs)
		msg = append(msg, h[:]...)
	}

	// The spend type: the extension flag 1, times two, and no annex.
	msg = append(msg, 0x02)

	if anyoneCanPay {
		in := tx.Inputs[index]
		msg = appendOutPoint(msg, in.PrevOut)
		msg = appendTxOut(msg, spent[index])
		msg = binary.LittleEndian.AppendUint32(msg, in.Sequence)
	} else {
		msg = binary.LittleEndian.AppendUint32(msg, uint32(index))
	}

	if single {
		h := sha256.Sum256(appendTxOut(nil, tx.Outputs[index]))
		msg = append(msg, h[:]...)
	}

	msg = append(msg, leafHash[:]...)
	msg = append(msg, 0x00)
	msg = binary.LittleEndian.AppendUint32(msg, codeSeparatorNone)

	return taggedHash("TapSighash", msg), nil
}
