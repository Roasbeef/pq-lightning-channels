package pqtx

import (
	"crypto/sha256"
	"encoding/binary"
	"errors"
)

var (
	// ErrNoInputs is returned for a transaction with no inputs, which
	// btclean's assembler refuses (Tx.legacy?).
	ErrNoInputs = errors.New("pqtx: transaction has no inputs")

	// ErrNoWitness is returned when no input carries witness data: the
	// assembler builds only the SegWit serialization.
	ErrNoWitness = errors.New("pqtx: no input has witness data")
)

// OutPoint names an output of an earlier transaction. The txid is in the
// byte order the serialization uses, which is the order of the hash.
type OutPoint struct {
	// Txid is the transaction id.
	Txid [32]byte

	// Vout is the output index.
	Vout uint32
}

// TxOut is a transaction output.
type TxOut struct {
	// Value is the amount in satoshis.
	Value uint64

	// Script is the output script.
	Script []byte
}

// TxIn is a transaction input. Every input this package builds has an
// empty scriptSig, so the type has no field for one.
type TxIn struct {
	// PrevOut is the output spent.
	PrevOut OutPoint

	// Sequence is the input's sequence.
	Sequence uint32

	// Witness is the input's witness stack, bottom first.
	Witness [][]byte
}

// Tx is a transaction.
type Tx struct {
	// Version is the transaction version.
	Version uint32

	// Inputs are the inputs.
	Inputs []TxIn

	// Outputs are the outputs.
	Outputs []TxOut

	// LockTime is the lock time.
	LockTime uint32
}

// appendCompactSize appends Bitcoin's CompactSize encoding of n.
func appendCompactSize(b []byte, n uint64) []byte {
	switch {
	case n < 0xfd:
		return append(b, byte(n))
	case n <= 0xffff:
		return binary.LittleEndian.AppendUint16(append(b, 0xfd), uint16(n))
	case n <= 0xffffffff:
		return binary.LittleEndian.AppendUint32(append(b, 0xfe), uint32(n))
	default:
		return binary.LittleEndian.AppendUint64(append(b, 0xff), n)
	}
}

// appendVarBytes appends a CompactSize length and the bytes.
func appendVarBytes(b, data []byte) []byte {
	return append(appendCompactSize(b, uint64(len(data))), data...)
}

// appendOutPoint appends the 36-byte serialization of an outpoint.
func appendOutPoint(b []byte, p OutPoint) []byte {
	b = append(b, p.Txid[:]...)
	return binary.LittleEndian.AppendUint32(b, p.Vout)
}

// appendTxOut appends the serialization of an output.
func appendTxOut(b []byte, o TxOut) []byte {
	b = binary.LittleEndian.AppendUint64(b, o.Value)
	return appendVarBytes(b, o.Script)
}

// appendBody appends the inputs and outputs, without the version, the
// witnesses or the lock time.
func (t *Tx) appendBody(b []byte) []byte {
	b = appendCompactSize(b, uint64(len(t.Inputs)))
	for _, in := range t.Inputs {
		b = appendOutPoint(b, in.PrevOut)
		b = appendVarBytes(b, nil)
		b = binary.LittleEndian.AppendUint32(b, in.Sequence)
	}
	b = appendCompactSize(b, uint64(len(t.Outputs)))
	for _, o := range t.Outputs {
		b = appendTxOut(b, o)
	}

	return b
}

// SerializeNoWitness returns the serialization without witnesses, the
// bytes the txid commits to.
func (t *Tx) SerializeNoWitness() []byte {
	b := binary.LittleEndian.AppendUint32(nil, t.Version)
	b = t.appendBody(b)
	return binary.LittleEndian.AppendUint32(b, t.LockTime)
}

// Serialize returns the BIP 144 serialization, with the marker, the flag
// and every input's witness.
func (t *Tx) Serialize() []byte {
	b := binary.LittleEndian.AppendUint32(nil, t.Version)
	b = append(b, 0x00, 0x01)
	b = t.appendBody(b)
	for _, in := range t.Inputs {
		b = appendCompactSize(b, uint64(len(in.Witness)))
		for _, item := range in.Witness {
			b = appendVarBytes(b, item)
		}
	}

	return binary.LittleEndian.AppendUint32(b, t.LockTime)
}

// TxID returns the double SHA-256 of the serialization without witnesses.
func (t *Tx) TxID() [32]byte {
	first := sha256.Sum256(t.SerializeNoWitness())
	return sha256.Sum256(first[:])
}

// Weight returns the BIP 141 weight: three times the size without
// witnesses plus the full size.
func (t *Tx) Weight() int {
	return 3*len(t.SerializeNoWitness()) + len(t.Serialize())
}

// VSize returns the virtual size: the weight divided by four, rounded up.
func (t *Tx) VSize() int {
	return (t.Weight() + 3) / 4
}
