package pqscript

import (
	"crypto/sha256"
	"errors"
	"fmt"
)

// This file holds a leaf: its kind, its requirements and the assembly of its
// script from them, as LeanScript's Frag and Tail assemble a leaf.

// The opcodes the channel's leaves use.
const (
	opFalse               = 0x00
	op1                   = 0x51
	opDup                 = 0x76
	opEqual               = 0x87
	opEqualVerify         = 0x88
	opSize                = 0x82
	opSha256              = 0xa8
	opCheckSig            = 0xac
	opCheckSigVerify      = 0xad
	opCheckLockTimeVerify = 0xb1
	opCheckSequenceVerify = 0xb2
)

const (
	// P521KeySize is a P-521 key in a script: the 66-byte x coordinate.
	P521KeySize = 66

	// ShrincsKeySize is a SHRINCS public key.
	ShrincsKeySize = 48

	// maxLock bounds a lock value: below 2^31, a script number of at most
	// four bytes.
	maxLock = 1 << 31
)

// ErrBadLock is returned for a lock value of 2^31 or more.
var ErrBadLock = errors.New("pqscript: lock value out of range")

// LeafKind is the kind of a leaf: an ECC leaf, which checks P-521 signatures
// only, or a PQC leaf, which checks P-521 and SHRINCS signatures by key type
// (rules BL2, BL4 and BL5). The spec's hybrid leaves are PQC leaves.
type LeafKind uint8

const (
	// KindECC is an ECC leaf.
	KindECC LeafKind = 0

	// KindPQC is a PQC leaf, the kind of every hybrid leaf.
	KindPQC LeafKind = 1
)

// LockValue is a relative or absolute lock time as a script number: a
// number below 2^31 (Lean: LockValue). The zero value is 0.
type LockValue struct {
	n uint32
}

// NewLockValue returns n as a lock value, or ErrBadLock if it is 2^31 or
// more.
func NewLockValue(n uint32) (LockValue, error) {
	if n >= maxLock {
		return LockValue{}, fmt.Errorf("%w: %d", ErrBadLock, n)
	}

	return LockValue{n: n}, nil
}

// Uint32 returns the value.
func (l LockValue) Uint32() uint32 {
	return l.n
}

// ReqKind is the kind of one requirement of a leaf.
type ReqKind uint8

const (
	// ReqSig is a signature under Key: `<key> OP_CHECKSIGVERIFY`, or
	// `<key> OP_CHECKSIG` when it is last. The key's length says its
	// scheme: 66 bytes is P-521 and 48 bytes is SHRINCS.
	ReqSig ReqKind = iota

	// ReqHash is a 32-byte SHA-256 preimage of Digest with the size
	// check: `OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <digest>`, then
	// `OP_EQUALVERIFY`, or `OP_EQUAL` when it is last. It is btclean's word
	// sha256 when last and the channel's sha256EqualVerify otherwise.
	ReqHash

	// ReqHashUnsized is a SHA-256 preimage of Digest without the size
	// check: `OP_SHA256 <digest> OP_EQUALVERIFY`. It is never last.
	ReqHashUnsized

	// ReqOlder is the relative lock Lock: `<lock>
	// OP_CHECKSEQUENCEVERIFY`. It is always last.
	ReqOlder

	// ReqAfter is the absolute lock Lock: `<lock>
	// OP_CHECKLOCKTIMEVERIFY`. It is always last.
	ReqAfter

	// ReqSigByHash is a signature under Key, where the script holds only
	// Digest, the SHA-256 of Key: `OP_DUP OP_SHA256 <digest>
	// OP_EQUALVERIFY OP_CHECKSIGVERIFY`. The witness supplies the key above
	// the signature. It is never last.
	ReqSigByHash
)

// Req is one requirement of a leaf, in script order.
type Req struct {
	// Kind is the requirement's kind.
	Kind ReqKind

	// Key is the key of a ReqSig or ReqSigByHash. The script of a
	// ReqSigByHash does not hold it.
	Key []byte

	// Digest is the digest of a ReqHash or ReqHashUnsized, and the SHA-256
	// of Key in a ReqSigByHash.
	Digest [32]byte

	// Lock is the lock of a ReqOlder or ReqAfter.
	Lock LockValue
}

// Leaf is one leaf of a tree: its name in the Lean block, its kind and its
// requirements in script order. A leaf is built only by the tree
// constructors of this package, which keep three invariants: a lock is always
// the last requirement, an unsized hash and a signature by hash never are, and
// the digest of a signature by hash is the SHA-256 of its key.
type Leaf struct {
	// Name is the branch name of the leaf in its Lean merkleroot block.
	Name string

	// Kind is the leaf's kind.
	Kind LeafKind

	// Reqs are the leaf's requirements in script order.
	Reqs []Req
}

// sig is the requirement of a signature under key.
func sig(key []byte) Req {
	return Req{Kind: ReqSig, Key: key}
}

// sigByHash is the requirement of a signature under key, of which the script
// holds only the SHA-256.
func sigByHash(key []byte) Req {
	return Req{Kind: ReqSigByHash, Key: key, Digest: sha256.Sum256(key)}
}

// hash is the requirement of a 32-byte preimage of d, with the size check.
func hash(d [32]byte) Req {
	return Req{Kind: ReqHash, Digest: d}
}

// hashUnsized is the requirement of a preimage of d, without the size
// check.
func hashUnsized(d [32]byte) Req {
	return Req{Kind: ReqHashUnsized, Digest: d}
}

// older is the relative lock l.
func older(l LockValue) Req {
	return Req{Kind: ReqOlder, Lock: l}
}

// after is the absolute lock l.
func after(l LockValue) Req {
	return Req{Kind: ReqAfter, Lock: l}
}

// appendPush appends a direct push of data, which is at most 75 bytes: its
// length as the opcode, then the bytes (Lean: pushToken).
func appendPush(b, data []byte) []byte {
	b = append(b, byte(len(data)))

	return append(b, data...)
}

// scriptNum returns the minimal script number encoding of n: little-endian,
// with a sign byte added when the top bit of the last byte is set (Lean:
// ScriptNum.encode, for a non-negative n).
func scriptNum(n uint32) []byte {
	var out []byte
	for n > 0 {
		out = append(out, byte(n))
		n >>= 8
	}
	if len(out) > 0 && out[len(out)-1]&0x80 != 0 {
		out = append(out, 0)
	}

	return out
}

// appendNum appends the push of a number: OP_0, OP_1 to OP_16, or the push of
// its script number (Lean: pushNum).
func appendNum(b []byte, n uint32) []byte {
	switch {
	case n == 0:
		return append(b, opFalse)

	case n <= 16:
		return append(b, byte(op1-1+n))

	default:
		return appendPush(b, scriptNum(n))
	}
}

// appendSizedHash appends `OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <digest>`.
func appendSizedHash(b []byte, d [32]byte) []byte {
	b = append(b, opSize)
	b = appendPush(b, []byte{0x20})
	b = append(b, opEqualVerify, opSha256)

	return appendPush(b, d[:])
}

// Script returns the leaf's script: each requirement's tokens in order, the
// last in its final form (Lean: Leaf.script).
func (l Leaf) Script() []byte {
	var b []byte
	for i, r := range l.Reqs {
		last := i == len(l.Reqs)-1
		switch r.Kind {
		case ReqSig:
			b = appendPush(b, r.Key)
			if last {
				b = append(b, opCheckSig)
			} else {
				b = append(b, opCheckSigVerify)
			}

		case ReqHash:
			b = appendSizedHash(b, r.Digest)
			if last {
				b = append(b, opEqual)
			} else {
				b = append(b, opEqualVerify)
			}

		case ReqHashUnsized:
			b = append(b, opSha256)
			b = appendPush(b, r.Digest[:])
			b = append(b, opEqualVerify)

		case ReqOlder:
			b = appendNum(b, r.Lock.n)
			b = append(b, opCheckSequenceVerify)

		case ReqAfter:
			b = appendNum(b, r.Lock.n)
			b = append(b, opCheckLockTimeVerify)

		case ReqSigByHash:
			b = append(b, opDup, opSha256)
			b = appendPush(b, r.Digest[:])
			b = append(b, opEqualVerify, opCheckSigVerify)
		}
	}

	return b
}
