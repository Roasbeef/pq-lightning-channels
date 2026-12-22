package pqtx

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"

	"github.com/roasbeef/pq-lightning-channels/pqscript"
)

var (
	// ErrNoLeaf is returned for a leaf index outside a tree.
	ErrNoLeaf = errors.New("pqtx: no such leaf")

	// ErrUnsatisfied is returned when the material cannot satisfy a leaf:
	// a signature the signer will not make, a preimage it does not hold,
	// or a lock the transaction does not meet.
	ErrUnsatisfied = errors.New("pqtx: leaf not satisfied")
)

// Signer makes the signatures of a spend. It is the Lean package's
// Keyring: one signing oracle per scheme and the hash type for each key.
// The proofs take it to be deterministic: one key and hash give one
// signature.
type Signer interface {
	// SignP521 returns the 132-byte P-521 signature of key on a signature
	// hash, or false if it will not sign.
	SignP521(key []byte, sigHash [32]byte) ([]byte, bool)

	// SignShrincs returns the SHRINCS signature of key on a signature
	// hash, or false if it will not sign.
	SignShrincs(key []byte, sigHash [32]byte) ([]byte, bool)

	// HashType returns the hash type of the signature for key. Zero is
	// SIGHASH_DEFAULT.
	HashType(key []byte) uint8
}

// Material is what a spend is signed with: a signer and the secrets the
// spender holds, payment preimages and per-commitment secrets alike.
type Material struct {
	// Signer makes the signatures.
	Signer Signer

	// Preimages are the secrets, tried in order.
	Preimages [][]byte
}

// SpendContext is a spend of one input: the outputs every input spends, in
// input order, the input's index and the transaction without witnesses.
type SpendContext struct {
	// Spent are the outputs spent, one per input.
	Spent []TxOut

	// Index is the input's index.
	Index int

	// Tx is the transaction. Its witnesses play no part.
	Tx *Tx
}

// sigItem returns the witness item for a key in a leaf: the signer's
// signature on the leaf's signature hash under the key's hash type, as the
// base layer's check reads it. A P-521 signature carries a hash type byte
// only when the hash type is not SIGHASH_DEFAULT; a SHRINCS signature
// always does (btclean's Keyring.item and sigItem).
func sigItem(r pqscript.Rule, ctx SpendContext, leaf pqscript.Leaf,
	key []byte, m Material) ([]byte, error) {

	ht := m.Signer.HashType(key)
	leafHash := pqscript.TapLeafHash(r.LeafVersion(leaf.Kind), leaf.Script())
	sh, err := SigHash(ctx.Tx, ctx.Spent, ctx.Index, ht, leafHash)
	if err != nil {
		return nil, err
	}

	// A key's scheme is read from its length, and a SHRINCS key is one
	// only in a PQC leaf (btclean's keyScheme?).
	var (
		sig []byte
		ok  bool
	)
	switch {
	case len(key) == pqscript.P521KeySize:
		sig, ok = m.Signer.SignP521(key, sh)
		if ok && ht != SigHashDefault {
			sig = append(bytes.Clone(sig), ht)
		}

	case len(key) == pqscript.ShrincsKeySize && leaf.Kind == pqscript.KindPQC:
		sig, ok = m.Signer.SignShrincs(key, sh)
		if ok {
			sig = append(bytes.Clone(sig), ht)
		}
	}
	if !ok || len(sig) == 0 {
		return nil, fmt.Errorf("%w: no signature for key %x", ErrUnsatisfied,
			key)
	}

	return sig, nil
}

// findPreimage returns the first secret whose SHA-256 is the digest, of
// 32 bytes when sized is set.
func findPreimage(m Material, digest [32]byte, sized bool) ([]byte, bool) {
	for _, x := range m.Preimages {
		if sized && len(x) != 32 {
			continue
		}
		if sha256.Sum256(x) == digest {
			return x, true
		}
	}

	return nil, false
}

// lockTimeThreshold separates block heights from times (LOCKTIME_THRESHOLD).
const lockTimeThreshold = 500000000

// checkLockTime is BIP 65's check of an operand against the spend: the same
// kind of lock as the transaction's, not past it, and a non-final input.
func checkLockTime(ctx SpendContext, n uint32) bool {
	lt := ctx.Tx.LockTime
	sameKind := (lt < lockTimeThreshold) == (n < lockTimeThreshold)

	return sameKind && n <= lt &&
		ctx.Tx.Inputs[ctx.Index].Sequence != 0xffffffff
}

// Relative lock-time bits of BIP 68: the type flag and the mask.
const (
	sequenceTypeFlag = 0x400000
	sequenceMask     = 0x40ffff
	sequenceDisable  = 1 << 31
)

// checkSequence is BIP 112's check of an operand below 2^31 against the
// spend: version 2 or later, the input's disable bit clear, the same kind
// of lock, and not past it after masking.
func checkSequence(ctx SpendContext, n uint32) bool {
	seq := ctx.Tx.Inputs[ctx.Index].Sequence
	txMasked := seq & sequenceMask
	masked := n & sequenceMask

	return ctx.Tx.Version >= 2 && seq&sequenceDisable == 0 &&
		(txMasked < sequenceTypeFlag) == (masked < sequenceTypeFlag) &&
		masked <= txMasked
}

// LeafWitness returns the witness of a spend through leaf i of a tree: the
// items that satisfy the leaf, last requirement first, then the leaf's
// script and its proof (rule BL8). It follows PqChain's leafWitness, with
// three differences. It does not refuse an ECC leaf when ECC is disabled,
// since Rule has no such flag. It does not check that the stack, with the
// leaf's peak, fits in 1,000 items. And it does not verify the signatures
// it gets from the signer, which the Lean satisfier does. When the Lean
// function returns a witness and the signer's items are the material's
// signature items, Go returns the same witness: docs/formal/chain proves
// this one-way refinement as wpLeafWitness with leafWitness_go, for spends
// whose input index is in range and whose spent scripts are under 2^62
// bytes, over leaves whose requirement lists agree with the output's
// (SatAgree, proved for the channel's outputs). With a sound signer and a
// leaf that is not a disabled ECC leaf the two are equal, which is
// leafSpend_witnesserSpecOn.
//
// A lock is satisfied only when the transaction meets it and its value is
// not zero: `0 OP_CHECKSEQUENCEVERIFY` as the last opcode leaves a false
// result.
func LeafWitness(r pqscript.Rule, tree pqscript.Tree, i int, m Material,
	ctx SpendContext) ([][]byte, error) {

	if i < 0 || i >= len(tree.Leaves) {
		return nil, ErrNoLeaf
	}
	leaf := tree.Leaves[i]

	items := make([][]byte, 0, len(leaf.Reqs))
	for _, req := range leaf.Reqs {
		switch req.Kind {
		case pqscript.ReqSig:
			sig, err := sigItem(r, ctx, leaf, req.Key, m)
			if err != nil {
				return nil, err
			}
			items = append(items, sig)

		case pqscript.ReqHash, pqscript.ReqHashUnsized:
			x, ok := findPreimage(m, req.Digest,
				req.Kind == pqscript.ReqHash)
			if !ok {
				return nil, fmt.Errorf("%w: no preimage of %x",
					ErrUnsatisfied, req.Digest)
			}
			items = append(items, x)

		case pqscript.ReqOlder:
			n := req.Lock.Uint32()
			if n == 0 || !checkSequence(ctx, n) {
				return nil, fmt.Errorf("%w: relative lock %d",
					ErrUnsatisfied, n)
			}

		case pqscript.ReqAfter:
			n := req.Lock.Uint32()
			if n == 0 || !checkLockTime(ctx, n) {
				return nil, fmt.Errorf("%w: absolute lock %d",
					ErrUnsatisfied, n)
			}

		case pqscript.ReqSigByHash:
			sig, err := sigItem(r, ctx, leaf, req.Key, m)
			if err != nil {
				return nil, err
			}

			// The script hashes the key before it checks the
			// signature, so the key is above the signature.
			items = append(items, req.Key, sig)
		}
	}

	wit := make([][]byte, 0, len(items)+2)
	for j := len(items) - 1; j >= 0; j-- {
		wit = append(wit, items[j])
	}

	return append(wit, leaf.Script(), tree.Proof(r, i)), nil
}

// Witnesser produces an input's witness for a spend. Its two
// implementations are LeafSpend and AnchorSpend.
type Witnesser interface {
	// Witness returns the witness of the spend.
	Witness(ctx SpendContext) ([][]byte, error)
}

// LeafSpend spends a tree through one of its leaves.
type LeafSpend struct {
	// Rule is the base-layer rule.
	Rule pqscript.Rule

	// Tree is the tree of the output spent.
	Tree pqscript.Tree

	// Leaf is the index of the leaf.
	Leaf int

	// Material signs the spend.
	Material Material
}

// Witness returns the leaf's witness.
func (s LeafSpend) Witness(ctx SpendContext) ([][]byte, error) {
	return LeafWitness(s.Rule, s.Tree, s.Leaf, s.Material, ctx)
}

// AnchorSpend spends the anchor, whose script needs an empty witness (CT9).
type AnchorSpend struct{}

// Witness returns the empty witness.
func (AnchorSpend) Witness(SpendContext) ([][]byte, error) {
	return nil, nil
}

// InputPlan is how one input is spent: the outpoint, the sequence, the
// output spent and the source of its witness. It is btclean's InputPlan.
type InputPlan struct {
	// PrevOut is the outpoint.
	PrevOut OutPoint

	// Sequence is the input's sequence.
	Sequence uint32

	// Spent is the output spent.
	Spent TxOut

	// Witnesser makes the witness.
	Witnesser Witnesser
}

// Assemble builds the signed SegWit transaction that spends the plans'
// outpoints to the outputs, each input carrying its plan's witness for the
// unsigned transaction. It fails when there are no inputs, when a witness
// cannot be made, or when no input has witness data. It is btclean's
// assemble.
func Assemble(version, lockTime uint32, plans []InputPlan,
	outputs []TxOut) (*Tx, error) {

	if len(plans) == 0 {
		return nil, ErrNoInputs
	}

	tx := &Tx{
		Version:  version,
		Inputs:   make([]TxIn, len(plans)),
		Outputs:  outputs,
		LockTime: lockTime,
	}
	spent := make([]TxOut, len(plans))
	for i, p := range plans {
		tx.Inputs[i] = TxIn{PrevOut: p.PrevOut, Sequence: p.Sequence}
		spent[i] = p.Spent
	}

	// Every witness is made for the transaction without witnesses, which
	// is all the signature hash and the lock checks read.
	unsigned := *tx
	unsigned.Inputs = append([]TxIn(nil), tx.Inputs...)

	hasWitness := false
	for i, p := range plans {
		w, err := p.Witnesser.Witness(SpendContext{
			Spent: spent,
			Index: i,
			Tx:    &unsigned,
		})
		if err != nil {
			return nil, fmt.Errorf("input %d: %w", i, err)
		}
		tx.Inputs[i].Witness = w
		hasWitness = hasWitness || len(w) > 0
	}
	if !hasWitness {
		return nil, ErrNoWitness
	}

	return tx, nil
}
