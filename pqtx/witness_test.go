package pqtx

import (
	"crypto/sha256"
	"testing"

	"github.com/roasbeef/pq-lightning-channels/pqscript"
	"github.com/stretchr/testify/require"
)

// testRule is the toy rule of the Lean tests.
var testRule = pqscript.Rule{
	WitnessVersion: 2,
	ECCLeafVersion: 0xc2,
	PQCLeafVersion: 0xc4,
}

// key returns a key of n copies of a byte.
func key(n int, b byte) []byte {
	k := make([]byte, n)
	for i := range k {
		k[i] = b
	}

	return k
}

// oneInput returns a one-input, one-output transaction and its context.
func oneInput(version, lockTime, sequence uint32) SpendContext {
	tx := &Tx{
		Version:  version,
		Inputs:   []TxIn{{Sequence: sequence}},
		Outputs:  []TxOut{{Value: 1, Script: []byte{0x51}}},
		LockTime: lockTime,
	}

	return SpendContext{Spent: []TxOut{{Value: 2}}, Index: 0, Tx: tx}
}

// leafTree is a one-leaf tree.
func leafTree(kind pqscript.LeafKind, reqs ...pqscript.Req) pqscript.Tree {
	return pqscript.Tree{Leaves: []pqscript.Leaf{{Kind: kind, Reqs: reqs}}}
}

// refusingSigner signs nothing, or returns an empty signature.
type refusingSigner struct {
	empty bool
}

// SignP521 refuses or returns nothing.
func (s refusingSigner) SignP521([]byte, [32]byte) ([]byte, bool) {
	return nil, s.empty
}

// SignShrincs refuses or returns nothing.
func (s refusingSigner) SignShrincs([]byte, [32]byte) ([]byte, bool) {
	return nil, s.empty
}

// HashType is SIGHASH_DEFAULT.
func (refusingSigner) HashType([]byte) uint8 { return 0 }

// noP521Signer is the toy signer without a P-521 key: it refuses the P-521
// signature, or returns an empty one, and signs for every SHRINCS key.
type noP521Signer struct {
	toySigner
	empty bool
}

// SignP521 refuses or returns nothing.
func (s noP521Signer) SignP521([]byte, [32]byte) ([]byte, bool) {
	return nil, s.empty
}

// toy is material from the toy signer.
func toy(preimages ...[]byte) Material {
	return Material{Signer: toySigner{}, Preimages: preimages}
}

// TestLeafWitnessSignatures checks the satisfier's signature rules: a
// SHRINCS key only in a PQC leaf, and no item when the signer refuses or
// returns an empty signature.
func TestLeafWitnessSignatures(t *testing.T) {
	ctx := oneInput(2, 0, 0)
	p521 := pqscript.Req{Kind: pqscript.ReqSig, Key: key(66, 1)}
	shrincs := pqscript.Req{Kind: pqscript.ReqSig, Key: key(48, 1)}

	_, err := LeafWitness(testRule, leafTree(pqscript.KindECC, p521), 0,
		toy(), ctx)
	require.NoError(t, err)

	_, err = LeafWitness(testRule, leafTree(pqscript.KindPQC, shrincs), 0,
		toy(), ctx)
	require.NoError(t, err)

	_, err = LeafWitness(testRule, leafTree(pqscript.KindECC, shrincs), 0,
		toy(), ctx)
	require.ErrorIs(t, err, ErrUnsatisfied)

	for _, s := range []refusingSigner{{}, {empty: true}} {
		_, err = LeafWitness(testRule, leafTree(pqscript.KindECC, p521), 0,
			Material{Signer: s}, ctx)
		require.ErrorIs(t, err, ErrUnsatisfied)
	}

	_, err = LeafWitness(testRule, leafTree(pqscript.KindECC, p521), 1,
		toy(), ctx)
	require.ErrorIs(t, err, ErrNoLeaf)
}

// TestLeafWitnessSigByHash checks the witness of the funding tree's hybrid leaf:
// both SHRINCS signatures, the P-521 signature, then P_agg, which the leaf
// commits to by hash (rules FO3 and FO4). The witness fails when only the
// signature by hash is refused or empty.
func TestLeafWitnessSigByHash(t *testing.T) {
	ctx := oneInput(2, 0, 0)
	var f pqscript.FundingKeys
	copy(f.PAgg[:], key(66, 1))
	copy(f.PQ1[:], key(48, 2))
	copy(f.PQ2[:], key(48, 3))
	tree := f.Tree()

	w, err := LeafWitness(testRule, tree, 1, toy(), ctx)
	require.NoError(t, err)
	require.Len(t, w, 6)

	item := func(k []byte) []byte {
		sig, err := sigItem(testRule, ctx, tree.Leaves[1], k, toy())
		require.NoError(t, err)
		return sig
	}
	require.Equal(t, [][]byte{
		item(f.PQ2[:]), item(f.PQ1[:]), item(f.PAgg[:]), f.PAgg[:],
		tree.Leaves[1].Script(), tree.Proof(testRule, 1),
	}, w)

	for _, s := range []noP521Signer{{}, {empty: true}} {
		_, err = LeafWitness(testRule, tree, 1, Material{Signer: s}, ctx)
		require.ErrorIs(t, err, ErrUnsatisfied)
	}
}

// TestLeafWitnessHashes checks that a sized hash lock takes only a 32-byte
// preimage, and an unsized one any preimage.
func TestLeafWitnessHashes(t *testing.T) {
	ctx := oneInput(2, 0, 0)
	short := []byte("a preimage that is not 32 bytes")
	digest := sha256.Sum256(short)

	sized := pqscript.Req{Kind: pqscript.ReqHash, Digest: digest}
	unsized := pqscript.Req{Kind: pqscript.ReqHashUnsized, Digest: digest}

	_, err := LeafWitness(testRule, leafTree(pqscript.KindECC, sized), 0,
		toy(short), ctx)
	require.ErrorIs(t, err, ErrUnsatisfied)

	w, err := LeafWitness(testRule, leafTree(pqscript.KindECC, unsized), 0,
		toy([]byte("other"), short), ctx)
	require.NoError(t, err)
	require.Equal(t, short, w[0])
}

// TestLeafWitnessLocks checks the lock rules of the satisfier: BIP 68's
// version, disable bit, type and value for a relative lock, BIP 65's type,
// value and final sequence for an absolute one, and that a zero lock is
// never satisfied.
func TestLeafWitnessLocks(t *testing.T) {
	older := func(n uint32) pqscript.Tree {
		l, err := pqscript.NewLockValue(n)
		require.NoError(t, err)
		return leafTree(pqscript.KindECC,
			pqscript.Req{Kind: pqscript.ReqOlder, Lock: l})
	}
	after := func(n uint32) pqscript.Tree {
		l, err := pqscript.NewLockValue(n)
		require.NoError(t, err)
		return leafTree(pqscript.KindECC,
			pqscript.Req{Kind: pqscript.ReqAfter, Lock: l})
	}

	cases := []struct {
		name string
		tree pqscript.Tree
		ctx  SpendContext
		ok   bool
	}{
		{"csv met", older(144), oneInput(2, 0, 144), true},
		{"csv short", older(144), oneInput(2, 0, 143), false},
		{"csv version 1", older(144), oneInput(1, 0, 144), false},
		{"csv disabled", older(144), oneInput(2, 0, 144|1<<31), false},
		{"csv time vs height", older(144),
			oneInput(2, 0, 144|sequenceTypeFlag), false},
		{"csv zero", older(0), oneInput(2, 0, 144), false},
		{"cltv met", after(500000), oneInput(2, 500000, 0), true},
		{"cltv early", after(500000), oneInput(2, 499999, 0), false},
		{"cltv final", after(500000),
			oneInput(2, 500000, 0xffffffff), false},
		{"cltv time vs height", after(500000),
			oneInput(2, lockTimeThreshold, 0), false},
		{"cltv zero", after(0), oneInput(2, 0, 0), false},
	}
	for _, c := range cases {
		_, err := LeafWitness(testRule, c.tree, 0, toy(), c.ctx)
		if c.ok {
			require.NoError(t, err, c.name)
		} else {
			require.ErrorIs(t, err, ErrUnsatisfied, c.name)
		}
	}
}

// TestAssembleRefusals checks the assembler's refusals: no inputs, and no
// input with witness data.
func TestAssembleRefusals(t *testing.T) {
	_, err := Assemble(3, 0, nil, nil)
	require.ErrorIs(t, err, ErrNoInputs)

	_, err = Assemble(3, 0, []InputPlan{AnchorPlan(OutPoint{}, 0, 0)}, nil)
	require.ErrorIs(t, err, ErrNoWitness)
}

// TestSigHashUndefined checks the cases where BIP 341 defines no message.
func TestSigHashUndefined(t *testing.T) {
	ctx := oneInput(2, 0, 0)
	var leaf [32]byte

	_, err := SigHash(ctx.Tx, ctx.Spent, 0, 0x00, leaf)
	require.NoError(t, err)

	for _, ht := range []uint8{0x04, 0x80, 0x84, 0xff} {
		_, err = SigHash(ctx.Tx, ctx.Spent, 0, ht, leaf)
		require.ErrorIs(t, err, ErrSigHash, "hash type %x", ht)
	}

	_, err = SigHash(ctx.Tx, nil, 0, 0x00, leaf)
	require.ErrorIs(t, err, ErrSigHash)

	_, err = SigHash(ctx.Tx, ctx.Spent, 1, 0x00, leaf)
	require.ErrorIs(t, err, ErrSigHash)

	noOut := *ctx.Tx
	noOut.Outputs = nil
	_, err = SigHash(&noOut, ctx.Spent, 0, 0x03, leaf)
	require.ErrorIs(t, err, ErrSigHash)
	_, err = SigHash(&noOut, ctx.Spent, 0, 0x01, leaf)
	require.NoError(t, err)
}
