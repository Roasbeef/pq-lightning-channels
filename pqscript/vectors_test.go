package pqscript

import (
	"bytes"
	"encoding/hex"
	"encoding/json"
	"os"
	"testing"

	"github.com/stretchr/testify/require"
)

// scriptVectorsPath is the file docs/formal/chain/Vectors writes from
// PqChain.Script.
const scriptVectorsPath = "../testdata/vectors/script.json"

// leafVector is one leaf of a tree as Lean builds it.
type leafVector struct {
	Kind     string `json:"kind"`
	Script   string `json:"script"`
	LeafHash string `json:"leafHash"`
	Proof    string `json:"proof"`
}

// treeVector is one tree as Lean builds it.
type treeVector struct {
	Leaves       []leafVector `json:"leaves"`
	Root         string       `json:"root"`
	ScriptPubKey string       `json:"scriptPubKey"`
}

// scriptCase is one set of keys and every tree built from it.
type scriptCase struct {
	Name string `json:"name"`
	Rule struct {
		WitnessVersion uint8 `json:"witnessVersion"`
		ECCLeafVersion uint8 `json:"eccLeafVersion"`
		PQCLeafVersion uint8 `json:"pqcLeafVersion"`
	} `json:"rule"`
	Funding     map[string]string     `json:"funding"`
	Payment     map[string]string     `json:"payment"`
	Commit      map[string]any        `json:"commit"`
	PaymentHash string                `json:"paymentHash"`
	Expiry      uint32                `json:"expiry"`
	Trees       map[string]treeVector `json:"trees"`
}

// unhex decodes hex into a slice of a fixed-size array, which must have
// exactly the decoded length.
func unhex(t *testing.T, s string, out []byte) {

	t.Helper()
	b, err := hex.DecodeString(s)
	require.NoError(t, err)
	require.Len(t, b, len(out))
	copy(out, b)
}

// lockOf builds a lock value from a vector.
func lockOf(t *testing.T, n uint32) LockValue {
	t.Helper()
	l, err := NewLockValue(n)
	require.NoError(t, err)
	return l
}

// keysOf reads a case's keys.
func keysOf(t *testing.T, c scriptCase) (FundingKeys, PaymentKeys,
	CommitKeys, [32]byte) {

	t.Helper()

	var f FundingKeys
	unhex(t, c.Funding["pAgg"], f.PAgg[:])
	unhex(t, c.Funding["pq1"], f.PQ1[:])
	unhex(t, c.Funding["pq2"], f.PQ2[:])

	// FO2 orders the SHRINCS funding keys. A gossip verifier sorts them, so
	// a case out of order would give it another root.
	require.Negative(t, bytes.Compare(f.PQ1[:], f.PQ2[:]), "FO2 order")

	var p PaymentKeys
	unhex(t, c.Payment["key"], p.Key[:])
	unhex(t, c.Payment["pqKey"], p.PQKey[:])

	str := func(name string) string {
		s, ok := c.Commit[name].(string)
		require.True(t, ok, name)
		return s
	}
	var k CommitKeys
	unhex(t, str("localDelayed"), k.LocalDelayed[:])
	unhex(t, str("revocation"), k.Revocation[:])
	unhex(t, str("remotePayment"), k.RemotePayment[:])
	unhex(t, str("localHtlc"), k.LocalHtlc[:])
	unhex(t, str("remoteHtlc"), k.RemoteHtlc[:])
	unhex(t, str("localPqDelayed"), k.LocalPqDelayed[:])
	unhex(t, str("remotePqRevocation"), k.RemotePqRevocation[:])
	unhex(t, str("remotePqPayment"), k.RemotePqPayment[:])
	unhex(t, str("localPqHtlc"), k.LocalPqHtlc[:])
	unhex(t, str("remotePqHtlc"), k.RemotePqHtlc[:])
	unhex(t, str("perCommitmentHash"), k.PerCommitmentHash[:])
	delay, ok := c.Commit["toSelfDelay"].(float64)
	require.True(t, ok)
	k.ToSelfDelay = lockOf(t, uint32(delay))

	var h [32]byte
	unhex(t, c.PaymentHash, h[:])

	return f, p, k, h
}

// checkTree compares a Go tree with Lean's, leaf by leaf.
func checkTree(t *testing.T, name string, r Rule, tree Tree,
	want treeVector) {

	t.Helper()

	require.Len(t, tree.Leaves, len(want.Leaves), name)
	for i, wl := range want.Leaves {
		l := tree.Leaves[i]
		kind := "ecc"
		if l.Kind == KindPQC {
			kind = "pqc"
		}
		require.Equal(t, wl.Kind, kind, "%s leaf %d (%s) kind", name, i,
			l.Name)
		require.Equal(t, wl.Script, hex.EncodeToString(l.Script()),
			"%s leaf %d (%s) script", name, i, l.Name)
		h := tree.LeafHash(r, i)
		require.Equal(t, wl.LeafHash, hex.EncodeToString(h[:]),
			"%s leaf %d (%s) hash", name, i, l.Name)
		require.Equal(t, wl.Proof, hex.EncodeToString(tree.Proof(r, i)),
			"%s leaf %d (%s) proof", name, i, l.Name)
	}

	root := tree.Root(r)
	require.Equal(t, want.Root, hex.EncodeToString(root[:]), name)
	require.Equal(t, want.ScriptPubKey,
		hex.EncodeToString(tree.ScriptPubKey(r)), name)
}

// TestScriptVectors rebuilds every tree of every case and compares each
// script, leaf hash, proof, root and output script with Lean's.
func TestScriptVectors(t *testing.T) {
	raw, err := os.ReadFile(scriptVectorsPath)
	require.NoError(t, err)

	var file struct {
		Cases []scriptCase `json:"cases"`
	}
	require.NoError(t, json.Unmarshal(raw, &file))
	require.NotEmpty(t, file.Cases)

	for _, c := range file.Cases {
		t.Run(c.Name, func(t *testing.T) {
			r := Rule{
				WitnessVersion: c.Rule.WitnessVersion,
				ECCLeafVersion: c.Rule.ECCLeafVersion,
				PQCLeafVersion: c.Rule.PQCLeafVersion,
			}
			f, p, k, h := keysOf(t, c)
			expiry := lockOf(t, c.Expiry)

			trees := map[string]Tree{
				"funding":      f.Tree(),
				"payment":      p.Tree(),
				"toLocal":      k.ToLocal(),
				"secondLevel":  k.SecondLevel(),
				"toRemote":     k.ToRemote().Tree(),
				"offeredHtlc":  k.OfferedHtlc(h),
				"receivedHtlc": k.ReceivedHtlc(h, expiry),
				"offeredPtlc":  k.OfferedPtlc(),
				"receivedPtlc": k.ReceivedPtlc(expiry),
			}
			require.Len(t, c.Trees, len(trees))
			for name, tree := range trees {
				want, ok := c.Trees[name]
				require.True(t, ok, name)
				checkTree(t, name, r, tree, want)
			}
		})
	}
}
