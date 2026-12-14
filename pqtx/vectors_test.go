package pqtx

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"testing"

	"github.com/roasbeef/pq-lightning-channels/pqscript"
	"github.com/stretchr/testify/require"
)

// txVectorsPath is the file docs/formal/chain/Vectors writes from
// PqChain.Tx.
const txVectorsPath = "../testdata/vectors/tx.json"

// toyStream is n bytes from a key and a message: the SHA-256 of the two,
// repeated (PqChain.Tx.Tests.stream).
func toyStream(key []byte, msg [32]byte, n int) []byte {
	h := sha256.Sum256(append(bytes.Clone(key), msg[:]...))
	out := make([]byte, 0, n+32)
	for len(out) < n {
		out = append(out, h[:]...)
	}

	return out[:n]
}

// toyShrincsLen is the length of a toy SHRINCS signature from its key's
// first byte: 5,777 for 0, the stateless length, and the stateful length
// of depth d otherwise.
func toyShrincsLen(key []byte) int {
	if len(key) == 0 {
		return 0
	}
	d := int(key[0])
	if d == 0 {
		return 5777
	}

	return 531 + (d+7)/8 + 16*d
}

// toySigner is the toy keyring of PqChain.Tx.Tests: it signs for every key
// and uses SIGHASH_SINGLE|SIGHASH_ANYONECANPAY for the flagged keys.
type toySigner struct {
	flagged [][]byte
}

// SignP521 returns the toy 132-byte signature.
func (s toySigner) SignP521(key []byte, sigHash [32]byte) ([]byte, bool) {
	return toyStream(key, sigHash, 132), true
}

// SignShrincs returns the toy SHRINCS signature.
func (s toySigner) SignShrincs(key []byte, sigHash [32]byte) ([]byte, bool) {
	return toyStream(key, sigHash, toyShrincsLen(key)), true
}

// HashType returns 0x83 for a flagged key and 0 otherwise.
func (s toySigner) HashType(key []byte) uint8 {
	for _, k := range s.flagged {
		if bytes.Equal(k, key) {
			return SigHashSingleAnyoneCanPay
		}
	}

	return SigHashDefault
}

// hexBytes is a byte string written as hex in JSON.
type hexBytes []byte

// UnmarshalJSON decodes hex, and leaves null as nil.
func (h *hexBytes) UnmarshalJSON(b []byte) error {
	if string(b) == "null" {
		*h = nil
		return nil
	}

	var s string
	if err := json.Unmarshal(b, &s); err != nil {
		return err
	}
	d, err := hex.DecodeString(s)
	if err != nil {
		return err
	}
	*h = d

	return nil
}

// jsonPoint is an outpoint.
type jsonPoint struct {
	Txid hexBytes `json:"txid"`
	Vout uint32   `json:"vout"`
}

// jsonOut is an output.
type jsonOut struct {
	Value  uint64   `json:"value"`
	Script hexBytes `json:"script"`
}

// jsonMaterial is material: the flagged keys and the preimages.
type jsonMaterial struct {
	Flagged   []hexBytes `json:"flagged"`
	Preimages []hexBytes `json:"preimages"`
}

// jsonTree names a tree of the scenario.
type jsonTree struct {
	Tree  string `json:"tree"`
	Entry int    `json:"entry"`
}

// jsonCoin is a coin.
type jsonCoin struct {
	Prevout  jsonPoint    `json:"prevout"`
	Value    uint64       `json:"value"`
	Tree     jsonTree     `json:"tree"`
	Leaf     int          `json:"leaf"`
	Sequence uint32       `json:"sequence"`
	Material jsonMaterial `json:"material"`
}

// jsonEntry is an entry.
type jsonEntry struct {
	Offered     bool     `json:"offered"`
	PaymentHash hexBytes `json:"paymentHash"`
	Amount      uint64   `json:"amount"`
	Expiry      uint32   `json:"expiry"`
}

// jsonInput is what Lean computed for one input.
type jsonInput struct {
	Spent            jsonOut  `json:"spent"`
	LeafHash         hexBytes `json:"leafHash"`
	SighashDefault   hexBytes `json:"sighashDefault"`
	SighashSingleAcp hexBytes `json:"sighashSingleAcp"`
}

// jsonResult is the transaction Lean built.
type jsonResult struct {
	Tx     hexBytes    `json:"tx"`
	Txid   hexBytes    `json:"txid"`
	Weight int         `json:"weight"`
	VSize  int         `json:"vsize"`
	Inputs []jsonInput `json:"inputs"`
}

// jsonArgs is the union of every builder's arguments.
type jsonArgs struct {
	Version     uint32       `json:"version"`
	LockTime    uint32       `json:"lockTime"`
	Sequence    uint32       `json:"sequence"`
	Coins       []jsonCoin   `json:"coins"`
	Coin        jsonCoin     `json:"coin"`
	Outputs     []jsonOut    `json:"outputs"`
	Change      []jsonOut    `json:"change"`
	Output      jsonOut      `json:"output"`
	Value       uint64       `json:"value"`
	Amount      uint64       `json:"amount"`
	Funding     jsonPoint    `json:"funding"`
	Prevout     jsonPoint    `json:"prevout"`
	Anchor      jsonPoint    `json:"anchor"`
	AnchorValue uint64       `json:"anchorValue"`
	Leaf        int          `json:"leaf"`
	Entry       int          `json:"entry"`
	Hybrid      bool         `json:"hybrid"`
	Material    jsonMaterial `json:"material"`
}

// jsonCase is one builder call and its result.
type jsonCase struct {
	Name    string      `json:"name"`
	Builder string      `json:"builder"`
	Args    jsonArgs    `json:"args"`
	Result  *jsonResult `json:"result"`
}

// jsonScenario is one channel.
type jsonScenario struct {
	Name string `json:"name"`
	Rule struct {
		WitnessVersion uint8 `json:"witnessVersion"`
		ECCLeafVersion uint8 `json:"eccLeafVersion"`
		PQCLeafVersion uint8 `json:"pqcLeafVersion"`
	} `json:"rule"`
	Hybrid       bool                `json:"hybrid"`
	Funding      map[string]hexBytes `json:"funding"`
	Commit       map[string]any      `json:"commit"`
	Wallet       map[string]hexBytes `json:"wallet"`
	FundingValue uint64              `json:"fundingValue"`
	ToLocal      uint64              `json:"toLocal"`
	ToRemote     uint64              `json:"toRemote"`
	DustLimit    uint64              `json:"dustLimit"`
	Obscured     uint64              `json:"obscured"`
	Entries      []jsonEntry         `json:"entries"`
	Cases        []jsonCase          `json:"cases"`
}

// world is a scenario read into Go values.
type world struct {
	rule    pqscript.Rule
	funding pqscript.FundingKeys
	commit  pqscript.CommitKeys
	wallet  pqscript.PaymentKeys
	entries []Entry
}

// lockOf builds a lock value.
func lockOf(t *testing.T, n uint32) pqscript.LockValue {
	t.Helper()
	l, err := pqscript.NewLockValue(n)
	require.NoError(t, err)

	return l
}

// fill copies hex bytes of the right length into a key.
func fill(t *testing.T, dst []byte, src []byte) {
	t.Helper()
	require.Len(t, src, len(dst))
	copy(dst, src)
}

// readWorld reads a scenario's keys and entries.
func readWorld(t *testing.T, s jsonScenario) world {
	t.Helper()

	var w world
	w.rule = pqscript.Rule{
		WitnessVersion: s.Rule.WitnessVersion,
		ECCLeafVersion: s.Rule.ECCLeafVersion,
		PQCLeafVersion: s.Rule.PQCLeafVersion,
	}
	fill(t, w.funding.PAgg[:], s.Funding["pAgg"])
	fill(t, w.funding.PQ1[:], s.Funding["pq1"])
	fill(t, w.funding.PQ2[:], s.Funding["pq2"])
	fill(t, w.wallet.Key[:], s.Wallet["key"])
	fill(t, w.wallet.PQKey[:], s.Wallet["pqKey"])

	key := func(name string) []byte {
		v, ok := s.Commit[name].(string)
		require.True(t, ok, name)
		b, err := hex.DecodeString(v)
		require.NoError(t, err)
		return b
	}
	k := &w.commit
	fill(t, k.LocalDelayed[:], key("localDelayed"))
	fill(t, k.Revocation[:], key("revocation"))
	fill(t, k.RemotePayment[:], key("remotePayment"))
	fill(t, k.LocalHtlc[:], key("localHtlc"))
	fill(t, k.RemoteHtlc[:], key("remoteHtlc"))
	fill(t, k.LocalPqDelayed[:], key("localPqDelayed"))
	fill(t, k.RemotePqRevocation[:], key("remotePqRevocation"))
	fill(t, k.RemotePqPayment[:], key("remotePqPayment"))
	fill(t, k.LocalPqHtlc[:], key("localPqHtlc"))
	fill(t, k.RemotePqHtlc[:], key("remotePqHtlc"))
	fill(t, k.PerCommitmentHash[:], key("perCommitmentHash"))
	delay, ok := s.Commit["toSelfDelay"].(float64)
	require.True(t, ok)
	k.ToSelfDelay = lockOf(t, uint32(delay))

	for _, e := range s.Entries {
		entry := Entry{
			Offered: e.Offered,
			Amount:  e.Amount,
			Expiry:  lockOf(t, e.Expiry),
		}
		if e.PaymentHash != nil {
			var h [32]byte
			fill(t, h[:], e.PaymentHash)
			entry.PaymentHash = &h
		}
		w.entries = append(w.entries, entry)
	}

	return w
}

// point reads an outpoint.
func point(t *testing.T, p jsonPoint) OutPoint {
	t.Helper()
	var o OutPoint
	fill(t, o.Txid[:], p.Txid)
	o.Vout = p.Vout

	return o
}

// outs reads outputs.
func outs(os []jsonOut) []TxOut {
	r := make([]TxOut, len(os))
	for i, o := range os {
		r[i] = TxOut{Value: o.Value, Script: o.Script}
	}

	return r
}

// material reads material for the toy signer.
func material(m jsonMaterial) Material {
	flagged := make([][]byte, len(m.Flagged))
	for i, k := range m.Flagged {
		flagged[i] = k
	}
	pre := make([][]byte, len(m.Preimages))
	for i, p := range m.Preimages {
		pre[i] = p
	}

	return Material{Signer: toySigner{flagged: flagged}, Preimages: pre}
}

// tree reads a tree reference.
func (w world) tree(t *testing.T, r jsonTree) pqscript.Tree {
	t.Helper()
	switch r.Tree {
	case "wallet":
		return w.wallet.Tree()
	case "toLocal":
		return w.commit.ToLocal()
	case "secondLevel":
		return w.commit.SecondLevel()
	case "entry":
		return w.entries[r.Entry].Tree(w.commit)
	}
	t.Fatalf("unknown tree %q", r.Tree)

	return pqscript.Tree{}
}

// coin reads a coin.
func (w world) coin(t *testing.T, c jsonCoin) Coin {
	t.Helper()

	return Coin{
		PrevOut:  point(t, c.Prevout),
		Value:    c.Value,
		Tree:     w.tree(t, c.Tree),
		Leaf:     c.Leaf,
		Sequence: c.Sequence,
		Material: material(c.Material),
	}
}

// build runs the Go builder a case names.
func (w world) build(t *testing.T, s jsonScenario, c jsonCase) (*Tx, error) {
	t.Helper()

	a := c.Args
	r := w.rule
	switch c.Builder {
	case "spend":
		coins := make([]Coin, len(a.Coins))
		for i, jc := range a.Coins {
			coins[i] = w.coin(t, jc)
		}
		return SpendTx(r, a.Version, a.LockTime, coins, outs(a.Outputs))

	case "funding":
		coins := make([]Coin, len(a.Coins))
		for i, jc := range a.Coins {
			coins[i] = w.coin(t, jc)
		}
		return FundingTx(r, a.Version, a.LockTime, coins, w.funding,
			a.Value, outs(a.Change))

	case "commitment":
		cm := Commitment{
			Keys:         w.commit,
			FundingKeys:  w.funding,
			Funding:      point(t, a.Funding),
			FundingValue: s.FundingValue,
			ToLocal:      s.ToLocal,
			ToRemote:     s.ToRemote,
			DustLimit:    s.DustLimit,
			Entries:      w.entries,
			Obscured:     s.Obscured,
		}
		return cm.Tx(r, a.Leaf, material(a.Material))

	case "closing":
		return ClosingTx(r, a.Version, a.LockTime, a.Sequence, w.funding,
			point(t, a.Funding), a.Value, a.Leaf, material(a.Material),
			outs(a.Outputs))

	case "secondLevel":
		return SecondLevelTx(r, w.commit, w.entries[a.Entry],
			point(t, a.Prevout), a.Hybrid, material(a.Material))

	case "ptlcClaim":
		return PtlcClaimTx(r, w.commit, a.Amount, point(t, a.Prevout),
			a.Hybrid, material(a.Material))

	case "toLocalSweep":
		return ToLocalSweep(r, a.Version, a.LockTime, w.commit,
			point(t, a.Prevout), a.Value, a.Hybrid, material(a.Material),
			outs([]jsonOut{a.Output})[0])

	case "toRemoteSweep":
		return ToRemoteSweep(r, a.Version, a.LockTime, a.Sequence,
			w.commit.ToRemote(), point(t, a.Prevout), a.Value, a.Hybrid,
			material(a.Material), outs([]jsonOut{a.Output})[0])

	case "feeChild":
		return FeeChild(r, a.LockTime, point(t, a.Anchor), a.AnchorValue,
			w.coin(t, a.Coin), outs([]jsonOut{a.Output})[0])
	}
	t.Fatalf("unknown builder %q", c.Builder)

	return nil, nil
}

// checkSigHashes compares the signature hashes of every input with Lean's.
func checkSigHashes(t *testing.T, name string, tx *Tx, res *jsonResult) {
	t.Helper()

	require.Len(t, res.Inputs, len(tx.Inputs), name)
	spent := make([]TxOut, len(res.Inputs))
	for i, in := range res.Inputs {
		spent[i] = TxOut{Value: in.Spent.Value, Script: in.Spent.Script}
	}
	for i, in := range res.Inputs {
		if in.LeafHash == nil {
			continue
		}
		var leaf [32]byte
		fill(t, leaf[:], in.LeafHash)
		for _, c := range []struct {
			ht   uint8
			want hexBytes
		}{
			{SigHashDefault, in.SighashDefault},
			{SigHashSingleAnyoneCanPay, in.SighashSingleAcp},
		} {
			got, err := SigHash(tx, spent, i, c.ht, leaf)
			if c.want == nil {
				require.ErrorIs(t, err, ErrSigHash, "%s input %d", name, i)
				continue
			}
			require.NoError(t, err, "%s input %d", name, i)
			require.Equal(t, hex.EncodeToString(c.want),
				hex.EncodeToString(got[:]), "%s input %d hash type %x",
				name, i, c.ht)
		}
	}
}

// checkEntryIndex checks that the commitment output a second-level
// transaction spends, which Lean placed with indexOf, is where IndexOf
// places the entry.
func checkEntryIndex(t *testing.T, w world, s jsonScenario, c jsonCase) {
	t.Helper()

	cm := Commitment{
		Keys:        w.commit,
		FundingKeys: w.funding,
		ToLocal:     s.ToLocal,
		ToRemote:    s.ToRemote,
		DustLimit:   s.DustLimit,
		Entries:     w.entries,
	}
	i, ok := cm.IndexOf(w.rule, Role{Kind: RoleEntry, Entry: c.Args.Entry})
	require.True(t, ok, c.Name)
	require.Equal(t, int(c.Args.Prevout.Vout), i, c.Name)
}

// TestTxVectors runs every builder call of every scenario and compares the
// result with Lean's: the same refusals, and for each transaction the same
// serialization byte for byte, txid, weight, virtual size and signature
// hashes. The leaf hash of each input is Lean's; a wrong leaf in Go shows
// as a different toy signature in the serialization. For each second-level
// transaction, the output it spends is where the Go commitment places the
// entry.
func TestTxVectors(t *testing.T) {
	raw, err := os.ReadFile(txVectorsPath)
	require.NoError(t, err)

	var file struct {
		Scenarios []jsonScenario `json:"scenarios"`
	}
	require.NoError(t, json.Unmarshal(raw, &file))
	require.NotEmpty(t, file.Scenarios)

	builders := make(map[string]int)
	refusals := 0
	for _, s := range file.Scenarios {
		t.Run(s.Name, func(t *testing.T) {
			w := readWorld(t, s)
			for _, c := range s.Cases {
				builders[c.Builder]++
				tx, err := w.build(t, s, c)
				if c.Result == nil {
					refusals++
					require.Error(t, err, c.Name)
					continue
				}
				require.NoError(t, err, c.Name)

				require.Equal(t, hex.EncodeToString(c.Result.Tx),
					hex.EncodeToString(tx.Serialize()), c.Name)
				id := tx.TxID()
				require.Equal(t, hex.EncodeToString(c.Result.Txid),
					hex.EncodeToString(id[:]), c.Name)
				require.Equal(t, c.Result.Weight, tx.Weight(), c.Name)
				require.Equal(t, c.Result.VSize, tx.VSize(), c.Name)
				checkSigHashes(t, c.Name, tx, c.Result)
				if c.Builder == "secondLevel" {
					checkEntryIndex(t, w, s, c)
				}
			}
		})
	}

	// Every builder of PqChain.Tx.Channel has vectors, and some vectors
	// are refusals.
	require.Len(t, builders, 9)
	require.NotZero(t, refusals)
}
