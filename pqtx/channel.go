package pqtx

import (
	"bytes"
	"crypto/sha256"
	"slices"

	"github.com/roasbeef/pq-lightning-channels/pqscript"
)

// TxOutFor returns the output that pays an amount to a tree:
// `<pq_version> <merkle_root>` (rule BL1).
func TxOutFor(r pqscript.Rule, tree pqscript.Tree, value uint64) TxOut {
	return TxOut{Value: value, Script: tree.ScriptPubKey(r)}
}

// SpendPlan is the plan of an input that spends a tree through leaf i.
func SpendPlan(r pqscript.Rule, tree pqscript.Tree, i int, prevOut OutPoint,
	sequence uint32, value uint64, m Material) InputPlan {

	return InputPlan{
		PrevOut:   prevOut,
		Sequence:  sequence,
		Spent:     TxOutFor(r, tree, value),
		Witnesser: LeafSpend{Rule: r, Tree: tree, Leaf: i, Material: m},
	}
}

// Coin is a base-layer output to spend, and how.
type Coin struct {
	// PrevOut is the outpoint.
	PrevOut OutPoint

	// Value is the output's amount.
	Value uint64

	// Tree is the output's tree.
	Tree pqscript.Tree

	// Leaf is the index of the leaf to spend through.
	Leaf int

	// Sequence is the input's sequence.
	Sequence uint32

	// Material signs the spend.
	Material Material
}

// Plan returns the coin's input plan.
func (c Coin) Plan(r pqscript.Rule) InputPlan {
	return SpendPlan(r, c.Tree, c.Leaf, c.PrevOut, c.Sequence, c.Value,
		c.Material)
}

// SpendTx spends coins to outputs. The sweeps are this with one input and
// one output.
func SpendTx(r pqscript.Rule, version, lockTime uint32, coins []Coin,
	outputs []TxOut) (*Tx, error) {

	plans := make([]InputPlan, len(coins))
	for i, c := range coins {
		plans[i] = c.Plan(r)
	}

	return Assemble(version, lockTime, plans, outputs)
}

// FundingOut returns the funding output: `<pq_version> <funding_root>`
// (FO6).
func FundingOut(r pqscript.Rule, f pqscript.FundingKeys, value uint64) TxOut {
	return TxOutFor(r, f.Tree(), value)
}

// FundingTx spends wallet coins to the funding output first and then the
// change (FO6). The spec gives no version, lock time or output order beyond
// the funding output's place.
func FundingTx(r pqscript.Rule, version, lockTime uint32, coins []Coin,
	f pqscript.FundingKeys, value uint64, change []TxOut) (*Tx, error) {

	outputs := append([]TxOut{FundingOut(r, f, value)}, change...)
	return SpendTx(r, version, lockTime, coins, outputs)
}

// Entry is a pending HTLC or PTLC of a commitment.
type Entry struct {
	// Offered is set when the commitment's owner offered the entry.
	Offered bool

	// PaymentHash is the payment hash of an HTLC, and nil for a PTLC.
	PaymentHash *[32]byte

	// Amount is the entry's amount.
	Amount uint64

	// Expiry is the entry's cltv_expiry.
	Expiry pqscript.LockValue
}

// Tree returns the entry's output tree: offered or received, HTLC or PTLC.
func (e Entry) Tree(k pqscript.CommitKeys) pqscript.Tree {
	switch {
	case e.Offered && e.PaymentHash != nil:
		return k.OfferedHtlc(*e.PaymentHash)
	case e.PaymentHash != nil:
		return k.ReceivedHtlc(*e.PaymentHash, e.Expiry)
	case e.Offered:
		return k.OfferedPtlc()
	default:
		return k.ReceivedPtlc(e.Expiry)
	}
}

// AnchorScript is the anchor's script, `OP_1 <0x4e73>`: a pay-to-anchor
// output that any witness-free input spends (CT9).
var AnchorScript = []byte{0x51, 0x02, 0x4e, 0x73}

// AnchorCap is the most the anchor holds, in satoshis (CT9).
const AnchorCap = 240

// AnchorOut returns the anchor output of a value.
func AnchorOut(value uint64) TxOut {
	return TxOut{Value: value, Script: AnchorScript}
}

// Commitment is the state a commitment transaction is built from.
type Commitment struct {
	// Keys are the commitment's keys.
	Keys pqscript.CommitKeys

	// FundingKeys are the funding output's keys.
	FundingKeys pqscript.FundingKeys

	// Funding is the funding outpoint.
	Funding OutPoint

	// FundingValue is the funding output's amount.
	FundingValue uint64

	// ToLocal is the owner's balance.
	ToLocal uint64

	// ToRemote is the other node's balance.
	ToRemote uint64

	// DustLimit is the owner's dust limit.
	DustLimit uint64

	// Entries are the pending HTLCs and PTLCs.
	Entries []Entry

	// Obscured is the obscured commitment number, below 2^48.
	Obscured uint64
}

// ObscuringFactor is BOLT 3's obscuring factor: the low 48 bits of the
// SHA-256 of the two payment basepoints, the opener's first (CT2,
// provisional).
func ObscuringFactor(openBasepoint, acceptBasepoint []byte) uint64 {
	h := sha256.Sum256(slices.Concat(openBasepoint, acceptBasepoint))

	var n uint64
	for _, b := range h[26:] {
		n = n<<8 | uint64(b)
	}

	return n
}

// RoleKind is what an output of a commitment is.
type RoleKind uint8

const (
	// RoleToLocal is to_local.
	RoleToLocal RoleKind = iota

	// RoleToRemote is to_remote.
	RoleToRemote

	// RoleAnchor is the anchor.
	RoleAnchor

	// RoleEntry is the output of an entry.
	RoleEntry
)

// Role names an output of a commitment: its kind and, for an entry, the
// entry's index in Commitment.Entries.
type Role struct {
	// Kind is the kind.
	Kind RoleKind

	// Entry is the entry's index when Kind is RoleEntry.
	Entry int
}

// Candidate is an output of a commitment before ordering.
type Candidate struct {
	// Role is what the output is.
	Role Role

	// Out is the output.
	Out TxOut

	// Expiry is an entry's cltv_expiry, and zero for any other output.
	Expiry uint32
}

// candidateLe is the order of commitment outputs: by amount, then by
// script, then by expiry (CT3, as BOLT 3 orders them).
func candidateLe(a, b Candidate) bool {
	if a.Out.Value != b.Out.Value {
		return a.Out.Value < b.Out.Value
	}
	if c := bytes.Compare(a.Out.Script, b.Out.Script); c != 0 {
		return c < 0
	}

	return a.Expiry <= b.Expiry
}

// trimmed reports whether an entry is below the dust limit (CT4). The fee
// rate plays no part.
func (c *Commitment) trimmed(e Entry) bool {
	return e.Amount < c.DustLimit
}

// AnchorValue is the anchor's amount: the trimmed amounts, capped at 240
// satoshis (CT9).
func (c *Commitment) AnchorValue() uint64 {
	var sum uint64
	for _, e := range c.Entries {
		if c.trimmed(e) {
			sum += e.Amount
			if sum >= AnchorCap {
				return AnchorCap
			}
		}
	}

	return sum
}

// Ordered returns the commitment's outputs in order: to_local and
// to_remote when at or above the dust limit, one output for each untrimmed
// entry, and the anchor, sorted stably by candidateLe (CT3, CT4, CT9).
func (c *Commitment) Ordered(r pqscript.Rule) []Candidate {
	var cs []Candidate
	if c.DustLimit <= c.ToLocal {
		cs = append(cs, Candidate{
			Role: Role{Kind: RoleToLocal},
			Out:  TxOutFor(r, c.Keys.ToLocal(), c.ToLocal),
		})
	}
	if c.DustLimit <= c.ToRemote {
		cs = append(cs, Candidate{
			Role: Role{Kind: RoleToRemote},
			Out:  TxOutFor(r, c.Keys.ToRemote().Tree(), c.ToRemote),
		})
	}
	for i, e := range c.Entries {
		if c.trimmed(e) {
			continue
		}
		cs = append(cs, Candidate{
			Role:   Role{Kind: RoleEntry, Entry: i},
			Out:    TxOutFor(r, e.Tree(c.Keys), e.Amount),
			Expiry: e.Expiry.Uint32(),
		})
	}
	cs = append(cs, Candidate{
		Role: Role{Kind: RoleAnchor},
		Out:  AnchorOut(c.AnchorValue()),
	})

	// A stable sort by a total preorder, as Lean's mergeSort.
	slices.SortStableFunc(cs, func(a, b Candidate) int {
		switch {
		case candidateLe(a, b) && candidateLe(b, a):
			return 0
		case candidateLe(a, b):
			return -1
		default:
			return 1
		}
	})

	return cs
}

// Outputs returns the commitment transaction's outputs.
func (c *Commitment) Outputs(r pqscript.Rule) []TxOut {
	cs := c.Ordered(r)
	outs := make([]TxOut, len(cs))
	for i, cd := range cs {
		outs[i] = cd.Out
	}

	return outs
}

// IndexOf returns the index of the output with a role, or false when the
// commitment has none (a trimmed entry, or a balance below the dust
// limit).
func (c *Commitment) IndexOf(r pqscript.Rule, role Role) (int, bool) {
	for i, cd := range c.Ordered(r) {
		if cd.Role == role {
			return i, true
		}
	}

	return 0, false
}

// LockTime is the commitment transaction's lock time: 0x20 in the top byte
// and the low 24 bits of the obscured commitment number (CT2, as BOLT 3).
func (c *Commitment) LockTime() uint32 {
	return 0x20000000 + uint32(c.Obscured%(1<<24))
}

// Sequence is the sequence of the commitment's input: 0x80 in the top byte
// and the high 24 bits of the obscured commitment number (CT2, as BOLT 3).
func (c *Commitment) Sequence() uint32 {
	return 0x80000000 + uint32(c.Obscured>>24%(1<<24))
}

// Tx builds the commitment transaction: version 3 (CT1), one input that
// spends the funding output through leaf 0 (funding_ecc) or 1
// (funding_hybrid) (FC1, FC2), the lock time and sequence of CT2, and the
// ordered outputs (CT3). There is no fee output (CT5).
func (c *Commitment) Tx(r pqscript.Rule, leaf int, m Material) (*Tx, error) {
	plan := SpendPlan(r, c.FundingKeys.Tree(), leaf, c.Funding,
		c.Sequence(), c.FundingValue, m)

	return Assemble(3, c.LockTime(), []InputPlan{plan}, c.Outputs(r))
}

// SecondLevelLeaf is the leaf a second-level transaction spends through:
// the timeout leaf of an offered output and the success leaf of a received
// one, in the ECC half (0 to 2) or the PQC half (3 to 5) (HT6).
func SecondLevelLeaf(e Entry, hybrid bool) int {
	switch {
	case e.Offered && !hybrid:
		return 1
	case e.Offered:
		return 4
	case !hybrid:
		return 2
	default:
		return 5
	}
}

// SecondLevelTx builds an HTLC-timeout, HTLC-success, PTLC-timeout or
// PTLC-success transaction (HT4, PT11): version 3, lock time cltv_expiry
// for a timeout (an offered entry) and 0 for a success, one input with
// sequence 0, and one output of the entry's amount to the second-level
// tree (HT5). It pays no fee.
func SecondLevelTx(r pqscript.Rule, k pqscript.CommitKeys, e Entry,
	prevOut OutPoint, hybrid bool, m Material) (*Tx, error) {

	var lockTime uint32
	if e.Offered {
		lockTime = e.Expiry.Uint32()
	}
	plan := SpendPlan(r, e.Tree(k), SecondLevelLeaf(e, hybrid), prevOut, 0,
		e.Amount, m)

	return Assemble(3, lockTime, []InputPlan{plan},
		[]TxOut{TxOutFor(r, k.SecondLevel(), e.Amount)})
}

// PtlcClaimTx builds the PTLC-claim transaction (PT12): version 3, lock
// time 0, one input that spends the offered PTLC output through its claim
// leaf (2 or 5) with sequence 0, and one output of the amount to the remote
// node's to_remote tree.
func PtlcClaimTx(r pqscript.Rule, k pqscript.CommitKeys, amount uint64,
	prevOut OutPoint, hybrid bool, m Material) (*Tx, error) {

	leaf := 2
	if hybrid {
		leaf = 5
	}
	plan := SpendPlan(r, k.OfferedPtlc(), leaf, prevOut, 0, amount, m)

	return Assemble(3, 0, []InputPlan{plan},
		[]TxOut{TxOutFor(r, k.ToRemote().Tree(), amount)})
}

// ClosingTx builds the cooperative closing transaction (CL1, CL3): one
// input that spends the funding output through leaf 0 while ECC leaves are
// enabled and leaf 1 otherwise. The version, lock time, sequence and
// outputs are parameters, as the spec takes them from elsewhere.
func ClosingTx(r pqscript.Rule, version, lockTime, sequence uint32,
	f pqscript.FundingKeys, funding OutPoint, value uint64, leaf int,
	m Material, outputs []TxOut) (*Tx, error) {

	plan := SpendPlan(r, f.Tree(), leaf, funding, sequence, value, m)

	return Assemble(version, lockTime, []InputPlan{plan}, outputs)
}

// ToLocalSweep builds the sweep of to_local or of a second-level output
// after the delay (document 3, section 6.2): one input with sequence
// to_self_delay through the delay leaf (0 or 2), and one output.
func ToLocalSweep(r pqscript.Rule, version, lockTime uint32,
	k pqscript.CommitKeys, prevOut OutPoint, value uint64, hybrid bool,
	m Material, out TxOut) (*Tx, error) {

	leaf := 0
	if hybrid {
		leaf = 2
	}
	coin := Coin{
		PrevOut:  prevOut,
		Value:    value,
		Tree:     k.ToLocal(),
		Leaf:     leaf,
		Sequence: k.ToSelfDelay.Uint32(),
		Material: m,
	}

	return SpendTx(r, version, lockTime, []Coin{coin}, []TxOut{out})
}

// ToRemoteSweep builds the sweep of to_remote, or of any output with that
// tree: one input through leaf 0 or 1, and one output.
func ToRemoteSweep(r pqscript.Rule, version, lockTime, sequence uint32,
	p pqscript.PaymentKeys, prevOut OutPoint, value uint64, hybrid bool,
	m Material, out TxOut) (*Tx, error) {

	leaf := 0
	if hybrid {
		leaf = 1
	}
	coin := Coin{
		PrevOut:  prevOut,
		Value:    value,
		Tree:     p.Tree(),
		Leaf:     leaf,
		Sequence: sequence,
		Material: m,
	}

	return SpendTx(r, version, lockTime, []Coin{coin}, []TxOut{out})
}

// AnchorPlan is the plan of an input that spends an anchor: an empty
// witness (CT9).
func AnchorPlan(prevOut OutPoint, sequence uint32, value uint64) InputPlan {
	return InputPlan{
		PrevOut:   prevOut,
		Sequence:  sequence,
		Spent:     AnchorOut(value),
		Witnesser: AnchorSpend{},
	}
}

// FeeChild builds the fee-paying child (FC3): version 3, the anchor and one
// wallet coin in, one output. The anchor input takes the coin's sequence.
func FeeChild(r pqscript.Rule, lockTime uint32, anchor OutPoint,
	anchorValue uint64, coin Coin, out TxOut) (*Tx, error) {

	plans := []InputPlan{
		AnchorPlan(anchor, coin.Sequence, anchorValue),
		coin.Plan(r),
	}

	return Assemble(3, lockTime, plans, []TxOut{out})
}
