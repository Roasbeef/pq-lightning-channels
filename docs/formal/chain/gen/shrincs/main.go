// Command shrincs writes the SHRINCS vectors that the Lean signer of the
// chain package must reproduce byte for byte. Each row is one key, made by
// the btcd shrincs module that go.mod pins from a fixed seed and a layout,
// and one signature it makes. The rows cover the two layouts the
// specification prescribes, layouts made with Join, the layout of a key with
// closing leaves as package pqsig builds it, and keys with one path
// disabled.
//
// The program exists so that the Lean model of btcd's layouts is checked
// against btcd itself and not only against the SHRINCS reference, which has
// neither Join nor one-sided keys. Run it with make chain-vectors; make
// chain fails if its output differs from the committed file.
//
// Every layout here is small, because the Lean signer builds a key's whole
// tree from its seed on each run. A row signs on the stateless path only
// where it adds something, since a stateless signature costs the Lean signer
// far more than a stateful one.
package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"strings"

	"github.com/btcsuite/btcd/shrincs"
	"github.com/roasbeef/pq-lightning-channels/pqsig"
)

// row is one vector: a key and a signature it made.
type row struct {
	// name says what the row covers.
	name string

	// mode is "both", "stateful-only" or "stateless-only".
	mode string

	// seed is the 48-byte seed the key is derived from.
	seed []byte

	// tree is btcd's serialization of the key's layout.
	tree []byte

	// pub is the 48-byte public key.
	pub []byte

	// msg and ctx are what was signed.
	msg, ctx []byte

	// counter is the state counter, or -1 for a stateless signature.
	counter int64

	// sig is the signature.
	sig []byte
}

// seedOf returns a fixed 48-byte seed: the SHA-256 of the label, followed by
// the first 16 bytes of the SHA-256 of that digest.
func seedOf(label string) []byte {
	a := sha256.Sum256([]byte(label))
	b := sha256.Sum256(a[:])

	return append(a[:], b[:16]...)
}

// msgOf returns a fixed 32-byte message.
func msgOf(label string) []byte {
	m := sha256.Sum256([]byte("message/" + label))
	return m[:]
}

// must panics on an error. The inputs are fixed, so an error is a bug in
// this program or a change in the library.
func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}

	return v
}

// sign returns a row for key sk signing with the given counter, or on the
// stateless path when counter is negative.
func sign(name, mode string, seed []byte, sk *shrincs.PrivateKey,
	counter int64, ctx []byte) row {

	msg := msgOf(name)

	var opts []shrincs.SignOption
	if counter >= 0 {
		opts = append(opts, shrincs.WithStateCounter(uint64(counter)))
	}
	sig := must(sk.Sign(msg, ctx, opts...))

	pk := sk.PubKey()
	if !shrincs.Verify(msg, sig, ctx, pk) {
		panic("signature does not verify: " + name)
	}

	return row{
		name: name, mode: mode, seed: seed,
		tree: sk.Tree().Serialize(), pub: pk.Serialize(),
		msg: msg, ctx: ctx, counter: counter, sig: sig,
	}
}

func main() {
	ctx := []byte(pqsig.Context)
	var rows []row

	// The two prescribed layouts, signing at every stateful leaf.
	balanced := must(shrincs.Balanced(2))
	seed := seedOf("balanced-2")
	sk := must(shrincs.GenerateKey(seed, balanced))
	for c := range int64(4) {
		rows = append(rows, sign(
			fmt.Sprintf("balanced-2/%d", c), "both", seed, sk, c, ctx,
		))
	}

	unbalanced := shrincs.Unbalanced(3)
	seed = seedOf("unbalanced-3")
	sk = must(shrincs.GenerateKey(seed, unbalanced))
	for c := range int64(4) {
		rows = append(rows, sign(
			fmt.Sprintf("unbalanced-3/%d", c), "both", seed, sk, c,
			nil,
		))
	}

	// Two stateless signatures from the balanced key: one asked for with
	// no counter, and one with counter 4, past the last leaf, where Sign
	// falls back to the stateless path.
	seed = seedOf("balanced-2")
	sk = must(shrincs.GenerateKey(seed, balanced))
	rows = append(rows, sign("balanced-2/stateless", "both", seed, sk, -1,
		ctx))
	rows = append(rows, sign("balanced-2/past-last", "both", seed, sk, 4,
		ctx))

	// Joined layouts. The first is the closing-leaf layout of pqsig with
	// two commitment levels and three closing leaves; the second puts a
	// balanced tree on the right; the third nests a join on each side.
	closing := must(shrincs.Join(balanced, shrincs.Unbalanced(2)))
	seed = seedOf("join-closing")
	sk = must(shrincs.GenerateKey(seed, closing))
	for c := range int64(7) {
		rows = append(rows, sign(
			fmt.Sprintf("join-closing/%d", c), "both", seed, sk, c,
			ctx,
		))
	}

	right := must(shrincs.Join(shrincs.Unbalanced(1), must(shrincs.Balanced(1))))
	seed = seedOf("join-right")
	sk = must(shrincs.GenerateKey(seed, right))
	for c := range int64(4) {
		rows = append(rows, sign(
			fmt.Sprintf("join-right/%d", c), "both", seed, sk, c,
			nil,
		))
	}

	nested := must(shrincs.Join(
		must(shrincs.Join(shrincs.Unbalanced(0), shrincs.Unbalanced(1))),
		must(shrincs.Join(must(shrincs.Balanced(1)), shrincs.Tree{})),
	))
	seed = seedOf("join-nested")
	sk = must(shrincs.GenerateKey(seed, nested))
	for c := range int64(6) {
		rows = append(rows, sign(
			fmt.Sprintf("join-nested/%d", c), "both", seed, sk, c,
			ctx,
		))
	}

	// A key with closing leaves as pqsig makes it: a commitment leaf and
	// both closing leaves, through pqsig's own signing functions.
	seed = seedOf("pqsig-closing")
	signer := must(pqsig.GenerateKeyWithClosing(seed, 2, 2))
	pub := signer.PublicKey()
	pqTree := must(shrincs.Join(balanced, shrincs.Unbalanced(1)))
	for _, c := range []int64{0, 3} {
		var digest [32]byte
		copy(digest[:], msgOf(fmt.Sprintf("pqsig-closing/%d", c)))
		sig := must(signer.Sign(uint64(c), digest))
		rows = append(rows, row{
			name: fmt.Sprintf("pqsig-closing/%d", c), mode: "both",
			seed: seed, tree: pqTree.Serialize(), pub: pub[:],
			msg: digest[:], ctx: ctx, counter: c, sig: sig,
		})
	}
	for i := range uint8(2) {
		name := fmt.Sprintf("pqsig-closing/closing-%d", i)
		var digest [32]byte
		copy(digest[:], msgOf(name))
		sig := must(signer.SignClosing(i, digest))
		rows = append(rows, row{
			name: name, mode: "both", seed: seed,
			tree: pqTree.Serialize(), pub: pub[:], msg: digest[:],
			ctx: ctx, counter: 4 + int64(i), sig: sig,
		})
	}

	// One-sided keys. A stateful-only key with the closing layout signs
	// at every leaf; a stateless-only key signs once.
	seed = seedOf("stateful-only")
	sk = must(shrincs.GenerateStatefulKey(seed, closing))
	for _, c := range []int64{0, 3, 4, 6} {
		rows = append(rows, sign(
			fmt.Sprintf("stateful-only/%d", c), "stateful-only",
			seed, sk, c, ctx,
		))
	}

	// Deeper leaves, on stateful-only keys so that the Lean signer does
	// not compute an SLH-DSA root. A join with a chain of 12 on the right
	// has leaves 13 deep, whose index takes two bytes. A balanced tree of
	// depth 11 is deeper than the 10 levels btcd's node computation
	// handles without splitting the tree.
	deep := must(shrincs.Join(shrincs.Unbalanced(0), shrincs.Unbalanced(12)))
	seed = seedOf("join-deep")
	sk = must(shrincs.GenerateStatefulKey(seed, deep))
	for _, c := range []int64{0, 1, 11, 12, 13} {
		rows = append(rows, sign(
			fmt.Sprintf("join-deep/%d", c), "stateful-only", seed,
			sk, c, ctx,
		))
	}

	seed = seedOf("balanced-11")
	sk = must(shrincs.GenerateStatefulKey(seed, must(shrincs.Balanced(11))))
	for _, c := range []int64{0, 2047} {
		rows = append(rows, sign(
			fmt.Sprintf("balanced-11/%d", c), "stateful-only", seed,
			sk, c, ctx,
		))
	}

	seed = seedOf("stateless-only")
	sk = must(shrincs.GenerateStatelessKey(seed))
	rows = append(rows, sign("stateless-only", "stateless-only", seed, sk,
		-1, ctx))

	var b strings.Builder
	b.WriteString("# SHRINCS vectors from btcd's shrincs module, written " +
		"by docs/formal/chain/gen/shrincs.\n")
	b.WriteString("# name,mode,seed,tree,pubkey,msg,ctx,counter,sig\n")
	for _, r := range rows {
		counter := "-"
		if r.counter >= 0 {
			counter = fmt.Sprint(r.counter)
		}
		fmt.Fprintf(&b, "%s,%s,%s,%s,%s,%s,%s,%s,%s\n", r.name,
			r.mode, hex.EncodeToString(r.seed),
			hex.EncodeToString(r.tree), hex.EncodeToString(r.pub),
			hex.EncodeToString(r.msg), hex.EncodeToString(r.ctx),
			counter, hex.EncodeToString(r.sig))
	}

	if _, err := os.Stdout.WriteString(b.String()); err != nil {
		panic(err)
	}
}
