---
title: The chain vectors
type: implementation
updated: 2026-12-15
sources: [docs/formal/chain/README.md, docs/formal/chain/Vectors/Main.lean, docs/formal/chain/Vectors/Wire.lean, docs/formal/chain/Vectors/Script.lean, docs/formal/chain/Vectors/Tx.lean, docs/formal/chain/lakefile.toml, Makefile, testdata/vectors/wire.json, testdata/vectors/script.json, testdata/vectors/tx.json]
---

# The chain vectors

The Go packages [pqwire](pqwire.md), [pqscript](pqscript.md) and
[pqtx](pqtx.md) are tied to the [Lean package on btclean](../../formal/chain/README.md)
by vectors that Lean computes. `docs/formal/chain/Vectors` is a library of
that package, not a default target, whose `Main.lean` writes three files
under `testdata/vectors`:

| File | Inputs | What Lean computes |
|---|---|---|
| `wire.json` | Valid TLV streams of each message's schema and mutations of them, built from seed 1 | Whether the strict and the lenient decoder accept each input, and what the lenient one encodes back to |
| `script.json` | The toy channel's keys and twelve sets drawn from seed 2, under two rules | Every tree: each leaf's kind, script, leaf hash and proof, the root and the output script |
| `tx.json` | The toy channel's three setups and six channels drawn from seed 3 | Every builder call's transaction, or its refusal, with the txid, weight, virtual size and per-input signature hashes |

The emitter builds inputs and calls the package's own definitions: the
decoders of `PqChain.Wire`, the trees of `PqChain.Script` and the builders
of `PqChain.Tx`. It adds no claim of its own about which input is valid.
It runs under the interpreter, with `lake env lean --run`, so no native
build of mathlib is needed; one `make vectors-check` on an Apple M4 Max, under load from another build,
took 3 minutes 48 seconds of wall time and 57 seconds of user CPU.

`make vectors` rewrites the files. It is run on purpose, when a Lean
definition or the emitter changes, and never to make a Go test pass.
`make vectors-check` computes a fresh copy under
`docs/formal/chain/.lake/vectors-fresh` and fails if it differs from the
committed files, and `make chain` runs it after the build. So a change to
a Lean definition that the vectors depend on fails `make chain` until the
vectors are regenerated and the Go tests pass on them again.

What the vectors show is agreement on the inputs they hold: a sample, not a
proof. Some of the functions the vectors test are also proved, by Go
triples under named hypotheses
([The Go code](../../formal/chain/README.md#the-go-code)): since
2026-12-14 the `pqwire` decoders and `pqscript`'s `taggedHash`,
`TapBranchHash` and `Tree.Root`, and since 2026-12-15 the `pqwire`
encoders, `TapLeafHash`, `Leaf.Script` and every tree builder against
`PqChain.Script`'s leaves and outputs, `Tree.LeafHash`, `Tree.Proof`,
`pqtx`'s `TxOutFor`, `SpendPlan`, `Assemble`, `SpendTx`, `FundingTx` and
four `Commitment` methods (the spend builders under `WitnesserSpec`), and
`pqtx`'s serializers, `TxID`, `Weight` and `VSize` for the SegWit form,
and `pqtx.SigHash`, since 2026-12-16 `LeafWitness` (one way, on spends
that meet `SpendOk`) and the second-level, PTLC-claim, closing, sweep and
fee-child builders (under `LeafSpendSpec`), and the encoders and strict and lenient decoders of
all nine message TLV sets, and the whole `commitment_signed`.
For the rest, `Commitment.Ordered`, `Outputs`, `IndexOf` and
`Commitment.Tx`, the vectors are still the only check.
