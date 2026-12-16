---
title: The pqtx package
type: implementation
updated: 2026-12-16
sources: [docs/formal/chain/README.md, pqtx/doc.go, pqtx/tx.go, pqtx/sighash.go, pqtx/witness.go, pqtx/channel.go, pqtx/vectors_test.go, docs/formal/chain/PqChain/Tx/Channel.lean, docs/formal/chain/PqChain/Tx/Build.lean, testdata/vectors/tx.json]
---

# The pqtx package

`pqtx` builds the channel's transactions: the funding transaction, the
commitment, the HTLC and PTLC second-level transactions, the PTLC claim,
the cooperative close, the sweeps and the fee-paying child. Each builder
transcribes the Lean builder of the same name in `PqChain/Tx/Channel.lean`
and cites the rule it cites: the commitment's version, lock time and
sequence (CT1, CT2), its output order, trimming and anchor (CT3, CT4, CT9),
the second-level transactions (HT4 to HT6, PT11) and the claim (PT12).

Underneath are btclean's pieces, transcribed too: the BIP 144
serialization, the txid and the BIP 141 weight, the BIP 341 signature hash
with BIP 342's extension that the base layer signs, the satisfier that
turns a leaf of [package pqscript](pqscript.md) and some material into
witness items, and the assembler. Signing is behind a `Signer` interface,
Lean's keyring: one oracle per scheme and a hash type per key.

Two checks of the Lean satisfier are not made here, and `pqtx/doc.go` says
why. The satisfier does not verify the signatures the signer returns, and it
does not check the stack bound of 1,000 items, which no leaf of the
channel's trees comes near.

`TestTxVectors` runs 161 builder calls over nine channels, the toy
channel's three setups and six drawn from a seed, and compares each with
Lean: the same 38 refusals (a wrong preimage, a timeout one block early, a
final sequence, a delay not served, a zero delay), and for the 123
transactions built, the serialization byte for byte, the txid, the weight,
the virtual size and the signature hashes of 141 inputs under
`SIGHASH_DEFAULT` and `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`. Signatures are
the toy schemes of `PqChain/Tx/Tests.lean`, so a matching witness means
every signature hash in it matched. See
[the chain vectors page](chain-vectors.md).
`make goose` proves Go triples about the serializers: `appendBody`,
`SerializeNoWitness` and `Serialize` return btclean's transaction codecs,
`TxID` returns btclean's txid, and `Weight` and `VSize` return
`PqChain.Tx`'s weight (modulo 2^64) and virtual size. `Serialize` always
writes the marker and flag, so only the SegWit form is tied to a btclean
`Tx`. Since 2026-12-15 it also proves that `Assemble` returns what
btclean's `assemble` returns, that `SpendTx` and `FundingTx` return what
`PqChain.Tx.spendTx` and `fundingTx` return, and that `TxOutFor`,
`SpendPlan`, `Coin.Plan` and `FundingOut` return the Lean outputs and
plans. Those theorems take, as named hypotheses, what each tree's
`ScriptPubKey` returns and that each plan's witnesser returns what the
Lean plan's witness producer returns. The second, `WitnesserSpec`, is
false of `LeafSpend` on some spends, because `LeafWitness` is not the Lean
`leafWitness`: it does
not refuse an ECC leaf under a rule that disables ECC (Go's `Rule` has no
such field), does not check that the stack fits in 1,000 items, and does
not verify the signer's signatures. Its doc comment names these three
differences. The owner ruled on 2026-12-15 to keep Go's behaviour, adding
none of the three checks, and to prove a refinement, that Go returns the Lean witness when the Lean
function returns one and the signer's items are the material's signature
items. Since 2026-12-16 that refinement is proved
(`PqGoose/Tx/Witness*.lean`): `wpLeafWitness` states Go's loop as a pure
walk, `leafWitness_go` proves the walk returns the Lean witness whenever
the Lean function returns one, and `leafSpend_witnesserSpecOn` proves
`LeafSpend` meets `WitnesserSpecOn`, the witnesser hypothesis on the
spends that meet `SpendOk` (input index in range, spent scripts under 2^62
bytes), given a
signer that returns a sound keyring's signatures and a leaf that is not a
disabled ECC leaf. `wpSpendTxRepOn` and `wpFundingTxRepOn` take that
weaker hypothesis. The first hypothesis is proved of the trees
`pqscript`'s builders return: `treeAssume_of_treeRep` and
`fundingTreeSpec_of`, with corollaries of the `TxOutFor`, `SpendTx` and
`FundingTx` theorems that take `TreeRep` and `FundingKeysRep` in its place.
`Commitment.LockTime`, `Sequence`, `trimmed` and `AnchorValue` are proved
against PqChain's, `AnchorValue` for a dust limit at most 2^64 - 240.
Since 2026-12-16 `AnchorOut`, `AnchorPlan`, `Entry.Tree`,
`ObscuringFactor`, `SecondLevelTx`, `PtlcClaimTx`, `ClosingTx`,
`ToLocalSweep`, `ToRemoteSweep` and `FeeChild` are proved against
PqChain's builders of the same name. The anchor's empty witness is proved
outright; the leaf spends take the witnesser hypothesis above, as
`LeafSpendSpec`, which the refinement does not discharge: it asks for
every spend and for any tree under `TreeRep`.
`wpSigHash` proves `SigHash` returns
the value held in `ErrSigHash` (which `errors.New` makes non-nil, by the
package initialisation the proofs do not cover) exactly when btclean's BIP 341 preimage (no
annex, the BIP 342 extension of the leaf) is undefined, and otherwise its
`TapSighash` hash, for every hash type. The
commitment's `Ordered`, `Outputs`, `IndexOf` and `Tx` are not proved; the
vectors are their only tie
([The Go code](../../formal/chain/README.md#the-go-code)).
Unit tests cover what the vectors do not reach: the satisfier's signature,
preimage and lock rules, the assembler's refusals, the hash types BIP 341
leaves undefined, a balance equal to the dust limit, two entries ordered by
expiry, and the obscuring factor against BOLT 3's test vector. The other five
hash types are compared with nothing; the vectors carry only the two above.
