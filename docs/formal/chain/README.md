# Lean on btclean: the channel's codecs, trees, transactions and state machine

This directory is a Lean 4 package, `pqchain`, whose library `PqChain` holds
the specification of this repository's channel type on top of
[btclean](https://github.com/Roasbeef/btclean), a Lean model of Bitcoin with
verified serialization and a script language, LeanScript. It has eight layers:
five present since 2026-12-12, and since 2026-12-14 `PqChain.Ecc`, which takes
P-521 from [libp521](https://github.com/Roasbeef/libp521) ([see its
section](#p-521-from-libp521-verification-adaptor-signatures-musig2-and-keys)),
`PqChain.Chain`, and `PqChain.Know`, which says [what each party
knows and that it has a step](#what-each-party-knows-and-that-a-step-exists)
for every output of a published commitment. `PqChain.Wire` is the fields of the channel's
messages as codecs with round-trip and canonicality laws, and theorems about
the size of `commitment_signed`. `PqChain.Script` and `PqChain.Tx` are the
output trees and the transactions, which have [their own
section](#the-output-trees-and-the-transactions). `PqChain.Props` is [what
every accepted spend of each output
contains](#the-channels-on-chain-properties), `PqChain.Flow` is [the
channel's life as a state machine](#the-channel-as-a-state-machine), and
`PqChain.Chain` is [the channel on a chain](#the-channel-on-a-chain) of
blocks that btclean's consensus model accepts. [`PqChain.Pair`](#two-nodes)
joins two ledger models by a network and proves the turn protocol's
properties between them. The
sections before the one on the output trees are about `PqChain.Wire`.
[`PqChain.Shrincs`](#shrincs), since 2026-12-14, puts btclean's SHRINCS
signer and verifier under the others: the sizes they take as arguments, the
closing-leaf checks of `pqsig`, vectors from btcd's Go and a run of the
channel with real SHRINCS signatures.

For how this package sits beside the spec, the other Lean project, the TLA+
and P models and the Go code, and for what none of them covers, start at
[the formal README](../README.md).

It is separate from the other Lean project, [`../lean`](../lean/README.md),
which models the leaf-reuse rule and the ledger, has no dependency, and uses a
different toolchain. That project imports nothing from this one. Since
2026-12-12 this one builds the ledger model's modules from their sources in
`../lean`, under its own toolchain, for `PqChain.Flow`: see [the channel as a
state machine](#the-channel-as-a-state-machine).

Nothing here is about the channel type's security, and nothing here proves it
secure. The theorems of `PqChain.Wire` are about encodings: that a decoder
accepts exactly the encodings an encoder produces, and how many bytes they
take. The theorems of the other layers are about which witnesses a model of
the base-layer rule accepts, what those witnesses contain, and a state machine
over the transactions. The base layer is a proposal with no BIP text. No
theorem concludes that a signature cannot be forged, and no axiom says so.
The theorems of `PqChain.Know.Exclusive` take it as a named hypothesis,
`NoForgeryP521` or `NoForgeryShrincs`, in their statements. P-521
verification is libp521's executable verifier in `PqChain.Ecc`, and SHRINCS
is btclean's transcription in `PqChain.Shrincs`. The layers before those two
take signature verification as a parameter, and in them no key is checked
to be a point.

## Building it

`make chain` from the repository root runs `lake exe cache get` and then
`lake build` in this directory, and fails if a proof uses `sorry` or if the
axiom audit changes. It then checks that `data/shrincs.csv` is what
`gen/shrincs` prints and runs `lake exe pqchain-shrincs` (see
[SHRINCS](#shrincs)). It is not part of `make check`. By hand:

```sh
cd docs/formal/chain
lake exe cache get   # fetch mathlib's build cache; without it mathlib builds from source
lake build
lake exe pqchain-shrincs data/shrincs.csv
```

| Pin | Value |
|---|---|
| Toolchain | `leanprover/lean4:v4.34.1`, btclean's |
| btclean | `https://github.com/Roasbeef/btclean.git` at `79d6c2a6864491799cf9309040c455bb70215169`, the head of btclean pull request 64 (SHRINCS layouts), on `master` at `97e96c71` |
| mathlib | `v4.34.1`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, through btclean |
| libp521 | `https://github.com/Roasbeef/libp521.git` at `b14f9b7194f038236ec570092e85e9f7ea1f81bc`, its `lean` directory, on the same toolchain and mathlib. The sync rule is in [its section](#libp521) |

btclean's manifest also requires Perennial and Iris, so Lake clones them.
`make chain` does not build them: only the Goose proofs of
[the Go code](#the-go-code) import them, and `make goose` builds those.

Run on 2026-12-12 on arm64 macOS, from a fresh `git clone` of the branch with
mathlib's cache files already in `~/.cache/mathlib` from earlier runs:
`lake exe cache get` followed by `lake build` exited 0 after 1 minute 53
seconds of wall time, most of it cloning the dependencies, and the build's last
line was `Build completed successfully (845 jobs).` A machine without the
cache files downloads mathlib's cache first, which was not timed. Once the
dependencies are in place, `make chain` after a change to one module took 13
seconds of wall time.

On 2026-12-14, with libp521 added and its dependencies already fetched,
`make chain` exited 0 and the build's last line was `Build completed
successfully (3227 jobs).` Most of the new jobs are the mathlib modules
libp521 imports, which come from mathlib's cache.


On 2026-12-14, with the chain layer, one run of `make chain` on arm64
macOS, with the dependencies and most of the package already built in that
worktree, exited 0 after 80 seconds of wall time, and the build's last line
was `Build completed successfully (2301 jobs).`

On 2026-12-14, with `PqChain.Know`, one run of `make chain` on arm64 macOS,
with the dependencies and most of the package already built in that
worktree, exited 0 after 3 minutes 16 seconds of wall time, and the build's
last line was `Build completed successfully (3357 jobs).` The run of
`PqChain/Know/Run.lean` alone, with `lake env lean`, took 15 seconds.

## Vectors for the Go packages

`Vectors/` is a library of this package that is not a default target, so
`lake build` does not build it. `Vectors/Main.lean` computes test vectors
for the Go packages `pqwire`, `pqscript` and `pqtx` from this package's own
decoders, trees and transaction builders, from fixed seeds, and writes them
under `testdata/vectors` at the repository root. `make vectors` runs it
with `lake env lean --run`, under the interpreter, and `make vectors-check`,
which `make chain` runs last, fails if the committed files are stale. A
change to a definition the vectors depend on therefore fails `make chain`
until `make vectors` is run and the Go tests pass on the new files. The
emitter only builds inputs and calls the definitions; it changes nothing in
`PqChain`. See [the chain vectors page](../../wiki/implementation/chain-vectors.md).

## The Go code

`PqGoose` is a library of this package, not a default target, that proves
Go triples about the Go packages `pqwire`, `pqscript`, `pqtx` and `ledger`: that the
function Goose translated from the Go source returns what a definition of
this package, of btclean, or of the Lean ledger model `PqChannels.Ledger`
returns. The proofs are checked by the same kernel
that checks those definitions, with no second workspace and no replay
between kernels. The approach and the Perennial commit are btclean's
(`Verification/Btcd` in btclean): Perennial
`4b18a8f4bb14e57a2eec31007f881afa45711f2e`, the commit btclean's manifest
pins, gives the translator, the Go semantics and the standard library
models.

`gen/goose` writes the snapshot: Goose's translation of the four packages
under `PqGoose/Code` and proofgen's struct instances under
`PqGoose/GeneratedProof`, verbatim. `make goose` runs it first in check
mode, so the gate fails if the snapshot is older than the Go source, and
`make goose-snapshot` rewrites it on purpose. Of `pqtx`, the serializers,
`TxID`, `Weight` and `VSize` are proved, and since 2026-12-15 `SigHash` and the builders
`TxOutFor`, `SpendPlan`, `Assemble`, `Coin.Plan`, `SpendTx`, `FundingOut`
and `FundingTx`, under named hypotheses about the trees and witnessers they
are given, and since 2026-12-16 the other builders and `LeafWitness`, as
below. The
ledger and `pqtx` translated as they are, with no Go rewritten for this
change.

### What is proved

| Theorem | Go function | Statement |
|---|---|---|
| `wpReadBigSize` | `pqwire.ReadBigSize` | Given read access to a slice of `bs`, returns the value and the rest with a nil error exactly when `PqChain.Wire.BigSize.decode` returns them, and a non-nil error exactly when it returns nothing. Which error is not stated. |
| `wpReadRecord` | `pqwire.ReadRecord` | Returns a record and the rest with a nil error exactly when btclean's `Codec.decode` of `PqChain.Wire.TlvRecord` returns them, type for type and value for value, and a non-nil error otherwise. |
| `wpDecodeStream` | `pqwire.DecodeStream` | Returns the records with a nil error exactly when `PqChain.Wire.TlvStream.decode` returns a stream, in order and value for value, and a non-nil error exactly when it returns nothing. |
| `wpAppendBigSize` | `pqwire.AppendBigSize` | Appends `PqChain.Wire.BigSize.encode n`. `bigSize_one` to `bigSize_eight` give its four widths as Go's big-endian bytes. |
| `wpAppendRecord` | `pqwire.AppendRecord` | Appends the record codec's encoding of the Lean record the Go record holds. |
| `wpEncodeStream` | `pqwire.EncodeStream` | Given read access to the Go records, returns their encodings one after another. It does not check their order; for strictly increasing types this is `PqChain.Wire`'s stream encoding. |
| `wpEncodeDecodeStream` | `EncodeStream`, then `DecodeStream` | For records with strictly increasing types, decoding the encoded stream returns the nil error and Go records holding the same Lean records, in order. This is the stream layer the message codecs use, run through the two Go functions. |
| `wpReadSet` | `pqwire.readSet` | Returns the stream's records with a nil error exactly when `readSetL` does: `TlvStream.decode`, then, if lenient, an error on an unknown even type and otherwise the known records. `decode_eq_readSetL` and `decodeLenient_eq_readSetL` show `Schema.decode` and `Schema.decodeLenient` are `readSetL` followed by `ofList`, the schema's `ofRecords` and its canonical check. |
| `wpSameRecords`, `wpCheckCanonical` | `pqwire.sameRecords`, `checkCanonical` | `sameRecords` returns whether the two record lists hold the same Lean records; `checkCanonical` returns nil exactly when they do. |
| `wpLookup`, `wpRequired`, `wpRequiredFixed` | `pqwire.lookup`, `required`, `requiredFixed` | Return the first record of the type, its value, and its value if it has the fixed length (`fixedLookup`), with a non-nil error otherwise. `lookup_fixed` ties `fixedLookup` to `Field.lookup` of a fixed-size byte string. |
| `wpDecodeWith` | `pqwire.decodeWith` | Given that `known` holds the schema's types and the `read` closure meets `ReadSpec` (from a resource `P`, it returns an error when the schema's `ofRecords` fails, and otherwise the records of what it read and `Q` of it), returns nil and `Q r` exactly when `decodeBy S lenient` returns `r`, and a non-nil error when it returns `none`. |
| `wpShutdownEncode` | `pqwire.(*ShutdownTlvs).Encode` | For a struct holding a Lean `ShutdownTlvs` (`ShutdownRep`, read-only), returns `ShutdownTlvs.schema.encode r`. `wpShutdownRecords` gives its records. |
| `wpShutdownFromRecords` | `(*ShutdownTlvs).fromRecords` | Meets `ReadSpec` for `ShutdownTlvs.schema`, from ownership of the struct; on success the struct holds what `ofRecords` returns and is given back read-only. |
| `wpDecodeShutdownTlvs`, `wpDecodeShutdownTlvsLenient` | `DecodeShutdownTlvs`, `DecodeShutdownTlvsLenient` | Return the nil error and a struct holding `r` exactly when `ShutdownTlvs.schema.decode`, respectively `decodeLenient`, returns `r`, and a non-nil error when it returns `none`. `wpDecodeShutdownTlvsBy` is the shared `decodeShutdownTlvs`. |
| `wpChannelReadyEncode`, `wpChannelReadyFromRecords`, `wpDecodeChannelReadyTlvs`, `wpDecodeChannelReadyTlvsLenient` | `(*ChannelReadyTlvs).Encode`, `fromRecords`, `DecodeChannelReadyTlvs`, `DecodeChannelReadyTlvsLenient` | As for `shutdown`: the encoder returns `ChannelReadyTlvs.schema.encode r`, and the strict and lenient decoders return the nil error and a struct holding `r` exactly when `schema.decode`, respectively `decodeLenient`, returns `r`. |
| `wpPswnEncode`, `wpPswnDecode`, `wpP521KeysEncode`, `wpP521KeysDecode`, `wpPqKeysEncode`, `wpPqKeysDecode` | `PartialSigWithNonce`, `P521ChannelKeys` and `PqChannelKeys`: `encode` and their decoders | The encoders return btclean's `Codec.encode` of the Lean value the struct holds (`PswnRep`, `P521KeysRep`, `PqKeysRep`); the decoders return the nil error and such a struct exactly when `WholeCodec.decode` of `PqChain.Wire` returns a value, and a non-nil error when it returns `none`. The `Ptr` forms are the pointer-receiver calls the sets make, and the `U8` forms state the decoders on a record's bytes. |
| `wpEncodeFundingNonces`, `wpDecodeFundingNonces` | `encodeFundingNonces`, `decodeFundingNonces` | For a nonce list the Lean `BList FundingNonce` holds (so fewer than 2^16 entries), the encoder returns `encodeMany` of it and the nil error. The decoder returns the nil error and entries holding the list exactly when `WholeCodec.decode` of `BList FundingNonce` returns one, and a non-nil error otherwise. |
| `wpOptPswn`, `wpOptHc`, `wpOptPs`, `wpOptHce`, `wpAppendPswn`, `wpAppendHc`, `wpAppendPs`, `wpAppendHce`, `wpHcEncode`, `wpHceEncode` | the closing sets' optional-field readers and append helpers, and the hybrid closer and closee sets' `encode` | Each reader returns the nil error and a nil pointer or a pointer to a value holding the field exactly when `Field.lookupOpt` returns `some`, and a non-nil error when it returns `none`. Each append helper appends `Field.recordOpt` of the field. `hc_decode` and `hce_decode` state the Lean decoders of the hybrid sets: 200, respectively 66, bytes, then a SHRINCS signature to the end. |
| `wpValidShrincsLen`, `wpNewShrincsSig` | `ValidShrincsLen`, `NewShrincsSig` | `ValidShrincsLen(n)` is `ShrincsSig.ValidLen n`. `NewShrincsSig` keeps its input with the nil error exactly when `ShrincsSig.decodeBare` accepts the bytes, and returns a non-nil error otherwise. |
| `wpRevokeEncode`, `wpOpenEncode`, `wpFundEncode`, `wpReestEncode`, `wpCcEncode`, `wpCsEncode` and the decoders `wpDecodeRevokeAndAckTlvs`, `wpDecodeOpenChannelTlvs`, `wpDecodeFundingCreatedTlvs`, `wpDecodeChannelReestablishTlvs`, `wpDecodeClosingCompleteTlvs`, `wpDecodeClosingSigTlvs` with their `Lenient` forms | the `revoke_and_ack`, `open_channel` (and `accept_channel`), `funding_created` (and `funding_signed`), `channel_reestablish`, `closing_complete` and `closing_sig` sets | As for `shutdown`, each against its `PqChain.Wire` schema, with `RevokeRep`, `OpenRep`, `FundRep`, `ReestRep`, `CcRep` and `CsRep` relating the structs. `wpXRecords` and `wpXFromRecords` are the steps. `wpReestFromRecords` starts from a struct whose `TurnUnfinished` is false, as the decoder's `new` gives, because `fromRecords` sets the flag only when the record is present. |
| `wpPreSigEncode`, `wpDecodePreSig`, `wpEncodePreSigs`, `wpDecodePreSigs` | `PreSig.encode`, `decodePreSig`, `encodePreSigs`, `decodePreSigs` | For a struct holding a Lean `PreSig` (`PreSigRep`), the encoder returns btclean's `Codec.encode` of it. `decodePreSig` reads one pre-signature as `Codec.decode` does. The list encoder returns `encodeMany` of the list and the nil error; the list decoder returns the nil error and entries holding the list exactly when `WholeCodec.decode` of `BList PreSig` returns one, and a non-nil error otherwise. |
| `wpEncodeShrincsSigs`, `wpDecodeShrincsSigs` | `encodeShrincsSigs`, `decodeShrincsSigs` | The same for the list of SHRINCS signatures (`ShRep`), each a 2-byte length and the bytes, against `BList ShrincsSig`. |
| `wpEncodeSigs`, `wpDecodeSigs`, `wpCheckShape` | `encodeSigs`, `decodeSigs`, `checkShape` | For a shape `ks` (fewer than 2^16 kinds, given to Go as `htlcKindByte` of each), the encoder of entries holding a Lean `SigTuple ks` (`HtlcRep`: a plain 132-byte signature with kind 0 or a pre-signature with kind 1) returns `Codec.encode` of the tuple. The decoder returns the nil error and such entries exactly when `decodeExact` of `SigTuple ks` returns a tuple, and a non-nil error otherwise. `checkShape` returns nil exactly when the entries' kinds are the shape's. |
| `wpCsigEncode`, `wpCsigFromRecords`, `wpDecodeCommitmentSignedTlvs`, `wpDecodeCommitmentSignedTlvsLenient` | the `commitment_signed` set | As for `shutdown`, against `CommitmentSignedTlvs.schema shape`, with `CsigRep` relating the struct for the shape. `wpCsigRecords` gives the records: the seven required ones, then the two claim lists, each left out when empty as `Field.optRecord` leaves it out. `wpCsigFromRecords` starts from the zero struct and reads an absent claim list as the empty list, as `Field.lookupList` does. `wpCsigDecodeBy` is the shared `decodeCommitmentSignedTlvs`. |
| `wpCsMsgEncode`, `wpDecodeCommitmentSigned` | `(*CommitmentSigned).Encode`, `DecodeCommitmentSigned` | The encoder returns `WholeCodec.encode` of the Lean `CommitmentSigned shape` the struct holds (`CsMsgRep`): `toWire`, then the type 132, the channel id, the signature, a zero `num_htlcs` and the stream. The decoder returns the nil error and a fresh struct holding `m` exactly when `WholeCodec.decode` returns `m`, which runs the header codec, `ofWire`'s checks of the type and `num_htlcs`, and the strict stream decoder, and a non-nil error when it returns `none`. `msg_decode_short` and `msg_decode` state the Lean decoder on input shorter than 100 bytes and on a 100-byte header. |
| `wpTaggedHash` | `pqscript.taggedHash` | Returns btclean's `taggedHash` of the tag and the message's bytes, for a message under 2^63 - 64 bytes. |
| `wpTapBranchHash` | `pqscript.TapBranchHash` | Returns btclean's `tapBranchHash` of the two arrays' bytes. `bytesLe_iff` shows Go's byte order, which Perennial's proved `bytes.Compare` uses, is btclean's `bytesLe`. |
| `wpSubtree` | `pqscript.Tree.subtree` | For a range of leaves and a negative target, as `Root` passes, returns `rootRange` of the leaf hashes over the range, and the path it was given. |
| `wpRoot` | `pqscript.Tree.Root` | For a tree of `n` leaves, `1 ≤ n < 2^62`, returns `rootRange` of the leaf hashes over all of them. |
| `rootRange_balanced` | none | `rootRange` of the TapLeaf hashes of leaves `0` to `n - 1` is the root of btclean's `TapTree.balanced` of those leaves, the shape a `merkleroot` block of `PqChain.Script` builds. |
| `wpAppendCompactSize` | `pqscript.appendCompactSize` | Appends btclean's `CompactSize.encode n`; `compactSize_one` to `compactSize_eight` give its four widths. |
| `wpTapLeafHash` | `pqscript.TapLeafHash` | For a script under 2^62 bytes, returns btclean's `tapLeafHash` of the version and the script's bytes. |
| `wpLeafScript` | `pqscript.Leaf.Script` | Given the leaf's requirements, each held by `ReqRep` (kind, key or digest, lock value), returns `leafScript rs`: btclean's `encodeTokens` of the tokens `PqGoose/Script/LeafPure.lean` lists for each requirement kind. `wpAppendPush`, `wpScriptNum`, `wpAppendNum` and `wpAppendSizedHash` are its steps. |
| `wpLeafHash` | `pqscript.Tree.LeafHash` | Returns `tapLeafHash` of the leaf's version and `leafScript` of its requirements, for scripts under 2^62 bytes. It discharges the `LeafHashSpec` hypothesis of `wpSubtree` and `wpRoot`. |
| `wpRootLeaves` | `pqscript.Tree.Root` | `wpRoot` with `wpLeafHash` in place of the hypothesis: for `1 ≤ n < 2^62` leaves, the root over their TapLeaf hashes. `rootLeaves_balanced` makes it the root of btclean's `TapTree.balanced` of the leaves. |
| `wpProof` | `pqscript.Tree.Proof` | For fewer than 2^56 leaves and an index in range, returns btclean's `MerkleProof.encode` of the leaf's version and `pathRange` of the leaf hashes: the rule BL8 proof, the version byte then the sibling hashes leaf first. `proofLeaves_balanced` makes the path btclean's `TapTree.paths` of the balanced tree. `wpSubtreePath` is the recursion. |
| `leafScript_fundingEcc` to `leafScript_claimHybrid` | none | Since 2026-12-15. For each of the 18 leaf shapes of `trees.go`, and every key, hash, delay and expiry, `leafScript` of the requirements the Go builder puts in the leaf is the `script` of the matching `PqChain.Script` leaf (`fundingEcc`, `delayHybrid`, `claimEcc` and so on), by `rfl`. `PqGoose/Script/LeavesPure.lean`. |
| `funding_matches` to `receivedPtlc_matches`, `*_small` | none | For each output, the Go builder's requirement lists and leaf kinds give the output's leaves in order, and its tree is `TapTree.balanced` of them (`Matches`); every leaf script is under 2^62 bytes. |
| `wpFundingKeysTree`, `wpPaymentKeysTree`, `wpToLocal`, `wpSecondLevel`, `wpRevokeEcc`, `wpRevokeHybrid`, `wpOfferedHtlc`, `wpReceivedHtlc`, `wpOfferedPtlc`, `wpReceivedPtlc` | the builders of `pqscript/trees.go` | Since 2026-12-15. Given `FundingKeysRep`, `PaymentKeysRep` or `CommitKeysRep` (the Go keys hold PqChain's bytes, the delay its value), and for the HTLC builders that the payment hash holds `h` and the expiry `e`, return a `Tree` whose leaves slice, held read-only, holds leaves of the PqChain kinds with those requirement lists (`LeavesOf`), in PqChain's order; the two revocation helpers return the one leaf (`LeafOf`). |
| `wpFundingKeysTreeRep` to `wpReceivedPtlcTreeRep` | the same builders | The returned tree is the PqChain output: `TreeRep tv d` for `f.output`, `p.output`, `k.toLocalOutput`, `k.secondLevel`, `k.offeredHtlc h`, `k.receivedHtlc h e`, `k.offeredPtlc` and `k.receivedPtlc e`. |
| `wpToRemote`, `toRemote_rep` | `pqscript.CommitKeys.ToRemote` | Returns the payment keys of `RemotePayment` and `RemotePqPayment`, which stand for `k.toRemote` under `CommitKeysRep`, so `wpPaymentKeysTreeRep` gives its tree. |
| `wpRootTreeRep`, `wpScriptPubKeyTreeRep` | `pqscript.Tree.Root`, `Tree.ScriptPubKey` | For a tree that is `d` (`TreeRep tv d`) and a Go `Rule` with btclean's leaf and witness versions (`RuleRep`), return `d.root rule` and `d.scriptPubKey rule`, PqChain's root and output script, for leaf scripts under 2^62 bytes, which the `*_small` lemmas give for every output above. |

The `pqtx` triples relate Go values to btclean's transaction types through
the representation predicates below, and state results through btclean's
codecs (`PqGoose/Tx/CodecPure.lean` unfolds them field by field).

| Theorem | Go function | Statement |
|---|---|---|
| `wpTxAppendCompactSize`, `wpAppendVarBytes` | `pqtx.appendCompactSize`, `appendVarBytes` | Append btclean's `CompactSize.encode`, and a length-prefixed byte string as btclean's script codec writes it. |
| `wpAppendOutPoint`, `wpAppendTxOut` | `appendOutPoint`, `appendTxOut` | Append `Codec.encode` of the outpoint and the output the Go value holds. |
| `wpAppendBody` | `Tx.appendBody` | Appends `Codec.encode` of the body's input and output vectors. |
| `wpSerializeNoWitness` | `Tx.SerializeNoWitness` | Returns `Codec.encode` of the `TxBody`. |
| `wpTxID` | `Tx.TxID` | Returns btclean's `TxBody.txid`. |
| `wpSerialize`, `wpSerializeSegwit` | `Tx.Serialize` | Returns the BIP 144 bytes of the body and the witness stacks; for a `Tx.segwit`, `Codec.encode` of it. |
| `wpWeightSegwit`, `wpVSizeSegwit` | `Tx.Weight`, `Tx.VSize` | Return `PqChain.Tx.weight` modulo 2^64 and `PqChain.Tx.vsize` of a `Tx.segwit`. |
| `wpTxTaggedHash`, `wpValidHashType` | `pqtx.taggedHash`, `validHashType` | Return btclean's `taggedHash` of the tag and the message, and btclean's `isValidHashType`. |
| `wpSigHash` | `pqtx.SigHash` | For a `Tx` held by `TxBodyRep`, spent outputs held by `SpentRep`, an index, a hash type and a leaf hash, **returns the value held in `ErrSigHash` when `sigHashPreimage` is `none`, and otherwise the nil error and btclean's `taggedHash "TapSighash"` of its bytes**. `sigHashPreimage` is btclean's `Sighash.Taproot.preimage` with no annex and the BIP 342 extension of the leaf (key version 0, code separator position 0xffffffff), and `none` for a negative index. `PqGoose/Tx/SigHashPure.lean` gives each case in which it is `none` and `preimage_layout`, its bytes in the order Go appends them. |

Since 2026-12-15 the builders that assemble a transaction are proved too, in
`PqGoose/Tx/Build.lean`, `Assemble.lean` and `Spend.lean`. Their results are
stated through the same predicates and the Lean builders of `PqChain.Tx`.
They read a tree only through `ScriptPubKey` and a witness only through the
plan's `Witnesser`, and both are hypotheses (`TreeAssume`, `WitnesserSpec`
below), so these theorems hold for any Go tree and witnesser that meet them.
`PqGoose/Tx/Join.lean` proves `TreeAssume` and `FundingTreeSpec` of the
trees PR 67's builders return, and states the `Rep` corollaries without
them; `WitnesserSpec` stays a hypothesis. `PqGoose/Tx/Commit.lean` proves
the commitment's methods that read only its numbers. Since 2026-12-16
`PqGoose/Tx/Builders2.lean`, `Builders2Tx.lean` and `Commit2.lean`, in the
namespace `PqGoose.Builders2`, prove the anchor, `Entry.Tree`, the
second-level, claim, closing, sweep and fee-child builders, and
`ObscuringFactor`. The transaction builders return `BuildOut` of the
PqChain builder of the same name: the nil error and a read-only Go `Tx`
holding the Lean transaction when btclean's `assemble` returns one, and a
non-nil error when it returns nothing. Their trees are under `TreeRep`, so
they take no `TreeAssume`; the leaf spends take `LeafSpendSpec`, which is
`WitnesserSpec` for the `LeafSpend` of any Go tree under `TreeRep`.

Since 2026-12-16 `PqGoose/Tx/WitnessPure.lean`, `Witness.lean`,
`WitnessLeaf.lean` and `WitnessSpend.lean` prove `LeafWitness` and
`LeafSpend.Witness` against `PqChain.Tx.leafWitness`, with Go's behaviour
kept as it is. `WitnessPure.lean` states Go's loop over a leaf's
requirement list as a pure function, `goLeafWitness`, and relates it to
`leafWitness` with no Go semantics; the other three give the Go triples.
`WitnesserSpec` is stated for every spend, and the proof of `LeafWitness`
needs the input index in range and every spent script under 2^62 bytes
for `wpSigHash`. (Go's lock checks read the input at the index, so a leaf
that reaches a lock before any signature panics on an out-of-range index.
No channel leaf does: each has a signature requirement first, and
`SigHash` returns `ErrSigHash` for that index.) So `Assemble.lean` adds `WitnesserSpecOn`, the
same on the spends that meet a property, and `wpAssembleOn`, of which
`wpAssemble` is now the case of the property that always holds. `Spend.lean`
and `Join.lean` add `On` forms of the four transaction theorems in the same
way, and the statements of `wpAssemble`, `wpSpendTx`, `wpFundingTx`,
`wpSpendTxRep` and `wpFundingTxRep` are unchanged.

| Theorem | Go function | Statement |
|---|---|---|
| `wpTxOutFor` | `pqtx.TxOutFor` | Returns a Go output holding `PqChain.Tx.txOut rule d value`, given `TreeAssume` of the tree and the Lean output `d`. |
| `wpSpendPlan` | `pqtx.SpendPlan` | Returns a plan with the given outpoint and sequence, the spent output of `wpTxOutFor`, and the `LeafSpend` of the rule, tree, leaf index and material as its witnesser. |
| `wpAssemble` | `pqtx.Assemble` | **Returns what btclean's `assemble version lockTime plans outputs` returns**: when it returns a transaction, the nil error and a read-only Go `Tx` holding its body and its witness stacks; when it returns nothing, a non-nil error. Given each Go plan's fields under `PlanRep`, the outputs under `TxOutRep`, and each plan's witnesser under `WitnesserSpec` for the Lean plan's witness producer. `assemble_nil`, `assemble_none_witness`, `assemble_none_empty` and `assemble_some` in `AssemblePure.lean` are the four outcomes of `assemble`, unfolded. |
| `wpCoinPlan` | `Coin.Plan` | Returns a plan holding `PqChain.Tx.Coin.plan rule c`, apart from the witness producer, whose witnesser is the coin's `LeafSpend`. |
| `wpSpendTx` | `pqtx.SpendTx` | **Returns what `assemble` returns over the coins' plans**, which is `PqChain.Tx.spendTx` by its definition, given `CoinRep`, `TreeAssume` and `WitnesserSpec` for each coin. `WitnesserSpec` is false of `LeafSpend` under a rule with `eccDisabled` or a signer that returns bad signatures, where Go builds a witness the Lean satisfier refuses, and off `SpendOk`, which the proof needs; `wpSpendTxOn` takes `WitnesserSpecOn` in its place, which `coin_witnesserSpecOn` proves. |
| `wpFundingOut`, `wpFundingTx` | `pqtx.FundingOut`, `FundingTx` | Return `PqChain.Tx.fundingOut`, and what `spendTx` returns with the funding output first and then the change, which is `PqChain.Tx.fundingTx`, given `FundingTreeSpec` of the funding keys and the hypotheses of `wpSpendTx`. |
| `treeAssume_of_treeRep` | `pqscript.Tree.ScriptPubKey` | **Joins PR 67's tree proofs to the builders**: a Go tree under `TreeRep` for a Lean output `d`, with a rule under `RuleRep`, meets `TreeAssume` for `d`, given that `bytes` and `encoding/binary` are initialised, the `Sum256` contract, and that `d` has fewer than 2^62 leaves, each with a script shorter than 2^62 bytes. The owned slice `wpScriptPubKeyTreeRep` returns is made read-only. |
| `fundingTreeSpec_of` | `pqscript.FundingKeys.Tree` | Funding keys under `FundingKeysRep` meet `FundingTreeSpec`, from `wpFundingKeysTreeRep` and `treeAssume_of_treeRep`; the funding output's size bounds are proved (`funding_sizes`). |
| `wpTxOutForRep`, `wpSpendTxRep`, `wpFundingTxRep` | `pqtx.TxOutFor`, `SpendTx`, `FundingTx` | `wpTxOutFor`, `wpSpendTx` and `wpFundingTx` with no `TreeAssume` or `FundingTreeSpec` hypothesis: each coin's tree is under `TreeRep` (`CoinTrees`), with the size bounds of each coin's Lean output, and the funding keys under `FundingKeysRep`. `WitnesserSpec` stays a hypothesis. |
| `wpLockTime`, `wpSequence` | `pqtx.Commitment.LockTime`, `Sequence` | Return `PqChain.Tx.Commitment.lockTime` and `sequence` (CT2), given `CommitNums`: the Go commitment's amounts, dust limit and obscured number are the Lean ones. |
| `wpTrimmed` | `pqtx.Commitment.trimmed` | Returns `Commitment.trimmed` (CT4) for an entry whose Go amount is the Lean one (`EntryAmt`). |
| `wpAnchorValue` | `pqtx.Commitment.AnchorValue` | Returns `Commitment.anchorValue` (CT9), given `EntryAmt` for each entry and a dust limit at most 2^64 - 240, so that Go's running sum cannot wrap before it reaches the 240-satoshi cap at which Go returns early. |
| `wpAnchorOut`, `wpAnchorPlan`, `wpAnchorPlanRep` | `pqtx.AnchorOut`, `AnchorPlan` | Return `PqChain.Tx.anchorOut value` and a plan holding `anchorPlan` with `AnchorSpend` as its witnesser, given the package variable `AnchorScript` holding `anchorScript` read-only (`AnchorRes`). |
| `anchorWitnesser_spec` | `pqtx.AnchorSpend.Witness` | `AnchorSpend` meets `WitnesserSpec` for `anchorPlan`'s witness producer: it returns the nil error and an empty stack. No hypothesis. |
| `wpEntryTree` | `pqtx.Entry.Tree` | Returns a tree under `TreeRep` for `Entry.tree k e`, given the keys under `CommitKeysRep` and the entry under `EntryRep`, through the four HTLC and PTLC `TreeRep` theorems. |
| `wpSecondLevelLeaf`, `wpSpendPlanRep`, `wpAssemble1` | `pqtx.SecondLevelLeaf`, `SpendPlan`, `Assemble` | `SecondLevelLeaf` returns `secondLevelLeaf e hybrid`; `SpendPlan` over a tree under `TreeRep` returns a plan under `PlanRep` for `spendPlan`, with no `TreeAssume`; `wpAssemble1` is `wpAssemble` for one plan, stated through `BuildOut`. |
| `wpSecondLevelTx`, `wpPtlcClaimTx`, `wpClosingTx`, `wpToLocalSweep`, `wpToRemoteSweep` | `pqtx.SecondLevelTx`, `PtlcClaimTx`, `ClosingTx`, `ToLocalSweep`, `ToRemoteSweep` | **Return `BuildOut` of `PqChain.Tx.secondLevelTx`, `ptlcClaimTx`, `closingTx`, `toLocalSweep` and `toRemoteSweep`**, given `ErrorfContract`, `Sum256Contract`, `RuleRep`, the keys under `CommitKeysRep`, `FundingKeysRep` or `PaymentKeysRep`, the outpoint under `OutPointRep`, the entry under `EntryRep` (for `SecondLevelTx`), the outputs under `TxOutRep`, the two error variables, and `LeafSpendSpec` for the leaf spent. |
| `wpFeeChild` | `pqtx.FeeChild` | **Returns `BuildOut` of `PqChain.Tx.feeChild`**, given `AnchorRes`, the wallet coin under `CoinRep` with its tree under `TreeRep` and its Lean output's size bounds (`TreeSmall`), `WitnesserSpec` for the coin's witnesser, and the hypotheses above. The anchor's witnesser needs none (`anchorWitnesser_spec`). |
| `wpObscuringFactor` | `pqtx.ObscuringFactor` | Returns `PqChain.Tx.obscuringFactor` (CT2) of the two basepoints' bytes, given `Sum256Contract` and that the two basepoints together are shorter than 2^63 bytes. |
| `wpAssembleOn`, `wpSpendTxOn`, `wpFundingTxOn`, `wpSpendTxRepOn`, `wpFundingTxRepOn` | `pqtx.Assemble`, `SpendTx`, `FundingTx` | `wpAssemble` and the four theorems above it with `WitnesserSpecOn P` in place of `WitnesserSpec`, for a property `P` that every spend `assemble` makes meets: the plans' spent outputs, an index below the number of plans, and a transaction with that many inputs. `witnesserSpecOn_of` weakens `WitnesserSpec` to it, and the unchanged theorems are these with `P` always true. |
| `checkLockTime_go`, `checkSequence_go`, `wpCheckLockTime`, `wpCheckSequence` | `pqtx.checkLockTime`, `checkSequence` | Return btclean's `SpendContext.checkLockTime` and `checkSequence` of the lock value, for an input index in range. |
| `wpFindPreimage` | `pqtx.findPreimage` | Returns the first secret of the material (`PreRep`) whose SHA-256 is the digest, of 32 bytes when `sized` is set, or false when there is none, given `Sum256Contract` and `ArrayEq32Contract`. |
| `wpSigItem` | `pqtx.sigItem` | Returns `Keyring.item` of the leaf and the key: the signer's signature for the leaf's signature hash, with the hash-type byte when it is not 0, or a non-nil error when the keyring has none or returns an empty one. Given `SignerSpec`, `RuleRep`, the leaf's kind byte, and every spent script under 2^62 bytes. |
| `wpLeafWitness` | `pqtx.LeafWitness` | **Returns `goLeafWitness`**: a non-nil error for a leaf index out of range, a non-nil error when a requirement is unsatisfied, and otherwise the nil error and the items in reverse, then the leaf script and the Merkle proof. Given a leaf index that is not negative, a tree under `LeavesOf` and `Matches` for the output, `SignerSpec`, the secrets under `PreRep`, a spend under `SpendCtxRep` that meets `SpendOk`, the three error values, and size bounds on the leaves. |
| `leafWitness_go`, `leafWitness_eq_go` | none (pure) | **The refinement.** For requirement lists that `SatAgree` with the output, when `leafWitness` returns a witness with a keyring's material, `goLeafWitness` returns the same one. With `KeyringSound` and the leaf not an ECC leaf under a rule that disables ECC, the two are equal. `funding_agree` and the seven theorems beside it prove `SatAgree` for the requirement lists the Go tree builders use. |
| `leafSpend_witnesserSpecOn`, `coin_witnesserSpecOn` | `pqtx.LeafSpend.Witness` | **`LeafSpend` meets `WitnesserSpecOn SpendOk` for `leafWitness` with the keyring's material**, under `LeafSpendRes` (the signer's resource, the tree's leaves, the secrets and the error values), given `SatAgree`, `SignerSpec`, `KeyringSound`, the ECC condition and the size bounds of `wpLeafWitness`. `coin_witnesserSpecOn` states it for a coin whose Lean material is the keyring's, and `spendOk_plans` proves `SpendOk` of the spends `assemble` makes, so both discharge `hW` of `wpSpendTxRepOn` and `wpFundingTxRepOn`. |

The ledger's triples relate Go values to the Lean model through
`PqGoose/Ledger/Abs.lean`. `TableRel f gm t` says the Go table's map `gm`
holds, for each party and each id below 2^64, exactly the entry that the
Lean table `t` and the amounts `f : Funding` give it (status, lock kind and
`f.amt` of the key), and nothing for an absent HTLC. `ownTable` is read
access to a table's map, which is persistent because every write of the
ledger clones the map first. `UpdRel f p` relates a Go update to a Lean one,
`LimRel` and `FundRel` the Go limits and opening balances to Lean's.

| Theorem | Go function | Statement |
|---|---|---|
| `wpSum`, `wpPaid`, `wpOut`, `wpLocked` | `ledger.Table.sum`, `paid`, `out`, `locked` | Under `TableRel`, return `Funding.paid`, `out` and `locked` of the Lean table, modulo 2^64. The map loop visits keys in an order the proof does not fix; `keys_sum` shows any order gives the Lean column sum. |
| `wpLiveCount`, `wpNextID` | `Table.liveCount`, `Table.NextID` | Return the number of live entries, and of held entries, of the party's Lean column, modulo 2^64. |
| `wpSet`, `wpWith` | `Table.set`, `Table.with` | Return a table whose map is the old one with the key's entry written; a nil map is handled as Go's `make` does. The old table's read access stays valid, since `ownTable` is persistent and the write goes to a clone. |
| `wpApply` | `Table.apply` | Under `TableRel f gm t`, with each Go update related to the Lean one by `UpdRel` and each removal naming an HTLC the table holds when it is applied (`RemOk`), returns a table related to `t.apply p us`. `TableRel.add` and `TableRel.with` are the steps of its loop. |
| `wpCovers` | `ledger.covers` | Returns whether `used + amt + keep ≤ have` on naturals; no subtraction it makes wraps. |
| `wpOther`, `wpOf`, `wpInit` | `Party.Other`, `PerParty.Of`, `Funding.Init` | Return the other party, and one party's limit and opening balance. |
| `wpBalance`, `balance_w64` | `Funding.Balance` | Under `TableRel` and `FundRel`, returns the Lean `Funding.balance` modulo 2^64 (`BitVec.ofInt 64`), with no bound on `paid` or `out`: `balance_w64` shows the uint64 sum Go forms is that value however far its parts wrap. |
| `wpOfferOK` | `Ledger.offerOK` | **Returns the Lean model's `offerOk lim f p t us u`**, where `t` is the table of the node's own commitment, given the relations above, that each removal of the turn names a held HTLC (`RemOk`), that an add's id is not yet held, and that the sender's balance and what it has locked fit (see below). |
| `wpOfferOK_valid` | `Ledger.offerOK` | The same, with `RemOk` and the freshness of the add derived from the turn being `Valid`, the update passing `OkUpd` and the base table being `Clean`, the facts the Lean model has where `execA` tests an offer (`remOk_of_valid`, `fresh_of_okUpd`). |
| `offerOk_add` | none | For an add of a fresh id, `offerOk` is five tests on the table before the add, the form Go's `offerOK` computes. |
| `fit_of_nonneg` | none | If both balances of a table are not negative and the opening balances sum to less than 2^64, each balance and what each party has locked are below 2^64, by `conservation`. |
| `TableRel.empty` | none | The relation holds of a new ledger's table: a nil map and `Table.empty`. |

Since 2026-12-15 the steps of the whole ledger are related as well, through
`PqGoose/Ledger/Rel.lean`. `LedgerRel enc lim f gl l` says the Go `Ledger`
`gl` is the Lean `Ledger` `l`: the same `lesser`, limits and opening
balances under `LimRel` and `FundRel`, each commitment's height equal and
below 2^64 and its table under `TableRel` (`CommitRel`), and the turn the
same phase with the same updates, each under `UpdRel` (`TurnRel`,
`UpdsRel`). A signed or answered phase also holds an `InFlight`, whose
commitment is related the same way and whose digest is `enc` of the Lean
digest. `enc`, the encoding of a Lean `Digest` as Go's digest string, is a
parameter of every theorem: no step proved here computes a digest, and the
theorems hold for any `enc`. Go's string also holds each entry's amount and
the owner's name, which the Lean `Digest` does not, so an `enc` that Go's
format fixes depends on `f` and `lesser` as well. `StepRel` relates a Go `Step` to a Lean one
(nothing to persist or a related `Restored`, and the messages one for one
under `MsgRel`), and `Refused` and `Violated` say a Go error is a fresh
`*Refusal` or `*Violation` with the command or message and the reason.
All of these but `Refused` and `Violated` are persistent, since every slice
and map they name is read and never written again. `StepRel` gives the
caller read access to the step's `Restored` and messages, less than the
sole ownership Go hands over.

Each step's triple says: given `LedgerRel` of the ledger, the package's
error variables, and the step's hypotheses in the table below, the Go method
returns what `execA`, the Lean step with the
bound on offers, returns. On success the error is nil, the new Go ledger is
related to the new Lean ledger and the Go step to the Lean step; on failure
the Go ledger is returned unchanged with the Refusal or Violation of the
reason the Lean step gives (`errOf`). On failure the returned `Step` is not
stated, although Go returns an empty one.

| Theorem | Go function | Statement |
|---|---|---|
| `wpNew` | `ledger.New` | **`LedgerRel` holds of a new ledger**: given `LimRel` and `FundRel` of the Go limits and opening balances, the result is related to `Ledger.new lesser`. `LimRel.of` and `FundRel.of` show both hold of any Go values once the Lean ones are read off them (`limOf`, `fundOf`), so the relation is satisfiable. |
| `wpAdd` | `Ledger.Add` | Refines `execA (.add lock)`: refused with the ledger's reason outside a holder's open turn, with `ErrCannotAfford` when `offerOk` refuses, and otherwise appends the add of the next id to the turn and sends it. |
| `wpRemove`, `wpFulfill`, `wpFail` | `Ledger.remove`, `Fulfill`, `Fail` | Refine `execA (.fulfill id)` and `execA (.fail id)`, with `removable` checking the peer's HTLC. `execA_remove` shows the bound admits every removal. |
| `wpReceiveUpdate` | `Ledger.receiveUpdate` | Refines `execA (.receive (.update u))`: a violation `ErrOutOfTurn` in every phase but `WaitIdle` and `Following`, `ErrBadHtlcID` for an add whose id is not the next, the reason `removable` gives for a removal, `ErrCannotAfford` when `offerOk` refuses, and otherwise the update appended to the turn. |
| `wpReceiveRevocation` | `Ledger.receiveRevocation` | Refines `execA (.receive (.revokeAndAck h))`: `ErrUnexpectedRevocation` with nothing in flight, `ErrWrongRevocation` for another height, and otherwise the signed commitment becomes the peer's current one and the new state is persisted. |
| `wpHolderUpdates` | `Ledger.holderUpdates` | Returns the updates of the holder's open turn, or the refusal the Lean `holderUpdates` gives, by a type switch over the `Turn` interface. |
| `wpAppendUpdate` | `ledger.appendUpdate` | Returns a fresh slice of the updates with one appended, through Perennial's `slices.Clone`. |
| `wpRemovable`, `wpStatus` | `Ledger.removable`, `Table.Status` | `removable` returns nil or the error variable of the reason the Lean `removable` gives; `Status` returns the Lean status. `any_remPred` shows the `slices.ContainsFunc` search Go makes is the Lean `removedIn`. |
| `wpInFlight`, `wpRestore`, `wpPersisted` | `Ledger.InFlight`, `Restore`, `persisted` | Return the in-flight commitment the Lean `inFlight` gives, a `Restored` related to the Lean `restore`, and a `Step` related to the Lean `persisted`. |
| `wpRefuse`, `wpViolate` | `ledger.refuse`, `violate` | Return a fresh `*Refusal` or `*Violation` holding their arguments. |

### Named hypotheses and preconditions

None of these is an axiom. Each is a parameter of the theorems that use it,
so it appears in their types.

| Name | What it says | Used by |
|---|---|---|
| `ErrorfContract` | `fmt.Errorf` returns a non-nil error, given that `fmt` is initialised and the caller owns the arguments' slice. Perennial's own specification of `Errorf` has that precondition and also asks that the arguments suit the format verbs; it is not used here, and the contract is not derived from it. btclean's contract of the same name has the precondition `True`, which the translated `fmt` does not meet, since it reads the slice and the package's globals. | the three `pqwire` decoders, `wpEncodeDecodeStream`, `wpAssemble`, `wpSpendTx`, `wpFundingTx`, and the TLV set triples (`wpReadSet`, `wpRequired`, `wpRequiredFixed`, `wpDecodeWith`, and the `fromRecords`, encoders and decoders of every set and of `commitment_signed`) |
| `SprintfContract` | `fmt.Sprintf` returns a string, given that `fmt` is initialised and the caller owns the arguments' slice. Nothing is asked of the string, which `requiredFixed` only puts in an error message. Perennial's specification of `Sprintf`, which asks that the arguments suit the format verbs, is not used. | `wpRequiredFixed`, and the `fromRecords` and decoders of every TLV set and `wpDecodeCommitmentSigned` |
| `WireEnv` | All eight `pqwire` error variables hold fixed values, `ErrShort`, `ErrNotCanonical` and `ErrTooMany` non-nil, and `fmt`, `bytes` and `encoding/binary` are initialised, as persistent facts, in place of proving the package's initialisation. | the TLV set triples |
| `ShutdownKnownVar` | The package variable `shutdownKnown` holds a read-only slice of `ShutdownTlvs.schema.known`, in place of proving the package's initialisation. | `wpDecodeShutdownTlvsBy`, `wpDecodeShutdownTlvs`, `wpDecodeShutdownTlvsLenient` |
| `bytes.Assumptions` | The class of Perennial's translated `bytes` package. The `bytes.Equal` spec `wpSameRecords` uses is Perennial's proof. | `wpSameRecords` and the triples above it |
| `ShutdownRep`, `ChannelReadyRep`, `OpenRep`, `RevokeRep`, `FundRep`, `ReestRep`, `CcRep`, `CsRep` | A Go set struct holds a Lean one: each byte array holds the Lean field's bytes, each value struct holds the Lean value (`PswnRep`, `P521KeysRep`, `PqKeysRep`), each nonce slice gives read access to entries holding the Lean list (`FnsRep`), a SHRINCS signature's slice gives read access to the Lean bytes, and a flag is set exactly when the Lean field is present, and an optional field's pointer is nil exactly when the Lean field is absent. | the set triples |
| the other `KnownVar`s | `channelReadyKnown`, `revokeAndAckKnown`, `openChannelKnown`, `fundingCreatedKnown`, `channelReestablishKnown`, `closingCompleteKnown` and `closingSigKnown` hold read-only slices of their schemas' `known`, as `ShutdownKnownVar` says of `shutdownKnown`. | the decoders of those sets |
| `CsigKnownVar` | `commitmentSignedKnown` holds a read-only slice of `CommitmentSignedTlvs.schema shape`'s `known`, which does not depend on the shape. | the `commitment_signed` decoders |
| `CsigRep`, `CsMsgRep` | A Go `CommitmentSignedTlvs` holds a Lean one for a shape: the partial signatures and the HTLC key as in `FundRep`, the SHRINCS signature's slice read-only, each HTLC signature list's entries holding the Lean tuple (`HtlcRep`), the SHRINCS list's entries its signatures (`ShRep`) and each claim list's entries its pre-signatures (`PreSigRep`). `CsMsgRep` adds the channel id and signature arrays of the whole message. | the `commitment_signed` triples |
| the shape slice | The Go `Shape` passed in gives read access to `htlcKindByte` of each kind of the Lean shape, and the shape has fewer than 2^16 kinds, as `Shape` states. | `wpDecodeSigs`, `wpCheckShape` and the `commitment_signed` triples |
| the message's length | `wpCsMsgEncode` takes that the whole encoding is shorter than 2^63 bytes, so that Go's capacity `100 + len(tlvs)` does not overflow. | `wpCsMsgEncode` |
| `Sum256Contract` | `crypto/sha256.Sum256` returns btclean's `sha256` of the slice's bytes and gives the slice back. Perennial's model of the package does not compute the digest. | the `pqscript` theorems that hash (`wpTaggedHash`, `wpTapBranchHash`, `wpSubtree`, `wpRoot`, `wpTapLeafHash`, `wpLeafHash`, `wpRootLeaves`, `wpSubtreePath`, `wpProof`, `wpRootTreeRep`, `wpScriptPubKeyTreeRep`), and `wpTxID`, `wpTxTaggedHash` and `wpSigHash`; since 2026-12-16 `wpObscuringFactor` and, through `treeAssume_of_treeRep`, the transaction builders of `Builders2Tx.lean`; since 2026-12-21 `wpFundingKeysTree` and `wpFundingKeysTreeRep`, since `FundingKeys.Tree` hashes `P_agg`, and what uses them. The other builder triples of `Build.lean`, `Assemble.lean` and `Spend.lean` do not hash and take no contract |
| `LeafHashSpec` | `Tree.LeafHash(r, i)` returns a given 32-byte hash for each leaf index, given a resource `P` that `wpSubtree` and `wpRoot` take under `□` in their preconditions. `LeafHash` reads the leaves from the heap, so `P` stands for read access to them. The hash is a parameter of those two; `wpLeafHash` proves the hypothesis for the translated `LeafHash`, with `leafScript` as the script, and `wpRootLeaves` and `wpProof` use it. | `wpSubtree`, `wpRoot`, `wpSubtreePath` |
| the error variables | `ErrShort`, `ErrNonMinimal` and `ErrOrder` hold fixed values, `ErrShort`'s non-nil, as persistent points-to facts in the precondition, in place of proving the package's initialisation. `ErrSigHash` holds a value `eSig` the same way; `wpSigHash` says `SigHash` returns that value and does not assume it is non-nil, which `errors.New` makes it, by the package initialisation the proofs do not cover. | the three `pqwire` decoders, `wpEncodeDecodeStream`, and `wpSigHash` for `ErrSigHash` |
| `isPkgInit pkg_id.bytes` | The `bytes` package is initialised, the precondition of Perennial's proof of `bytes.Compare`. | `wpTapBranchHash`, `wpSubtree`, `wpRoot`, `wpRootLeaves`, `wpSubtreePath`, `wpProof` |
| `ReqRep`, `LeavesRep` | A Go requirement holds a `Req` of `LeafPure.lean`: its kind, and its key (read-only), digest or lock value. A tree's leaves hold their requirement lists. | `wpLeafScript`, `wpLeafHash`, `wpRootLeaves`, `wpProof` |
| `FundingKeysRep`, `PaymentKeysRep`, `CommitKeysRep`, payment hash and expiry | The Go key arrays hold the bytes of PqChain's keys, `PerCommitmentHash` its hash, `ToSelfDelay` and the expiry's lock value their values, and the payment hash array the `Hash256`'s bytes. Relations, not contracts: they are what "the Go keys are PqChain's" means. | the builder triples |
| `RuleRep` | The Go `Rule`'s `ECCLeafVersion`, `PQCLeafVersion` and `WitnessVersion` are btclean's `Rule`'s. | `wpRootTreeRep`, `wpScriptPubKeyTreeRep` |
| `TreeRep`, `LeavesOf` | A Go `Tree`'s leaves slice, read-only, holds leaves of the given kinds and requirement lists, which `Matches` the PqChain output. Produced by the builder triples. | `wpRootTreeRep`, `wpScriptPubKeyTreeRep` |
| `OutPointRep`, `TxInRep`, `TxOutRep`, `TxBodyRep`, `WitsRep` | A Go `pqtx` value holds a btclean one: equal integers, an empty `scriptSig` for each input (the only kind pqtx writes), and every byte slice read-only, entry by entry. The `Tx` itself is taken read-only (`DFrac.discard`), so a caller that later mutates the value cannot use these specs; no caller in the repository does both. | the `pqtx` theorems |
| `SpentRep` | The Go slice of spent outputs holds the btclean outputs read-only, entry by entry, each by `TxOutRep`. | `wpSigHash` |
| size bounds | Scripts under 2^62 bytes (`wpTapLeafHash`, `wpLeafHash`, and every spent output's script for `wpSigHash`), fewer than 2^56 leaves (`wpProof`), a weight under 2^62 (`wpVSizeSegwit`). `wpWeightSegwit` is exact modulo 2^64. No real input reaches them. | as listed |
| `isPkgInit pkg_id.encoding.binary` | The `encoding/binary` package is initialised, the precondition under which its globals `BigEndian` and `LittleEndian` are read. | the `pqwire` encoders and `wpEncodeDecodeStream`, `wpTapLeafHash` and the leaf-script steps, `wpLeafHash`, `wpRootLeaves`, `wpProof`, and every `pqtx` triple |
| `isPkgInit pkg_id.fmt` | The `fmt` package is initialised, as `ErrorfContract` asks. | the three `pqwire` decoders, `wpEncodeDecodeStream`, `wpAssemble`, `wpSpendTx`, `wpFundingTx` |
| `maps.Assumptions` | The class of Perennial's translated `maps` package, a typeclass parameter like `ledger.Assumptions`. The `maps.Clone` spec that `wpSet` uses is Perennial's proof, not a contract of this package. | the ledger triples that write a table |
| `TableRel`, `LimRel`, `FundRel`, `UpdRel` | The Go values stand for the Lean ones, as above. Satisfiable: `TableRel.empty` shows the relation of a new ledger's table, and `LimRel` and `FundRel` hold when the Lean limits and balances are read off the Go ones. | the ledger triples |
| `RemOk` and freshness | Each removal of the turn names an HTLC the table holds, and an add's id is not held. Derived from `Valid`, `OkUpd` and `Clean` in `wpOfferOK_valid`; the Lean model proves `Clean` of every reachable table. | `wpApply`, `wpOfferOK` |
| `hfit` | For an add, in the table after the turn's earlier updates, the sender's balance is in [0, 2^64), and what it has locked in live HTLCs and their number are each below 2^64. No other hypothesis bounds amounts: `Valid` and `OkUpd` check ids. Non-negativity of that table, in the middle of a turn, is the turn clause of `AInv`, which `ainv_reachableA` proves of every state the Lean model reaches with the bound. The two upper bounds follow from both balances being non-negative and the opening balances summing to less than 2^64 (`fit_of_nonneg`); `New` does not check that sum. None of this is proved of the Go ledger's states. Until 2026-12-15 the precondition was that `Init(p)` plus `paid` and `out` did not wrap, which fails on a channel that has settled more than 2^64 millisatoshis, since a table keeps its fulfilled entries; `offerOK` now reads `Funding.Balance`, which is exact modulo 2^64, so `paid` and `out` may wrap. From a table whose true balance is negative, which the model proves unreachable, Go's `Balance` wraps to a large value and `offerOK` would accept an add `offerOk` refuses. | `wpOfferOK`, `wpOfferOK_valid` |
| `ErrVars` | The package's error variables hold the values `ev r`, one per reason, and `ea` for `ErrCannotAfford`, none of them nil, as persistent points-to facts in place of proving the package's initialisation, where `errors.New` sets each. | the steps of the whole ledger |
| `slices.Assumptions` | The class of Perennial's translated `slices` package. The `slices.Clone` and `slices.ContainsFunc` specs the steps use are Perennial's proofs. | `wpAppendUpdate`, `wpRemovable` and the steps above them |
| `WF l` | The Lean model's well-formedness of the ledger: its own table is `Clean` and the turn's updates are `Valid`. `wf_reachable` proves it of every state the Lean model reaches; nothing proves it of the Go ledger's states. | `wpAdd`, `wpReceiveUpdate` |
| `hfit` of a step | For `wpAdd` and for an add `wpReceiveUpdate` takes: `hfit` above for the sender, and that the next id of the sender's column is below 2^64, so Go's uint64 id is the Lean id. For `wpAdd`, also that the Go amount is `f.amt` of the new key: the Lean model's amounts are one function for the whole run, and this says the call offers that amount. It binds a refused add too, so with one `f` a refused `Add` retried at another amount for the same id is outside the theorems; nothing proves that `f` may be chosen again away from the held keys. `wpAdd` takes a Lean `LockKind`, so a Go call with a lock kind of 2 or more, which Go records, is outside it. | `wpAdd`, `wpReceiveUpdate` |
| `TreeAssume`, `ScriptPubKeySpec` | `tree.ScriptPubKey(r)` returns, read-only, `d.scriptPubKey rule`, the output script of rule BL1 for a Lean output `d`, given a resource `P`. It is stated in `PqGoose/Tx/TreeAssume.lean`. Since 2026-12-15 it is proved for a tree under `TreeRep` and a rule under `RuleRep` (`treeAssume_of_treeRep`), and the `Rep` corollaries carry no `TreeAssume` hypothesis. | `wpTxOutFor`, `wpSpendPlan`, `wpCoinPlan`, `wpSpendTx`, `wpFundingTx` |
| `FundingTreeSpec` | `f.Tree()` on the Go funding keys, given a persistent resource `R`, returns a tree that meets `TreeAssume` for the Lean `FundingKeys.output` under a persistent resource it returns. Since 2026-12-15 it is proved for keys under `FundingKeysRep` (`fundingTreeSpec_of`), and `wpFundingTxRep` carries no `FundingTreeSpec` hypothesis. | `wpFundingOut`, `wpFundingTx` |
| `CommitNums`, `EntryAmt` | The Go commitment's funding value, balances, dust limit and obscured number, and a Go entry's amount, are the Lean ones. | `wpLockTime`, `wpSequence`, `wpTrimmed`, `wpAnchorValue` |
| `EntryRep` | A Go `Entry` holds a Lean entry's direction, amount and expiry, and for a hash lock a read-only 32-byte payment hash equal to the Lean one, or a nil hash for a point lock. | `wpEntryTree`, `wpSecondLevelLeaf`, `wpSecondLevelTx` |
| `AnchorRes` | The package variable `AnchorScript` holds the bytes of `anchorScript` read-only, which the package initialisation, not covered, sets. | `wpAnchorOut`, `wpAnchorPlan`, `wpAnchorPlanRep`, `wpFeeChild` |
| `LeafSpendSpec` | `WitnesserSpec` of the `LeafSpend` of the rule, a leaf index and the material, over any Go tree under `TreeRep` for the Lean output, for the witness producer of the Lean plan. Not proved. `leafSpend_witnesserSpecOn` does not discharge it. `LeafSpendSpec` asks for every spend, while the proof covers only spends that meet `SpendOk`; whether it holds off `SpendOk` (spent scripts of 2^62 bytes or more) is not established. It also asks for any Go tree under `TreeRep`, which ties the leaves to the output only by their scripts, so `SatAgree` does not follow from it. An out-of-range input index is not the obstacle for these trees: every channel leaf has a signature requirement before any lock, and `SigHash` returns `ErrSigHash` first. | `wpSecondLevelTx`, `wpPtlcClaimTx`, `wpClosingTx`, `wpToLocalSweep`, `wpToRemoteSweep` |
| `WitnesserSpec` | A plan's `Witnesser` is a non-nil interface whose `Witness` method, on a Go `SpendContext` holding a btclean spend (`SpendCtxRep`), returns the nil error and a witness stack of the items a Lean witness producer `f` returns on it, or a non-nil error when `f` returns nothing. For a coin, `f` is the witness of `PqChain.Tx.Coin.plan`, which is `leafWitness`. Not proved for `LeafSpend`, and false of it on some spends, see below; since 2026-12-16 `WitnesserSpecOn` is proved of it. | `wpAssemble`, `wpSpendTx`, `wpFundingTx`, `wpSpendTxRep`, `wpFundingTxRep` |
| `WitnesserSpecOn`, `SpendOk` | `WitnesserSpec` on the spends that meet a property `P`. `SpendOk` is the property `LeafSpend` needs: the input index is below the number of inputs, and every spent script is under 2^62 bytes. `spendOk_plans` proves it of every spend `assemble` makes of coin plans. | `wpAssembleOn` and the `On` theorems, `wpLeafWitness`, `leafSpend_witnesserSpecOn` |
| `ArrayEq32Contract` | Go's `==` on two `[32]byte` values is their equality. Perennial's semantics gives no rule for comparing arrays, so it is stated in the form Perennial uses for the types it covers. | `wpFindPreimage`, `wpLeafWitness`, `leafSpend_witnesserSpecOn` |
| `SignerSpec` | The material's `Signer` is a non-nil interface whose `HashType`, `SignP521` and `SignShrincs` return what a Lean `Keyring`'s hash type and oracles return, under a persistent resource `Rs`. A hypothesis about the signer the caller supplies. It makes the signer deterministic per key and hash, so a stateful SHRINCS signer that uses a new leaf on each call does not meet it. | `wpSigItem`, `wpLeafWitness`, `leafSpend_witnesserSpecOn` |
| `KeyringSound` | The keyring's P-521 signatures are 132 bytes and verify, and its SHRINCS signatures verify, under the rule's verification. A hypothesis about the signing oracles; Go does not check it, and nothing here proves it of a signer. Needed only for equality: `leafWitness_go`, the one-way refinement, does not take it. | `leafWitness_eq_go`, `leafSpend_witnesserSpecOn` |
| `SatAgree` | The requirement lists of the Go leaves have the leaves' fragments, one list per leaf, and each list with the leaf's peak fits in 1,000 stack items. Proved for the lists of the eight output builders (`funding_agree` and the seven beside it). | `leafWitness_go`, `leafWitness_eq_go`, `leafSpend_witnesserSpecOn` |
| ECC condition | The leaf spent is not an ECC leaf under a rule with `eccDisabled`, which Go's `Rule` cannot express. Needed only for equality. | `leafWitness_eq_go`, `leafSpend_witnesserSpecOn` |
| `PreRep`, `LeafSpendRes` | The material's `Preimages` holds the Lean secrets read-only; `LeafSpendRes` gathers the signer's resource, the tree's leaves, the secrets, the three error values of `LeafWitness` and the initialised packages it uses. | `wpFindPreimage`, `wpLeafWitness`, `leafSpend_witnesserSpecOn` |
| `PlanRep`, `CoinRep`, `SpendCtxRep`, `TxRep` | A Go plan holds a Lean plan's outpoint, sequence and spent output; a Go coin its outpoint, value and sequence; a Go `SpendContext` the spent outputs, index and unsigned body of a btclean spend; a returned `Tx` pointer a btclean `Tx` (body and witnesses), read-only. | the builder theorems |
| `ErrNoInputs`, `ErrNoWitness` | The two error variables hold fixed non-nil values, as persistent points-to facts. | `wpAssemble`, `wpSpendTx`, `wpFundingTx` |
| `UpdRel f .remote` of a received update | The update in the peer's message is a Lean update: its kind is 1, 2 or 3, and for an add its lock kind is 0 or 1 and its amount is `f.amt` of its key. A message with another kind or lock kind is outside the theorem; Go answers an unknown kind with `ErrOutOfTurn` and records an unknown lock kind, neither of which the Lean model, whose kinds are those three, states. The amount condition binds an add whose id is wrong as well, so an add replaying a held id at another amount, which Go answers with `ErrBadHtlcID`, is outside the theorem, although the Lean model never reads that amount. | `wpReceiveUpdate` |

The slices the `pqwire` decoders read are given with read access only, so
the specifications say the decoders do not write to their input.

### What is not proved

The message codecs of `pqwire` built on the stream layer are proved
since 2026-12-15 for all nine sets: `shutdown`, `channel_ready`,
`revoke_and_ack`, `open_channel`, `funding_created`,
`channel_reestablish`, `closing_complete`, `closing_sig` and
`commitment_signed` (encoder, strict and lenient decoder each), with the
value codecs they use, and for the whole `commitment_signed` message
(encoder and decoder). The whole forms of the other messages are not in
`pqwire`. `Tree.Proof` is not
restated through `TreeRep`, so Go's Merkle proofs are tied to PqChain's
output trees only by the vectors, although `wpProof` gives them over the
leaves `leafScript` describes. The builder theorems relate Go keys to
PqChain's by `CommitKeysRep` and its siblings; nothing proves that a Go
caller's keys are the ones PqChain derives. Of
`pqtx`, the builders of `channel.go` other
than those above: the commitment's methods `Ordered`, `Outputs`, `IndexOf`
and `Tx`. `Ordered` sorts with `slices.SortStableFunc`, for which
Perennial has no spec, and the other three call it. The second-level,
claim, closing and sweep theorems take `LeafSpendSpec`, which is not
proved. `WitnesserSpec` cannot be proved of `LeafSpend` as stated: Go's
`pqscript.Rule` has no `eccDisabled` field, so `LeafWitness` does not
refuse an ECC leaf under a rule that disables ECC, which the Lean function
does; it does not refuse a witness whose stack with the leaf's peak
exceeds 1,000 items; it does not verify the signatures the signer returns;
and, for a leaf that reaches a lock before any signature, it panics on an input index out of range, which no channel leaf does. The owner ruled on
2026-12-15 to keep Go's behaviour, and since 2026-12-16 the refinement is
proved in its place (`leafWitness_go`, `wpLeafWitness`,
`leafSpend_witnesserSpecOn`), as `WitnesserSpecOn SpendOk`. It does not
discharge `LeafSpendSpec`, whose statement asks for more, and the
Builders2 theorems are not restated over `WitnesserSpecOn`. The
signer's behaviour is a hypothesis (`SignerSpec`, `KeyringSound`), and so
is Go's `==` on `[32]byte` (`ArrayEq32Contract`). The builder theorems keep `TreeAssume` and
`FundingTreeSpec` as hypotheses, and since 2026-12-15 their `Rep`
corollaries discharge both from `TreeRep` and `FundingKeysRep`.
`wpSigHash` covers only the script-path message `SigHash` writes: no annex
and key version 0. It says Go and btclean compute the same bytes, not that
they are what BIP 341 intends, which is btclean's statement to make.
`Serialize` always writes the
marker and flag; for a transaction whose witnesses are all empty those
bytes are not btclean's encoding of any `Tx`, and `wpSerializeSegwit` is
stated for the SegWit form only. Of
`ledger`: `Sign` and `receiveSig`, the steps that compute a digest, and
`checkSig`; `RequestTurn`, `receiveNoop` and `receiveYield`; `Receive`,
which dispatches a message to the steps; `Reestablish` and `Restored`'s
methods; the getters (`Turn`, `Phase`, `HoldsTurn`, `Lesser`, `Funding`,
`Limits`, `Local`, `Remote`), `ForPeer` and the `Equal` and `String`
methods. `Sign` and `checkSig` call `Commitment.digest`, which formats the
commitment with `fmt.Sprintf` over the table's keys collected by
`maps.Keys` and `slices.Collect` and sorted by `slices.SortFunc` with a
`strings.Compare` comparator, then joins the parts with `strings.Join`. A
proof would need specs of those calls and a proof that the string Go builds
is `enc` of the Lean `Commitment.digest` for an `enc` fixed by that format,
with `enc` injective for the `ErrWrongDigest` check; none of that is done,
and `enc` stays a parameter. The others need no new library spec and were
not reached. The recorded calls of the differential check remain the only
tie between those steps and `exec`. The
vectors of [the section above](#vectors-for-the-go-packages) remain the
only check on the other packages' unproved functions. Nothing proves that
the Go ledger's states are well formed or that their balances fit: the
step triples take `WF` and the bounds as hypotheses, so chaining them over
a run needs the Lean invariants carried over, which is not done.

`Tree.Root` of a tree with no leaves does not return in Go: `subtree` is
called with `hi - lo = 0`, splits at `mid = lo` and calls itself on the
same range without end. btclean's `balanced` of no leaves is `none`, so
`wpRoot` assumes at least one leaf. No caller in the repository builds an
empty tree, which the vectors cannot show either way.

### Go rewritten for the translation

Two functions of `pqscript` were rewritten so that Goose translates them
or so that the proof works on whole slices, with their behaviour unchanged and the Go
tests passing on the vectors. `taggedHash` builds the tagged-hash input in
one slice and hashes it with one `sha256.Sum256` call, where it streamed
the three parts through `sha256.New`: the translation of the streaming
form names the `hash.Hash` interface, whose module the translation of
`crypto/sha256` does not import, so the snapshot of `pqscript` did not
build. `pqtx`'s copy of it was rewritten the same way. `TapBranchHash` builds its message by
appending the two children to an empty slice rather than by copying them
into the halves of an array.

Three `pqwire` changes of 2026-12-15 make the message codecs' loops
provable as written, with the bytes encoded, the inputs accepted and the
errors returned unchanged. The `fromRecords` of `channel_ready` and
`revoke_and_ack` read their fixed fields in line rather than in a loop
over a table of destinations. The closing sets' encoders and decoders are
unrolled into helpers (`appendPartialSigWithNonce`, `appendPartialSig`,
`appendHybridCloserSig`, `appendHybridCloseeSig`) and `encode` methods on
`HybridCloserSig` and `HybridCloseeSig`. And the closee signature is
copied into its array, after the length check, rather than converted
from a slice. `docs/wiki/implementation/pqwire.md` lists them.

### The gate

`make goose` at the repository root checks the snapshot, builds `PqGoose`
and fails on any `sorry` in it. `PqGoose/Audit.lean` fails the build if a
listed theorem uses an axiom outside `propext`, `Classical.choice` and
`Quot.sound`, as btclean's `GoAudit.lean` does. The `pqtx` theorems are
checked against a second list that adds the two `bv_decide` certificates
of btclean's CompactSize codec, `decode_encode` and `encode_head`, which
reach them through btclean's transaction codecs, as they reach
`PqChain.Chain`'s theorems; no proof here uses `bv_decide`. It is not part of
`make check` or `make chain`.

Run on 2026-12-14 on an Apple M4 Max, with btclean and mathlib already
built in the worktree and Perennial's and `PqGoose`'s build outputs
deleted: `make goose` exited 0 after 119 seconds of wall time, and the
build's last line was `Build completed successfully (3582 jobs).` Most of
that is Perennial's modules, compiled from source because Perennial has no
build cache. A second run with nothing changed exited 0 after 7 seconds.
A build from a fresh clone, which also compiles btclean's modules, was not
timed. With a `sorry` in place of the end of `wpRoot`, the audit failed
the build with `wpRoot uses unexpected axioms [sorryAx]`, and with one
line added to a snapshot file the generator failed with the snapshot
stale.

Rerun on 2026-12-14 with the ledger proofs, on the same machine and in the
same way: `make goose` exited 0 after 141 seconds, with the last line
`Build completed successfully (3606 jobs).`, and a second run with nothing
changed exited 0 after 13 seconds. With the proof of `wpOfferOK_valid`
replaced by `sorry`, the audit failed the build with
`Perennial.PqGoose.wpOfferOK_valid uses unexpected axioms [sorryAx]`.

Rerun on 2026-12-15 with the steps of the whole ledger: `make goose`
exited 0 with the last line `Build completed successfully (3739 jobs).`
It was not timed.

Rerun on 2026-12-15 with the `pqwire` encoders, the `pqscript` leaf
scripts, leaf hash and proofs, and the `pqtx` serializers, on the same
machine with Perennial already built (its build output was not deleted, so
this is not comparable to the cold runs above): `make goose` exited 0 after
20 seconds, with the last line `Build completed successfully (3698 jobs).`
A cold build was not timed.

## Layout

The package has eight layers and, under them, `PqChain.Shrincs`. `PqChain.Flow` was reserved for the message
flows. It holds the channel's life as a state machine instead, and the
message flows are in `PqChain.Pair`.

| Namespace | What it holds | State |
|---|---|---|
| `PqChain.Wire` | Message fields as codecs, and the size of `commitment_signed`. | Stated, with round-trip and canonicality laws and size theorems. See the sections from [Why a second kind of codec](#why-a-second-kind-of-codec) to [Not modelled](#not-modelled). |
| `PqChain.Script` | The output trees of document 3, sections 3 to 5, and of document 4, section 5, in LeanScript. | Stated, with spend theorems and sizes. See [the section below](#the-output-trees-and-the-transactions). |
| `PqChain.Tx` | The funding, commitment, HTLC and PTLC transactions. | Stated as functions, with acceptance theorems and sizes. See the section below. |
| `PqChain.Props` | What every accepted spend of each output contains. | Stated. See [the channel's on-chain properties](#the-channels-on-chain-properties). |
| `PqChain.Flow` | The channel's life as a state machine: open, update, cooperative close, unilateral close and its resolution, tied to the transactions of `PqChain.Tx` and to the ledger model of `../lean`. | Stated, with acceptance, value, resolution and lineage theorems and worked runs. See [the channel as a state machine](#the-channel-as-a-state-machine). The message flows are in `PqChain.Pair`. |
| `PqChain.Shrincs` | btclean's SHRINCS signer and verifier applied to the channel: the base-layer rule with real SHRINCS verification, the signature sizes, the closing-leaf checks of `pqsig`, vectors from btcd, a channel run with real SHRINCS signatures at successive leaves, the SHRINCS keys of KY3 to KY11 and their counters, and a funding-key signer whose counter is the ledger model's height. | Stated, with size, closing-leaf, key and leaf-reuse theorems; the vectors and the run are checked by `lake exe pqchain-shrincs`. See [SHRINCS](#shrincs). |
| `PqChain.Ecc` | P-521 from libp521: the verifier, the adaptor scheme, MuSig2 key aggregation and nonces, and the key derivations of KY1 to KY3. | Stated, with theorems over libp521's functions and checks of one channel with real P-521 signatures. See [its section](#p-521-from-libp521-verification-adaptor-signatures-musig2-and-keys). |
| `PqChain.Know` | What each party holds and has received, the signing material computed from it with libp521's and the reference SHRINCS signers, which party has a step for each output of a published commitment, and who else can have made a spend under named no-forgery hypotheses. | Stated, with step-existence theorems for every output and a run of the state machine with real P-521 signatures. See [what each party knows](#what-each-party-knows-and-that-a-step-exists). |
| `PqChain.Pair` | Two ledger models of `../lean` joined by a network; the turn protocol's properties between them; the same world on the wire codecs; the funding and closing flows on bytes; the MuSig2 nonce exchange between the nodes. | Stated, with P2, P6 and P8 over every behaviour, P7 under the named hypothesis `Fair`, and runs. See [two nodes](#two-nodes). |
| `PqChain.Chain` | The channel's transactions in blocks that btclean's consensus model accepts, with the base-layer rule as a soft fork; when a spend can confirm; and the version 3 relay rules as a separate policy layer. | Stated, with timing theorems under named hypotheses and a chain built from a run. See [the channel on a chain](#the-channel-on-a-chain). |

| File | What it holds |
|---|---|
| `PqChain/Wire/Whole.lean` | `WholeCodec`, btclean's two laws for a decoder that reads to the end of its input, and its links to btclean's `Codec`. |
| `PqChain/Wire/BigSize.lean` | Big-endian integers and BOLT 1's BigSize. |
| `PqChain/Wire/Tlv.lean` | TLV records and streams, typed fields, message schemas and the lenient decoder. |
| `PqChain/Wire/Prim.lean` | The encodings of the [spec README](../../spec/README.md#encodings) and rule PT6: keys, nonces, signatures, pre-signatures, SHRINCS signatures. |
| `PqChain/Wire/Fields.lean` | Every TLV of document 2, section 4, and of document 4: types 2 to 74, and the closing messages' own types. |
| `PqChain/Wire/Messages.lean` | The TLV sets of nine messages. |
| `PqChain/Wire/CommitmentSigned.lean` | The whole `commitment_signed` and its size. |
| `PqChain/Wire/Sizes.lean` | The spec's size figures as theorems. |
| `PqChain/Wire/Tests.lean` | `#guard` examples. |
| `PqChain/Wire/Axioms.lean` | The axiom audit. |

## Why a second kind of codec

btclean's `Codec` decodes a prefix and hands back the tail, and its round-trip
law holds for every tail. A TLV value has no end marker of its own (the length
in front of it says where it ends), and a TLV stream runs to the end of the
message. Neither can satisfy that law, since a decoder reading to the end
cannot tell a tail from more of the value. `WholeCodec` states the same two
laws for a decoder that must consume its whole input. Everything that has its
own end (BigSize, a TLV record, a fixed-width field, a `u16`-prefixed SHRINCS
signature) is a btclean `Codec`; values, streams and messages are
`WholeCodec`s built from them.

## BOLT 1's rules

BOLT 1 was recalled for this work and not re-read. The rules modelled, and
where:

| Rule | Where |
|---|---|
| A BigSize is big-endian, and a value is accepted only in its shortest form. | `BigSize.decode`, `BigSize.decode_canonical` |
| A record is a BigSize type, a BigSize length and that many bytes. A length past the end of the input is rejected. | `instCodecVarBytes`, `instCodecTlvRecord` |
| A stream's types strictly increase; out of order or repeated is rejected. | `TlvStream.decode` |
| A known type whose value does not decode, including one of the wrong length, is rejected. | `Field.ofRecord` and the value codecs |
| An unknown even type is rejected; an unknown odd type is skipped. | `Schema.decodeLenient` |
| A message is a two-byte type and its payload, at most 65,535 bytes on the transport (BOLT 8, also recalled). | `CommitmentSigned` and `Sizes.lean` |

The last but one cannot be part of a canonical codec, since a skipped record
is accepted and not re-encoded. Each message therefore has a strict decoder,
which knows only its own types and satisfies both laws, and a lenient decoder,
which first drops records of unknown odd type. `Schema.decode_lenient` proves
that the lenient decoder accepts whatever the strict one accepts, with the same
result.

## What is proved

| Theorem or instance | Statement |
|---|---|
| `BigSize.decode_encode`, `BigSize.decode_canonical` | BigSize round-trips, and an accepted input is the shortest encoding of its value. |
| `instCodecVarBytes`, `instCodecTlvRecord` | A length-prefixed value and a TLV record satisfy both laws. |
| `instWholeCodecTlvStream` | A stream with strictly increasing types satisfies both laws. |
| `instCodecField` | Each typed TLV satisfies both laws, and rejects a record of another type. |
| `instCodecShrincsSig`, `instTlvValueShrincsSig` | A SHRINCS signature, prefixed or bare, satisfies both laws and has a length in 548 to 4,619 or 5,777. |
| `instTlvValueSigs` | The P-521 HTLC list of a commitment's shape satisfies both laws. |
| `Schema.decode_encode`, `Schema.decode_canonical` | Every message's TLV set satisfies both laws. |
| `Schema.decode_lenient` | The lenient decoder agrees with the strict one wherever the strict one accepts. |
| `OpenChannelTlvs.schema`, `FundingCreatedTlvs.schema`, `ChannelReadyTlvs.schema`, `CommitmentSignedTlvs.schema`, `RevokeAndAckTlvs.schema`, `ChannelReestablishTlvs.schema`, `ShutdownTlvs.schema`, `ClosingCompleteTlvs.schema`, `ClosingSigTlvs.schema` | The nine schemas, each carrying its round-trip proof. `ChannelReestablishTlvs` includes the flag `turn_unfinished`, type 74. |
| `instTlvValueUnit` | A flag's value is empty, and a flag with a value is rejected. |
| `instTlvValueHybridCloserSig`, `instTlvValueHybridCloseeSig`, `HybridCloserSig.encode_length`, `HybridCloseeSig.encode_length` | The hybrid set of a closing signature (rule CL2) satisfies both laws, and is 200 bytes more than its SHRINCS signature from the closer and 66 more from the closee. |
| `CommitmentSigned.instWholeCodecCommitmentSigned` | The whole `commitment_signed` satisfies both laws. |
| `CommitmentSigned.encode_length` | The exact size of any `commitment_signed`, from its fields. |
| `CommitmentSigned.encode_length_eq_csLen` | That size, from the entry counts and the SHRINCS signature sizes, is `csLen`. |
| `csLen_htlcs`, `htlc_step`, `htlc_capacity` | With an 854-byte commitment signature and 644-byte HTLC signatures, 2 to 101 HTLCs take 1,424 + 910 n bytes, and a message fits in 65,535 bytes exactly when n is at most 70. |
| `csLen_htlcs_general`, `csLen_sender_general` | The same two forms for any size of commitment signature and of HTLC signature, while each list is 253 to 65,535 bytes. |
| `csLen_stateless`, `stateless_capacity` | With 5,777-byte HTLC signatures, 1,424 + 6,043 n, and at most 10. |
| `sender_ptlc_step`, `claim_step`, `csLen_sender_ptlcs`, `sender_ptlc_capacity` | A PTLC the sender offered adds 912 bytes to the HTLC lists and 266 to the claim lists; b such PTLCs take 1,432 + 1,178 b bytes, and at most 54 fit. |
| `csLen_zero`, `csLen_one` | With no HTLC the message is 1,418 bytes, and with one it is 2,330. |

A PTLC the receiver offered has entries of the same kind as an HTLC, so the
HTLC theorems cover it and give the spec's 910 and 70.

The SHRINCS sizes are arguments of these theorems. 854 and 644 are
531 + ceil(d/8) + 16 d at depths 20 and 7, the size the Go package `pqsig`
tests against signatures it makes (`TestSignatureSize`, depths 1 to 12) and
that a run on 2026-12-12 measured at depths 2, 7, 16, 17 and 20. Since
2026-12-14 `PqChain.Shrincs.Sizes` proves the formula of every signature
btclean's model of btcd's signer makes, and `htlc_capacity_signed` restates
`htlc_capacity` for signatures that signer made (see [SHRINCS](#shrincs)). Until
2026-12-12 the theorems used 853 and 645, from the design draft's 533 + 16 d,
and a pair of theorems carried 855 beside them; the spec now gives one figure
and the pair is gone.

## Where the sizes differed from the spec

The spec's first figures for `commitment_signed` were arithmetic done by hand.
The model was not adjusted to match them, and three things came out of it that
the hand arithmetic did not say. The spec's appendix A now takes its figures
from the theorems, so the two agree; the table records what the model found.
Every count the spec gives (70, 10, 54) is a theorem.

| Hand arithmetic | Lean | Why |
|---|---|---|
| Each HTLC adds a fixed number of bytes to a fixed remainder. | True from the second HTLC on. With today's sizes the message is 1,418 bytes with no HTLC and 2,330 with one, so the first HTLC adds 912 and the second 914, and each later one 910. | A TLV length below 253 takes one byte and from 253 to 65,535 three. An empty list of 132-byte signatures has a one-byte length, one entry (132 bytes) still has a one-byte length, and two (264 bytes) need three. The SHRINCS list's length goes to three bytes with its first entry. |
| PTLCs the sender offered fit beside the same remainder as HTLCs. | The other fields are 8 bytes more once the claim lists are present, 1,432 against 1,424: 54 take 65,044 bytes and 55 take 66,222. | The two claim lists, types 70 and 72, each add a type byte and a three-byte length. The count is unchanged. |
| The stateful commitment signature was "about 855" in one place, 853 in another and 854 as measured. | The count of 70 does not depend on which is used: `csLen_htlcs_general` gives the size for any figure. | The three figures were one formula, an approximation of it and a rounding. The spec's README, "Encodings", now gives the formula, and 854. |

The remainder includes the message's two-byte type, as the 65,535-byte
transport limit does.

## Choices where the spec is silent or ambiguous

| Point | Choice |
|---|---|
| `p521_htlc_signatures` and `hybrid_p521_htlc_signatures` mix 132-byte signatures with 133-byte pre-signatures (rule PT17), and the bytes do not say which entry is which. | The value type is indexed by the receiver's commitment's `Shape`, the kind of each output in order, which the receiver computes before it checks the message (rule SG3, step 2). Without the shape the list cannot be parsed. |
| Whether the claim lists, types 70 and 72, are sent when empty. | Left out when empty, and rejected when present and empty, so each list has one encoding. |
| Whether the HTLC lists, types 54, 56 and 64, are sent when empty. | Always present, since rule MC9 fails a message with a field absent. |
| Whether the nonce lists of types 22 and 62 may be empty. | Allowed; the spec says one entry per funding transaction (rule MV2) but not that the list is non-empty. |
| BOLT 2's `signature` field "set to zero bytes" (rule MC1). | 64 bytes of value zero, so the field still takes 64 bytes. The decoder keeps any 64 bytes, since the receiver ignores the field. |
| What a receiver does with `num_htlcs` other than 0. | Rejects it: BOLT 2's 64-byte HTLC signatures would follow, and the spec gives them no meaning. |
| `point521` "one parity byte, then the x coordinate". | Any 67 bytes. Which parity values are allowed, and whether x is on the curve, is left to point validation, which is not modelled. |
| `turn_unfinished` in `channel_reestablish` (turn protocol, rule E2). | Type 74 with an empty value, present exactly when the flag is set, as the spec now says. A record of type 74 with a value is rejected. |
| Which of the three signature fields a closing message carries, and that a transaction's ECC-leaf signature and its hybrid set come together (rule CL2). | Each of the six fields of `closing_complete` and `closing_sig` is optional on its own. The pairing, and that at least one transaction is signed, are checks of the receiver against the closing transaction and are not modelled. |
| The hybrid set of a closing signature holds a SHRINCS signature of variable length beside fixed-width MuSig2 data. | One TLV value: the MuSig2 part first, then the SHRINCS signature to the end of the value, with no length of its own. Its length must be one a SHRINCS signature can have. |
| A type number in `shutdown`, `closing_complete` and `closing_sig`. | Scoped to that message's stream, as PR 1330 scopes 5, 6, 7 and 22. Type 6 is a 200-byte value in `closing_complete` and a 66-byte value in `closing_sig`, and each schema reads its own. |
| BOLT 2's own TLVs in these messages, such as `channel_type` (1) and `upfront_shutdown_script` (0). | Not modelled. The strict decoders reject them; the lenient decoders drop type 1 and reject type 0. |
| Lists in a TLV have no count. | A list runs to the end of its value, and has fewer than 2^16 entries so its encoding fits a BigSize length. A 65,535-byte message cannot carry more. |
| `pq_funding_depth`. | One byte, any value. Rules MO2 and MO10 bound it against the reserve; that is a check of the receiver, not of the encoding. |

## The examples and what each depends on

`Tests.lean` encodes a `commitment_signed` with one HTLC, one PTLC the sender
offered and its two claim pre-signatures, decodes it back, and checks its size
against `csLen` and against the arithmetic. It does the same for a
`channel_reestablish` with and without `turn_unfinished`, a `shutdown`, a
`closing_complete` and a `closing_sig`. The other examples each give a
decoder one broken input. Each check below was removed, one at a time, in the
working tree, with any proof that no longer held replaced by `sorry` for that
run only, and `lake build PqChain.Wire.Tests` was run. In every case the
examples named failed, and the build passed again after the change was undone.

| Check removed | Examples that failed |
|---|---|
| The strictly increasing types of a stream, replaced by no condition | types 4 then 2; type 2 twice |
| The same, replaced by non-decreasing | type 2 twice |
| BigSize's shortest-form rule | the three long forms; type 2 as `fd 00 02`; a non-minimal length |
| The check that a TLV length does not run past the input | a length of 3 with 2 bytes left |
| That a value leaves no bytes over | a 201-byte `partial_signature_with_nonce`; a 266-byte P-521 HTLC list for a 265-byte shape |
| The SHRINCS length bounds, replaced by at most 5,777 | 547, 4,620 and 5,776 bytes, bare and prefixed |
| The schema's check that a stream encodes back to itself | an unknown odd type in the strict decoder; an unknown even type; a present and empty claim list |
| The lenient decoder's check for unknown even types | an unknown even type in the lenient decoder |
| `num_htlcs` must be 0 | `num_htlcs` of 1 |
| The message type must be 132 | type 133 |
| That a flag's value is empty (run on 2026-12-12) | a `turn_unfinished` field with a one-byte value |

The other examples added on 2026-12-12, for `shutdown`, `closing_complete`
and `closing_sig`, were not put through this exercise. A `turn_unfinished`
with a value inside a whole `channel_reestablish` is also rejected by the
schema's check that a stream encodes back to itself, so that example alone
does not depend on the flag's own check.

A value that is too short, such as a 199-byte `partial_signature_with_nonce`,
is rejected by btclean's `Bytes n` decoder, whose width is part of its type: the
check cannot be removed without the codec failing to type-check, so it was not
part of this exercise.

## Axioms

`Axioms.lean` prints the axioms of every instance, schema and theorem in the
table above and fails the build if a list changes. Each list is a subset of
`propext`, `Classical.choice` and `Quot.sound`, the three axioms of Lean's own
logic. No proof uses `bv_decide`, whose certificates btclean's audit admits as
extra axioms. Replacing one proof with `sorry` makes the build fail with
`sorryAx` in the list, and `make chain` also fails on any `sorry` warning.

## Not modelled

The TLV sets of `update_add_htlc` and `update_fulfill_htlc` (their TLVs, types
66 and 68, are modelled as fields); the ECC-leaves-disabled state, in which
the ECC-leaf fields are absent; the counts that rules MC9 and PT19 check
against the commitment; which closing transactions a closing message signs;
every cryptographic check; and BOLT 2's fixed fields of every message but
`commitment_signed`.

## The output trees and the transactions

Added on 2026-12-12. `PqChain.Script` states every output tree of [document
3](../../spec/03-transactions-and-scripts.md) and [document
4](../../spec/04-ptlcs.md) as a term of LeanScript's base-layer language, and
`PqChain.Tx` states every transaction as a Lean function that returns a value
of btclean's `Tx`. Both stand on btclean's model of the base layer
(`BtcLean.Script.Pq`), which is a proposal with no BIP text. Its rule is
`verifyOutput`, and "the rule accepts" below always means that rule.

Nothing here says the channel is secure. No theorem assumes or concludes that
a signature cannot be forged, and none is about a hash collision except
through the hypothesis `Output.Binding`, which says that the proofs of a tree
bind its leaves. A completed adaptor signature is an ordinary P-521 signature
to the script rule, so the PTLC scripts and transactions are stated with
ordinary signatures and the point lock is not modelled.

### Files

| File | What it holds |
|---|---|
| `PqChain/Script/Frags.lean` | The hash lock with a size check, `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <h> OP_EQUALVERIFY`, as a fragment with its run proofs, `Frag.sigByHash`, a signature under a key given by its SHA-256, `KeyHashBinding`, and `Signed`. |
| `PqChain/Script/Trees.lean` | **Every output tree, as a `merkleroot` block, with the scripts of its leaves printed and checked.** |
| `PqChain/Script/Keys.lean` | The records `FundingKeys`, `CommitKeys`, `PaymentKeys` over btclean's key types. |
| `PqChain/Script/Core.lean` | The blocks applied to the records: the name of each leaf and tree that the theorems use, each with a lemma by `rfl` that it is the term in core constructors. |
| `PqChain/Script/Spend.lean` | `Active`, `Via` and the two directions between `verifyOutput` and a leaf's meaning. |
| `PqChain/Script/ToRemote.lean` | Lengths, meaning and spend theorems of `to_remote`. |
| `PqChain/Script/HtlcLeaves.lean` | Length and meaning of each HTLC and PTLC leaf. |
| `PqChain/Script/HtlcTree.lean` | The spend theorem of the six-leaf tree, and each leaf's spend and room lemmas. |
| `PqChain/Script/Outputs.lean` | The spend theorem and the ECC-disabled theorem of each tree, and the proof lengths. |
| `PqChain/Script/Sizes.lean` | The witness size method of appendix A and every row of its witness tables. |
| `PqChain/Script/Axioms.lean` | The axiom audit of both namespaces. |
| `PqChain/Tx/Build.lean` | The input plan of a base-layer spend, `assemble_accepted`, `weight`, `vsize`. |
| `PqChain/Tx/Channel.lean` | Every transaction. |
| `PqChain/Tx/Sizes.lean` | The transaction size method of appendix A and both of its tables. |
| `PqChain/Tx/Tests.lean` | `#guard` checks on one channel built with toy signature schemes. |

### The trees as `merkleroot` blocks

Changed on 2026-12-12. `Trees.lean` writes each tree in btclean's surface
syntax for a base-layer output, the `merkleroot` command: one line per
leaf, with the leaf's kind, its name in the specification and its
requirements in script order. Two of the blocks of this package:

```lean4
merkleroot toRemote (remote : P521Key) (remotePqPayment : ShrincsKey) where
  | ecc    to_remote_ecc    => sig remote
  | hybrid to_remote_hybrid => sig remote, sig remotePqPayment

merkleroot receivedHtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (paymentHash revHash : Hash256) (cltvExpiry : LockValue) where
  | ecc    htlc_revoke_ecc         => sig revocation
  | ecc    received_timeout_ecc    => sig remoteHtlc, after cltvExpiry
  | ecc    received_success_ecc    => sha256EqualVerify paymentHash, sig localHtlc, sig remoteHtlc
  | hybrid htlc_revoke_hybrid      => sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid received_timeout_hybrid => sig remoteHtlc, sig remotePqPayment, after cltvExpiry
  | hybrid received_success_hybrid =>
      sha256EqualVerify paymentHash, sig localHtlc, sig localPqHtlc, sig remoteHtlc,
      sig remotePqHtlc
```

and one of the two that are btclean's worked examples, used by import:

```lean4
merkleroot toLocal (delayed revocation : P521Key) (pqDelayed pqRevocation : ShrincsKey)
    (delay : LockValue) (revHash : Hash256) where
  | ecc    delay_ecc     => sig delayed, older delay
  | ecc    revoke_ecc    => sig revocation
  | hybrid delay_hybrid  => sig delayed, sig pqDelayed, older delay
  | hybrid revoke_hybrid => sig revocation, sha256Unsized revHash, sig pqRevocation
```

| Block | From | Output |
|---|---|---|
| `funding` | this package, since 2026-12-21 | the funding output |
| `toLocal` | btclean | `to_local` and the second-level output |
| `offeredHtlc` | btclean | the offered HTLC output |
| `toRemote` | this package | `to_remote`, a wallet output and the PTLC-claim output |
| `receivedHtlc` | this package | the received HTLC output |
| `offeredPtlc` | this package | the offered PTLC output |
| `receivedPtlc` | this package | the received PTLC output |

A `hybrid` leaf is a PQC leaf that the command checks to hold a P-521 key
and a SHRINCS key. After each block the file has the output of `#script`,
the scripts read from the elaborated leaves, under `#guard_msgs`, so the
build fails if a script changes:

```text
leaf to_remote_ecc (ECC): <remote> OP_CHECKSIG
leaf to_remote_hybrid (PQC): <remote> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIG
```

`sha256EqualVerify` is a word this package adds to the command's
vocabulary. The received success leaves start with `OP_SIZE 32
OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUALVERIFY`, and btclean's
`sha256` word ends in `OP_EQUAL OP_VERIFY` when it is not the last
requirement, one byte more (btclean issue 61). The word is the fragment of
`Frags.lean` under a name in the vocabulary's namespace, so the block
takes it as it takes `sig`.

`sigByHash` is a second such word, added on 2026-12-21 for `funding_hybrid`
(FO3): `OP_DUP OP_SHA256 <SHA256(key)> OP_EQUALVERIFY OP_CHECKSIGVERIFY`. It
takes two witness items, the key above its signature. Its meaning is what the
script checks: a non-empty key with the SHA-256 of the block's key, and an
item signed for the key supplied. `FundingKeys.spend_iff` and
`disabled_spend_iff` say that much. That the key supplied is `P_agg` needs
`KeyHashBinding`, that no other string has the SHA-256 of `P_agg`, which is a
named hypothesis and not proved; `disabled_spend_agg` and `Funding.agg` take
it. `FundingKeys.root_of_hash` says two sets of funding keys with the same
`SHA256(P_agg)`, SHRINCS keys and `funding_ecc` leaf hash have the same root,
which is what a gossip verifier uses. The `hybrid` word counts only the keys of
`sig`, so the block writes this leaf as `pqc`, the same kind of leaf, and
btclean's printer shows opcode 118, `OP_DUP`, as `OP_UNKNOWN_118`.

For each block the command generates the branch names, each branch's leaf,
the output, a witness builder and four theorems: `spend` (an accepted
spend is a spend of some branch whose meaning holds), `spend_eccDisabled`,
`spend_of_eval` and `witness_sound`. The theorems of this package do not
use them yet. They are stated over the names of `Core.lean`, which applies
each block to a key record. Each name there is a block's output or a
block's branch, and an `_eq_core` lemma proves by `rfl` that it is the term
the package defined with core constructors before the change. A leaf's
script is a function of its term, so no script changed.

One thing did change. A block puts six leaves in a balanced tree in the
order written, each half `branch(first, branch(second, third))`, so each
six-leaf block lists the revocation leaf first and builds
`branch(revoke, branch(timeout, success))` where the earlier term was
`branch(branch(timeout, success), revoke)`. A branch hash sorts its two
children, and two theorems say the difference cannot be seen on chain:
`htlcTree_root_eq_spec` (the root is that of the tree as rule HT1 writes
it) and `htlcTree_mem_proofs_iff_spec` (each leaf has the same proof in
both). The order of the leaves in the tree is the block's, so the index of
a leaf moved: in each half the revocation leaf is first, then the timeout
leaf, then the success or claim leaf. `secondLevelLeaf`, `ptlcClaimTx` and
the tests name leaves by index and were changed to match. `htlcTree_proofs`
lists the proof lengths in the new order, and `offeredHtlc_leaf` and
`offeredPtlc_leaf` of `Props/Built.lean` are stated at the new indices: the
two-key leaves of an offered HTLC at 1 and 4, the claim leaves of an
offered PTLC at 2 and 5.

The key types are btclean's: `P521Key`, `ShrincsKey`, `Hash256` and
`LockValue`. The package's `PqKey`, `Digest` and `LockTime` are now
abbreviations of the last three and are used only in `PqChain.Props`.

### Outputs

Every tree is a block of `Trees.lean`, and the definitions below are the
names `Core.lean` gives it over a key record. Each spend theorem lists exactly
the witnesses the rule accepts for the tree's root, under `Output.Binding`
and `Active` (the lock-time flags are on, and an accepted SHRINCS signature
is at least 49 bytes). Each ECC-disabled theorem is the same statement for a
rule with `eccDisabled`, where only the hybrid spends remain.

| Output | Rule | Definition | Spend theorem | ECC disabled |
|---|---|---|---|---|
| Funding | FO3 to FO5 | `FundingKeys.output` | `FundingKeys.spend_iff` | `FundingKeys.disabled_spend_iff` |
| `to_local` | CT6 | `CommitKeys.toLocalOutput` | btclean's `ToLocal.spend_iff` | `CommitKeys.toLocal_disabled_spend_iff` |
| `to_remote`, PTLC-claim output | CT7, PT12 | `PaymentKeys.output` | `PaymentKeys.spend_iff` | `PaymentKeys.disabled_spend_iff` |
| Offered HTLC | HT1 | `CommitKeys.offeredHtlc` | `offeredHtlc_spend_iff` | `offeredHtlc_disabled_spend_iff` |
| Received HTLC | HT2 | `CommitKeys.receivedHtlc` | `receivedHtlc_spend_iff` | `receivedHtlc_disabled_spend_iff` |
| Second-level output | HT5 | `CommitKeys.secondLevel`, the `to_local` tree | as `to_local` | as `to_local` |
| Offered PTLC | PT7 | `CommitKeys.offeredPtlc` | `offeredPtlc_spend_iff` | `offeredPtlc_disabled_spend_iff` |
| Received PTLC | PT10 | `CommitKeys.receivedPtlc` | `receivedPtlc_spend_iff` | `receivedPtlc_disabled_spend_iff` |
| Anchor | CT9 | `PqChain.Tx.anchorOut` | none: it is not a base-layer output | |

Script lengths are theorems for every choice of keys, and each equals the
figure of appendix A. The two received timeout leaves take the hypothesis that
`cltv_expiry` is a three-byte number, and the two delay leaves that
`to_self_delay` is a two-byte number, as the appendix assumes.

| Leaf | Spec | Lean | Theorem |
|---|---:|---:|---|
| `funding_ecc`, `funding_hybrid` | 68, 137 | 68, 137 | `FundingKeys.script_lengths` |
| `to_local` delay, ECC and hybrid | 72, 122 | 72, 122 | btclean's `delayEcc_script_length`, `delayHybrid_script_length` |
| Revocation, ECC and hybrid | 68, 153 | 68, 153 | `revokeEcc_script_length`, `revokeHybrid_script_length` |
| `to_remote`, ECC and hybrid | 68, 118 | 68, 118 | `PaymentKeys.ecc_script_length`, `PaymentKeys.hybrid_script_length` |
| Offered timeout, ECC and hybrid | 136, 236 | 136, 236 | `timeoutEcc_script_length`, `timeoutHybrid_script_length` |
| Offered success, ECC and hybrid | 107, 157 | 107, 157 | `offeredSuccessEcc_script_length`, `offeredSuccessHybrid_script_length` |
| Received success, ECC and hybrid | 175, 275 | 175, 275 | `receivedSuccessEcc_script_length`, `receivedSuccessHybrid_script_length` |
| Received timeout, ECC and hybrid | 73, 123 | 73, 123 | `receivedTimeoutEcc_script_length`, `receivedTimeoutHybrid_script_length` |
| PTLC claim, ECC and hybrid | 136, 186 | 136, 186 | `claimEcc_script_length`, `claimHybrid_script_length` |
| Proofs at depth 1, 2 and 3 | 33, 65, 97 | 33, 65, 97 | `pair_proofs`, `quad_proofs`, `htlcTree_proofs` |

### Witness sizes

`witnessSize` restates the method of appendix A, section 1, and
`witnessSerializedSize_eq` and `via_size` prove that it is btclean's
serialized witness size on any spend through a leaf. The "Spec" column is the
appendix's figure, and Lean reproduces every one of them from the sizes the
appendix assumes (`PqChain.Script.Spec`, by `#guard`). The "Model" column is
the size of the witness the base-layer model accepts (`PqChain.Script.Model`),
and `Tx/Tests.lean` checks that the witnesses of transactions it builds have
these sizes.

The two columns differ for two reasons, and no figure was adjusted:

1. In the model a SHRINCS item always ends in a hash-type byte (base-layer
   assumption 4). The appendix counts the bare signature. One byte for each
   SHRINCS signature.
2. In the model a P-521 item with a hash type other than `SIGHASH_DEFAULT` is
   133 bytes. Rules HT6 and PT13 give `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`
   to the remote node's signature on a second-level transaction and to the
   owner's on a PTLC-claim transaction. The appendix counts 132. One byte for
   each such signature.

| Spend | Spec | Model | Difference |
|---|---:|---:|---|
| Funding, ECC | 237 | 237 | |
| Funding, hybrid, stateful | 2,087 | 2,089 | 2 SHRINCS |
| Funding, hybrid, one stateless | 7,010 | 7,012 | 2 SHRINCS |
| Funding, hybrid, both stateless | 11,933 | 11,935 | 2 SHRINCS |
| `to_local` or second-level delay, ECC | 273 | 273 | |
| `to_local` or second-level delay, hybrid | 874 | 875 | 1 SHRINCS |
| `to_remote`, ECC | 237 | 237 | |
| `to_remote`, hybrid | 838 | 839 | 1 SHRINCS |
| Offered HTLC or PTLC timeout, received PTLC success, ECC | 502 | 503 | 1 flagged P-521 |
| The same, hybrid | 1,896 | 1,899 | 2 SHRINCS, 1 flagged P-521 |
| Offered HTLC success by the remote, ECC | 373 | 373 | |
| Offered HTLC success by the remote, hybrid | 974 | 975 | 1 SHRINCS |
| Received HTLC success, ECC | 574 | 575 | 1 flagged P-521 |
| Received HTLC success, hybrid | 1,970 | 1,973 | 2 SHRINCS, 1 flagged P-521 |
| Received HTLC or PTLC timeout by the remote, ECC | 306 | 306 | |
| Received HTLC or PTLC timeout by the remote, hybrid | 907 | 908 | 1 SHRINCS |
| Revocation, ECC | 269 | 269 | |
| Revocation, hybrid | 938 | 939 | 1 SHRINCS |
| `to_local` or second-level delay, hybrid, stateless | 6,103 | 6,104 | 1 SHRINCS |
| `to_local` revocation, hybrid, stateless | 6,167 | 6,168 | 1 SHRINCS |
| `to_remote`, hybrid, stateless | 6,067 | 6,068 | 1 SHRINCS |
| Offered success by the remote, hybrid, stateless | 6,203 | 6,204 | 1 SHRINCS |
| Received timeout by the remote, hybrid, stateless | 6,136 | 6,137 | 1 SHRINCS |
| PTLC claim, ECC | 502 | 503 | 1 flagged P-521 |
| PTLC claim, hybrid | 1,103 | 1,105 | 1 SHRINCS, 1 flagged P-521 |
| PTLC claim, hybrid, remote node stateless | 6,332 | 6,334 | 1 SHRINCS, 1 flagged P-521 |

The appendix's virtual-byte column is reproduced too (`vb`).

### Transactions

Each function is in `Tx/Channel.lean` and builds its transaction with
btclean's assembler, so the result is a `Tx` that btclean's codec serializes.

| Transaction | Rule | Function | Theorems |
|---|---|---|---|
| Funding | FO6 | `fundingTx`, `fundingOut` | `spendTx_accepted` |
| Commitment | CT1 to CT5, CT9 | `Commitment.tx`, `Commitment.outputs` | `Commitment.tx_accepted`, `Commitment.tx_fields` |
| HTLC-timeout, HTLC-success, PTLC-timeout, PTLC-success | HT4 to HT6, PT11 | `secondLevelTx` | `secondLevelTx_accepted`, `secondLevelTx_fields` |
| PTLC-claim | PT12 | `ptlcClaimTx` | `ptlcClaimTx_accepted`, `ptlcClaimTx_fields` |
| Cooperative close | CL1, CL3 | `closingTx` | `closingTx_accepted` |
| `to_local` and second-level sweep | document 3, section 6.2 | `toLocalSweep` | `spendTx_accepted` |
| `to_remote` sweep, any other one-leaf spend, a revocation | document 3, section 6.2, FC6 | `toRemoteSweep`, `spendTx` | `spendTx_accepted` |
| Fee-paying child | FC3 | `feeChild` | `feeChild_accepted` |

**What an acceptance theorem shows.** Each `*_accepted` theorem is an
instance of `assemble_accepted`: if the function returns a transaction, the
witness of its base-layer input is accepted by `verifyOutput` for the root of
the tree it spends, in the spend of that input by that transaction. The
`*_fields` theorems give the version, lock time, sequence and outputs of the
returned transaction.

**What it does not show.** It does not show that the function returns a
transaction. The function returns none when a signing oracle gives a
signature the rule's verification parameters refuse, or when a lock is not
met, and whether an oracle's signatures verify is a property of a signature
scheme that these layers do not model (for P-521, `PqChain.Ecc.sign_verifies`
states it of libp521's signer). `Tx/Tests.lean` runs every function with toy
schemes and gets a transaction from each. The theorems say nothing about who
can make a signature, about fees, about the consensus rule beyond what the
`#guard` checks evaluate, or about any input that is not a base-layer
output. btclean's `Output.verifyOutput_of_signed` is not used: it covers
`SIGHASH_DEFAULT` only, and the second-level transactions need another hash
type, so `Keyring.item` makes the item under any hash type and the satisfier
checks it.

Transaction sizes in virtual bytes. `txVsize` restates the method of
appendix A, section 3, and reproduces every figure of its two tables from the
appendix's witness sizes (`PqChain.Tx.Spec`). The "Model" figures are the
sizes of the transactions the functions above return, measured as
`vsize` on btclean's serialization (`Tests.built`), and they equal `txVsize`
on the model's witness sizes. The ECC column has no difference. Every
difference in the other two columns is the SHRINCS hash-type byte.

| Transaction | ECC | Stateful, spec | Stateful, model | Stateless, spec | Stateless, model |
|---|---:|---:|---:|---:|---:|
| Funding | 297 | 598 | 598 | 3,212 | 3,213 |
| Cooperative close | 197 | 660 | 660 | 3,121 | 3,122 |
| Commitment, no HTLCs | 210 | 673 | 673 | 3,134 | 3,135 |
| Fee-paying child | 195 | 346 | 346 | 1,653 | 1,653 |
| `to_local` sweep | 163 | 313 | 314 | 1,621 | 1,621 |
| `to_remote` sweep | 154 | 304 | 305 | 1,612 | 1,612 |
| Open, then cooperative close | 494 | 1,258 | 1,258 | 6,333 | 6,335 |
| Open, then force close | 1,019 | 2,234 | 2,236 | 11,232 | 11,234 |
| Force close alone | 722 | 1,636 | 1,638 | 8,020 | 8,021 |
| Cooperative close, one node stateless | | 1,890 | 1,891 | | |

A row with one or two more witness bytes keeps its virtual size when the
rounding absorbs them.

### Choices where the spec is silent or ambiguous

| Where | What the spec says | What is modelled |
|---|---|---|
| CT3, output order | "ordered as BOLT 3 orders them" | By amount, then script bytes, then `cltv_expiry` (`Candidate.le`). |
| CT3, presence of `to_local` and `to_remote` | "under BOLT 3's and PR 1330's conditions" | Present when the amount is at least `dust_limit_satoshis`. |
| CT9, the anchor | The amount is "the trimmed and rounded value, capped at 240 satoshis"; the rule was not read from BOLT 3. | Always present. Its amount is the sum of the trimmed amounts, capped at 240. The transaction's amounts are whole satoshis; the millisatoshis that rounding leaves out when a commitment is built from the ledger go to the miner, not to the anchor (see [the ledger](#the-ledger)). A trimmed sum over 240 leaves the rest as fee, which CT1's "pays zero fee" does not mention. |
| CT2 | The obscuring factor is provisional. | `Commitment.obscured` is an input. `obscuringFactor` is BOLT 3's hash over whatever encoding it is given. |
| Funding, closing, sweeps, child | No version, lock time or sequence is given. | Parameters, except that the child is version 3. |
| CL7 | The forms of a closing output script are not specified. | `closingTx` takes the outputs as given. The size row uses two outputs of the new type, as the appendix does. |
| HT1, HT2 | HT1 writes the pair of each half before the revocation leaf, and HT2 does not say which sibling position each received leaf takes. | The order of the blocks of `Trees.lean`, which put the revocation leaf of a half before the pair. A branch sorts its children, so the root and the proofs do not depend on it (`htlcTree_root_eq_spec`, `htlcTree_mem_proofs_iff_spec`). |
| Document 3, sections 4.1 and 4.5, and document 4, section 5.2: the lock-time leaves | The received timeout leaves end in `OP_CHECKLOCKTIMEVERIFY`, and the delay leaves in `OP_CHECKSEQUENCEVERIFY`. | A script must leave a true value, so such a leaf can only be spent when its `cltv_expiry` or `to_self_delay` is not 0. The spend theorems carry that condition. |
| PT10 | The received PTLC success leaves. | They are byte for byte the offered timeout leaves, `timeoutEcc` and `timeoutHybrid`, so one script serves both. |
| HT6 and PT13 against appendix A | The remote node's signatures use `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`; the appendix counts 132 bytes for them. | 133 bytes, as the model requires. |
| BL6 against appendix A | A SHRINCS signature takes a sighash flag; the appendix counts no byte for it. | Every SHRINCS item carries the byte, as the model requires. |

### Axioms of this layer

`PqChain/Script/Axioms.lean` fixes the axioms of every theorem named above.
Each list is a subset of Lean's three and one axiom of btclean,
`BtcLean.CompactSize.decode_encode._native.bv_decide.ax_1_5`, a `bv_decide`
certificate that btclean's audit admits. btclean's definition of
`verifyOutput` depends on it, so every theorem that mentions the rule lists
it. No proof in this package uses `bv_decide`, and the package adds no axiom.

### What is not done

The message flows. The point lock of a PTLC, the adaptor signature scheme
and MuSig2 are not in this layer: the trees take one P-521 key, and
`PqChain.Ecc` builds `P_agg` as a MuSig2 aggregate and instantiates the
adaptor scheme. The fee and relay rules of version 3 transactions are in
[the channel on a chain](#the-channel-on-a-chain), not here. The inputs a broadcaster adds to a second-level or PTLC-claim
transaction to pay its fee: `secondLevelTx` and `ptlcClaimTx` return the
one-input, one-output transaction that the nodes sign. The key records hold
the derived keys; `PqChain.Ecc.commitKeys` derives the P-521 ones from the
basepoints (KY1 to KY3).

## The channel's on-chain properties

Added on 2026-12-12. `PqChain.Props` is the layer above the spend theorems.
A spend theorem says which witnesses the rule accepts for one output.
`PqChain.Props` collects them into statements about the channel: which
roles' signatures every accepted spend of an output carries, which spends
wait for a lock, what a spend puts on chain for the other node to read, and
what a signature made in advance fixes.

**Nothing here says the channel is secure, and none of these theorems is a
security statement.** Each has the form "if the rule accepts this witness,
then the witness contains such and such". None says who can produce a
witness. Unforgeability of P-521 Schnorr and of SHRINCS, preimage and
collision resistance of SHA-256, and the hardness of discrete logarithms on
P-521 are not assumed, not axioms and not proved. Where a theorem needs
such a fact it takes it as a hypothesis that its statement names. The last
column of the table below says what a reader has to add, from outside this
package, to read a row as a statement about who can take an output. The
base layer is a proposal with no BIP text, and the adaptor signature is a
libp521 draft with no security proof.

### Files

| File | What it holds |
|---|---|
| `PqChain/Props/Basic.lean` | `Accepts`; what a check of a P-521 or SHRINCS key asks of a witness item (`VerifiesP521`, `VerifiesShrincs`, `signed_p521_iff`, `signed_shrincs_iff`); `SignedThrough` and `Carries`; the two lock checks written out on the spending transaction (`SequenceMet`, `LockTimeMet`). |
| `PqChain/Props/Paths.lean` | The eight spending paths, each with its ECC and its hybrid leaf, and for each output the theorem that an accepted spend is along one of its paths. `toLocal_spend_iff`, btclean's theorem in the vocabulary of the others. |
| `PqChain/Props/Roles.lean` | Item 1: whose signatures every accepted spend of each output carries, by role, and the hybrid form. |
| `PqChain/Props/Delay.lean` | Item 2: the owner's delay. |
| `PqChain/Props/Revocation.lean` | Item 3: what a revocation spend holds, and the paths left when it is not available. |
| `PqChain/Props/Htlc.lean` | Item 4: the preimage and the expiry. |
| `PqChain/Props/Adaptor.lean` | Item 6: the adaptor interface, and that a PTLC claim reveals the scalar. |
| `PqChain/Props/Disabled.lean` | Item 7: ECC leaves disabled. |
| `PqChain/Props/Sighash.lean` | Item 5: what a signature of hash type `0x83` fixes, and second-level binding. |
| `PqChain/Props/Built.lean` | That the builder's witness is a spend through the leaf at the index the builder chose. |
| `PqChain/Props/Tests.lean` | Theorems about the built transactions, `#guard` checks on the toy channel, and a degenerate model of the adaptor interface. |
| `PqChain/Props/Axioms.lean` | The axiom audit of this layer. |

"Local" is the commitment's owner and "remote" is the node that signed it,
as in `CommitKeys`. A theorem is stated against the named trees and their
spend theorems, and unfolds no tree.

### The paths

`Paths.lean` gives each output its paths. Every later theorem is about a
path, so it holds for every output with that path.

| Output | Theorem | Every accepted spend is |
|---|---|---|
| `to_local`, second level | `toLocal_paths` | `Delayed` or `Revocation` |
| `to_remote`, PTLC-claim output | `toRemote_paths` | `Payment` |
| Offered HTLC | `offeredHtlc_paths` | `TwoKey`, `RemoteSuccess` or `Revocation` |
| Received HTLC | `receivedHtlc_paths` | `RemoteTimeout`, `OwnerSuccess` or `Revocation` |
| Offered PTLC | `offeredPtlc_paths` | `TwoKey`, `Claim` or `Revocation` |
| Received PTLC | `receivedPtlc_paths` | `RemoteTimeout`, `TwoKey` or `Revocation` |

`TwoKey` is a spend through a two-key leaf, the leaf a second-level
transaction spends. Each path's ECC case holds the fact that ECC leaves are
enabled.

### Summary of the properties

In the hypotheses column, "binding" is `Output.Binding` for the tree at
hand, the hypothesis that no tagged-hash input of that tree has a second
preimage, and `Active` is the spend theorems' standing hypothesis. Every row
has both unless it says "none".

`Output.Binding` quantifies over every byte string: for each tagged-hash
input `x` of the tree, no `y` other than `x` has the same tagged hash. Of a
256-bit hash over inputs of any length that is strictly false, since
collisions exist, so the hypothesis stands for "none is found" and a
theorem under it is to be read that way. btclean states it in this form and
the spend theorems inherit it. `SighashBinding` and `OutputHashBinding` are
different: each is about the two inputs at hand and says that those two do
not collide, which can be true.

| Property | Theorem | Hypotheses | What a reader must add to read it as a security statement |
|---|---|---|---|
| 1. Every accepted spend of `to_local` or a second-level output carries a P-521 signature under the owner's delayed key or the revocation key | `toLocal_roles` | binding, `Active` | Unforgeability of P-521 Schnorr under both keys at the spending transaction's message; that each key's holder signed nothing else |
| 1. Every accepted spend of `to_remote` carries one under the remote node's payment key | `toRemote_roles` | binding, `Active` | The same, for `remotepubkey` |
| 1. Every accepted spend of an HTLC or PTLC output carries one under the remote node's HTLC key or the revocation key | `offeredHtlc_roles`, `receivedHtlc_roles`, `offeredPtlc_roles`, `receivedPtlc_roles` | binding, `Active` | The same, for `remote_htlcpubkey` and `revocation_pubkey`. To read it as "not on the owner's signatures alone", also that those keys differ as byte strings from the owner's keys, which nothing in a tree says |
| 1, hybrid. With ECC leaves disabled each of those spends also carries a SHRINCS signature under the named SHRINCS key of the same role | `toLocal_roles_disabled`, `toRemote_roles_disabled`, `offeredHtlc_roles_disabled` and the three like it | ECC leaves disabled, binding, `Active` | Unforgeability of SHRINCS under the key named; that its holder signed nothing else. Until ECC leaves are disabled every row holds with the P-521 signature alone (rule MD4) |
| 2. A spend of `to_local` or a second-level output without the revocation key's signature satisfies the relative lock `to_self_delay`: version at least 2, the input's sequence enabled and at least the delay | `toLocal_delay`, `secondLevel_delay`, `toLocal_delay_blocks` | binding, `Active`; for the last, `to_self_delay < 2 ^ 16` | BIP68 as the chain enforces it, which this package does not connect to; unforgeability under the revocation key; that the remote node watches the chain and acts within the delay |
| 3. A revocation spend carries the revocation key's signature, and with ECC leaves disabled a preimage of `per_commitment_hash` and the remote node's SHRINCS signature | `Revocation.p521`, `Revocation.hybrid` | none beyond the path | See the next row |
| 3. If no witness item is accepted under the revocation key, or ECC leaves are disabled and no witness item is a preimage of `per_commitment_hash`, no revocation spend is accepted, and the output is left with its other paths | `Unrevoked.not_revocation`, `toLocal_unrevoked`, `offeredHtlc_unrevoked`, `receivedHtlc_unrevoked`, `offeredPtlc_unrevoked`, `receivedPtlc_unrevoked` | `Unrevoked`, the witness-content form of "the secret of this commitment was not released"; binding, `Active` | The key derivation of rule KY1, which `PqChain.Ecc` models but this theorem does not use, with the hash to a scalar that the specification leaves open; hardness of discrete logarithms on P-521 and unforgeability of P-521 Schnorr; preimage resistance of SHA-256 at `per_commitment_hash` |
| 4a. A spend of an offered HTLC output that carries neither the owner's HTLC signature nor the revocation key's has a 32-byte preimage of the payment hash in its witness | `offeredHtlc_preimage` | binding, `Active` | Unforgeability under `local_htlcpubkey` and the revocation key, to read the two premises as "the owner did not sign and the commitment is not revoked"; that the owner sees the spend in time |
| 4a. A spend of a received HTLC output that is not the remote node's timeout spend, or whose transaction does not satisfy the lock `cltv_expiry`, and that does not carry the revocation key's signature, has that preimage in its witness | `receivedHtlc_preimage`, `receivedHtlc_preimage_before_expiry` | binding, `Active` | The same for the revocation key; that the remote node sees the spend in time |
| 4b. A spend of a received HTLC or PTLC output that carries neither the owner's HTLC signature nor the revocation key's satisfies the absolute lock `cltv_expiry` | `receivedHtlc_expiry`, `receivedPtlc_expiry` | binding, `Active` | The consensus rule for lock times, which this package does not connect to; unforgeability under `local_htlcpubkey` and the revocation key |
| 4b. The timeout of an offered HTLC has no lock in the script: a spend with no preimage and no revocation signature carries the remote node's signature on the spending transaction's message | `offeredHtlc_timeout_signed` | binding, `Active` | It says nothing about the lock time. For that, the last row of item 5, whose hypothesis `OnlySigned` a reader gets from the remote node having signed only the HTLC-timeout transaction's message under that key (HT4, HT6) and from unforgeability |
| 5. Two spends with the same view (version, lock time, the signed input with its sequence, the output it spends, the output at the input's index) have the same message under hash type `0x83` | `sigMessage_singleAcp_eq`, `leafMessage_singleAcp_eq` | one spent output for each input | Nothing: it says what the signature does not fix |
| 5. Two spends with the same message under hash type `0x83` have the same view | `singleAcpView_eq_of_sigMessage_eq` | `SighashBinding`, `OutputHashBinding`: the two `TapSighash` preimages and the two outputs' SHA-256 preimages do not collide | Collision resistance of SHA-256, for which the two hypotheses stand |
| 5. A spend through a two-key leaf, whose witness items that verify under `remote_htlcpubkey` are the signatures made in advance, has the lock time, the version and, at the input's index, the output of the transaction the remote node signed | `TwoKey.presigned`, `TwoKey.lockTime_of_presigned`, `TwoKey.output_of_presigned` | `OnlySigned` for every item of the witness and both two-key leaves: if the item is a P-521 signature item that verifies under `remote_htlcpubkey` on this spend's message, its hash type is `0x83` and that message is the `0x83` message of the pre-signed transaction. `PresignedBinding`, the two hypotheses of the row above | `OnlySigned` is not proved and is where unforgeability enters. A reader argues for it from two facts outside this package: the remote node signed only that message under that key, and P-521 Schnorr signatures are unforgeable, so the witness's builder had no other signature under the key. The theorem does not say that no other spend through the leaf is accepted. With ECC leaves disabled the same is needed of the SHRINCS signature, whose hash type is open (rule BL6) |
| 6. In a claim of an offered PTLC the first witness item, `local_htlcsig`, verifies under `local_htlcpubkey`, and in a success spend of a received PTLC `remote_htlcsig` (the first item of the ECC leaf, the second of the hybrid leaf) verifies under `remote_htlcpubkey`. By the interface's law, `extract` applied to any pre-signature for the same key and message whose nonce the item carries, and to its body, is a scalar of that pre-signature's point. The content of the row is the position of the item and its key, together with the law: `RevealsScalar` is equivalent to `VerifiesP521` for every interface (`revealsScalar_iff`). Nothing in it ties the item to hash type `0x83` or to the PTLC's point `T` | `claimEcc_reveals`, `claimHybrid_reveals`, `successEcc_reveals`, `successHybrid_reveals`, `offeredPtlc_claim_reveals`, `receivedPtlc_success_reveals` | binding, `Active`, and an `Adaptor` interface, whose two law fields are hypotheses about the scheme | That the other node holds a pre-signature under `T` for that key and message; that the signature in the witness completes it, which needs unforgeability under the key and that its holder made no other signature on that message; that the scheme satisfies the two laws at the level of bytes, which `PqChain.Ecc.adaptor` proves for libp521's scheme; hardness of discrete logarithms on P-521 |
| 6. A witness item of hash type `0x83` that verifies in a spend with the view of a pre-signed transaction, and that carries the nonce of a pre-signature which pre-verifies under `T` on the `0x83` message of that transaction, gives a scalar of `T` by `extract` | `VerifiesP521.reveals_presigned` | an `Adaptor` interface; the item's hash type is `0x83`; one spent output for each input; equal views; `preVerify` under `T` on the pre-signed message; `Completes` | That the item completes the other node's pre-signature (`Completes`), which needs unforgeability under the key and that its holder made no other signature on that message; that the scheme satisfies the two laws at the level of bytes, which `PqChain.Ecc.adaptor` proves for libp521's scheme; hardness of discrete logarithms on P-521 |
| 6. With `T2 = T1 + y*G`, a scalar of `T2` less `y` is a scalar of `T1` | `Adaptor.forward` | the interface's group structure | Nothing about the protocol follows from it alone |
| 7. With ECC leaves disabled no spend through an ECC leaf of any output is accepted | `ecc_leaf_rejected`, and `toLocal_no_ecc_spend`, `toRemote_no_ecc_spend`, `offeredHtlc_no_ecc_spend`, `receivedHtlc_no_ecc_spend`, `offeredPtlc_no_ecc_spend`, `receivedPtlc_no_ecc_spend` | ECC leaves disabled, binding, `Active` | Nothing: it is a fact about the rule's switch |
| 7. Each path is then its hybrid leaf with that leaf's SHRINCS signatures | `Delayed.hybrid`, `TwoKey.hybrid`, `RemoteSuccess.hybrid`, `OwnerSuccess.hybrid`, `RemoteTimeout.hybrid`, `Claim.hybrid`, `Payment.hybrid`, `Revocation.hybrid` | ECC leaves disabled | Unforgeability of SHRINCS under the keys named |
| 7. A PTLC claim or success spend then goes through the hybrid leaf, and its P-521 signature still reveals the scalar | `offeredPtlc_disabled_claim`, `receivedPtlc_disabled_success` | ECC leaves disabled, binding, `Active`, an `Adaptor` interface | As item 6. The point lock is carried by the P-521 check alone, so it is exactly as strong as P-521 (rule PT1) |

### How a hypothesis like unforgeability is stated

`Carries rule ctx d wit key` says that the witness is a spend of output `d`
through some leaf and that one of its items is accepted under `key`.
`SignedThrough.p521` and `SignedThrough.shrincs` write that out: an item of
the witness is a signature item whose body the rule's verification
parameter accepts under the key, on the BIP341 message of the spending
transaction for that leaf (`VerifiesP521`, `VerifiesShrincs`). That is the
statement a reader attaches unforgeability to. The verification functions
are parameters of the rule, so the theorems hold for the real schemes
whatever they turn out to be; `PqChain.Ecc` gives P-521's an
implementation.

A premise such as `¬ Carries rule ctx d wit k.revocation.1` is the
witness-content form of "the revocation key was not used". This layer has
no model of what a party knows, so it does not state "nobody can sign under
this key before the secret is released". It states what follows for a
witness that holds no such signature. `PqChain.Know.Exclusive` states the
other half above this layer, under a named no-forgery hypothesis: see
[what each party knows](#what-each-party-knows-and-that-a-step-exists).

### The adaptor interface and libp521

`Adaptor schemes` has the types `Scalar`, `Point` and `PreSig`, the
homomorphism `base` (`t ↦ t*G`), the functions `preVerify`, `adapt` and
`extract`, the relation `Completes` (the signature carries the
pre-signature's nonce), and three law fields. Since 2026-12-14,
`PqChain.Ecc.adaptor` is libp521's scheme as an instance, with the three
laws proved: see [its section](#adaptor-signatures).
`PqChain.Props.Tests.degenerate` is a model in which a
pre-signature is the scalar itself: it shows that the fields can hold
together and nothing more. An interface with no pre-signature at all
(`PreSig := Empty`) also satisfies the laws, over any scheme, so the
existence of an interface says nothing about the scheme.

| Field | libp521, `lean/AdaptorGroup.lean` | Difference |
|---|---|---|
| `adapt_equation`: a pre-signature that pre-verifies under `t*G`, completed with `t`, verifies | `adapt_equation`: for `t < n`, `z*G - e*P = ±(R - t*G)` gives `((z ± t) mod n)*G - e*P = ±R` | libp521 proves an identity between group elements for a given challenge. The field is about the byte-level `preVerify` and `verifyP521`. The step between them is argued in prose in libp521; `PqChain.Ecc.adapt_verifies` checks it |
| `extract_equation`: from a pre-signature that pre-verifies under `T` and a signature that verifies under the same key and message and carries its nonce, `extract` is a scalar of `T` | `extract_equation`: for `z < n`, the pre-verification equation and `Verify`'s equation for the same key, challenge and nonce point give `(±(s - z) mod n)*G = t*G` | The same. "Same key, message and nonce coordinate" gives "same challenge" only through the challenge hash, which the field assumes. Both conclude an equation between points, not between scalars |
| `adapt_completes`: a completed signature carries the pre-signature's nonce | none: `Adapt` copies `X(R)` by definition | Stated as a field because the interface is abstract |

libp521's `Adapt` and `Extract` are partial and `Extract` takes `T` and
checks its result against it. The interface's functions are total and
`extract` does not take `T`. The side conditions `t < n` and `z < n` are
absorbed into the abstract types.

### The checks on the toy channel

`PqChain/Props/Tests.lean` evaluates the properties on the channel of
`PqChain/Tx/Tests.lean`, through ECC leaves and through hybrid leaves, with
toy signature schemes that anyone can sign under:

- the remote node's success spend of the offered HTLC and the owner's
  HTLC-success transaction have the preimage in the witness, and the
  HTLC-timeout transaction does not;
- the sweep of `to_local` satisfies the relative lock of 144 blocks, and
  the revocation spend, which is accepted, does not;
- the remote node's timeout spend of the received HTLC satisfies the
  absolute lock, and the HTLC-timeout transaction has the lock time
  `cltv_expiry`;
- an HTLC-timeout transaction with a fee-paying input and a change output
  added has the view of the one-input transaction, both inputs are
  accepted, the remote node's signature items are byte for byte those of
  the one-input transaction, and the owner's are not;
- every item of that transaction's witness satisfies `OnlySigned` for
  `remote_htlcpubkey` against the one-input transaction, for both two-key
  leaves (`onlySigned_iff` says the function evaluated decides it), one
  item does verify under that key with hash type `0x83`, and the check
  fails against a different transaction. So the hypothesis of
  `TwoKey.presigned` is satisfiable and holds where it should;
- the owner's signature on the PTLC-claim transaction is the first witness
  item, 133 bytes, with hash type `0x83`.

Three theorems are about every built transaction, not the toy channel.
Each names the one path the built transaction takes, from the leaf index
the builder chose (`assemble_spends` in `Built.lean`), with no binding
hypothesis: `secondLevelTx_offeredHtlc_twoKey` concludes `TwoKey`,
`ptlcClaimTx_reveals` concludes `Claim` and `ClaimReveals`, and
`toLocalSweep_delay` concludes `Delayed`. `ptlcClaimTx_reveals` does not say
that the builder's signature has hash type `0x83` or completes a
pre-signature: the builder signs with the material it is given.

### Axioms of this layer

`PqChain/Props/Axioms.lean` fixes the axioms of 89 theorems and
definitions of this layer. Each list is a subset of Lean's three and the one
`bv_decide` certificate inherited from btclean's CompactSize codec.
`Adaptor.extract_adapt` depends on no axiom. This layer adds none.

### What this layer does not do

- **Knowledge.** This layer has no model of what a party knows or can
  compute. Item 3 is stated in its witness-content form for that reason.
  "Only the holder of a key can spend" is stated above it, in
  `PqChain.Know.Exclusive`, under named no-forgery hypotheses: see
  [what each party knows](#what-each-party-knows-and-that-a-step-exists).
- **Key derivation.** The properties take the keys of a tree as given.
  `PqChain.Ecc` connects `revocation_pubkey` to a per-commitment secret and
  says when two keys of a tree differ, as conditions on scalars, but no
  property here is restated over derived keys. `receivedHtlc_preimage`
  takes "not the timeout spend" as its premise for that reason.
- **The chain.** `SequenceMet` and `LockTimeMet` are the script's
  comparisons with the spending transaction. The consensus rules that keep
  such a transaction out of a block until the lock has passed (BIP68 and
  the lock-time rule) are modelled in btclean under `BtcLean.Consensus` and
  are not connected here.
- **A SHRINCS signature made in advance.** Item 5 is proved for the P-521
  signature. With ECC leaves disabled the binding of a second-level
  transaction rests on the SHRINCS signature having the same hash type,
  which rule BL6 assumes and open point 1 keeps open.
- **A real adaptor scheme.** The interface is a parameter here.
  `PqChain.Ecc.adaptor` is libp521's scheme with the law fields proved,
  and `PqChain.Ecc.Ptlc` states this layer's PTLC theorems for it.
- **Completion.** No theorem of this layer says that a node that knows
  the scalar can build an accepted claim; `PqChain.Know.Who`'s
  `offeredPtlc_remote` and `countersigned_adaptor` say it for libp521's
  scheme, joining libp521's `adapt_verifies` to the step's acceptance.
  `PqChain.Ecc.Tests` and `PqChain.Know.Run` check it on one channel.
- **The funding output and the message flows.** No property of the funding
  output, the closing transaction or the anchor is stated in this layer, and
  nothing is said about the order of messages. `PqChain.Flow` adds the
  paths of the funding output (`funding_paths`). A path through
  `funding_hybrid` names a key with the SHA-256 of `P_agg`, and
  `Funding.agg` makes it `P_agg` under `KeyHashBinding`.

### What the properties showed about the specification

- **The timeout of an offered HTLC or PTLC is not locked by its script.**
  The two-key leaf has no `OP_CHECKLOCKTIMEVERIFY` (HT1), as in BOLT 3. The
  expiry of that path is the lock time of the transaction the remote node
  signs. Document 3 says the second-level transaction has that lock time
  (HT4) and does not say that the path's expiry rests on the signature
  alone. `TwoKey.lockTime_of_presigned` states the dependency, with the
  signature's role as the hypothesis `OnlySigned`.
- **`to_self_delay` and the type `LockTime`.** The model's `LockTime` admits
  any number below `2 ^ 31`, and `OP_CHECKSEQUENCEVERIFY` reads only the
  low 16 bits and the type flag. A `to_self_delay` of `65536` would be met
  by a sequence of zero in a version 2 transaction. The specification's
  field is BOLT 2's two-byte `to_self_delay`, so the case does not arise
  there, but the specification does not say so and the trees do not enforce
  it. `toLocal_delay_blocks` takes the bound as a hypothesis. In the
  other direction, the spend theorems show that a `to_self_delay` of zero
  leaves the delay leaves with no accepted spend, and a `cltv_expiry` of
  zero does the same to the timeout leaves of a received output, because
  the operand is what the script leaves on the stack. The specification
  does not exclude either value.
- **The hybrid revocation leaf checks any preimage.** The script does not
  check the length of `per_commitment_secret`, so the witness-content
  statement is "a preimage of `per_commitment_hash`", of any length.
- **A hybrid revocation spend publishes the per-commitment secret.** The
  ECC revocation spend does not. What a third party can do with a published
  secret of BOLT 3's shachain is not analysed here or in the specification.
- **Nothing says the keys of a tree are distinct.** If `local_htlcpubkey`
  and `remote_htlcpubkey` were equal, the claim and timeout leaves of an
  offered PTLC would be one script (PT8 relies on their order), and "carries
  the owner's signature" would not tell a success spend from a timeout
  spend. The derivation of KY1 makes this a matter of probability, and the
  specification does not state the requirement. `PqChain.Ecc.htlcKeys_differ`
  states the condition on the two derived scalars under which the keys
  differ.
- **Under hash type `0x83` the input's index is not signed.** A signature
  for input 0 and output 0 of a second-level transaction verifies for input
  `i` and output `i` of any transaction with the same version and lock
  time. This is the intended behaviour (HT6) and `sigMessage_singleAcp_eq`
  states it exactly.

## The channel as a state machine

Added on 2026-12-12. `PqChain.Flow` is the layer above the transactions and
the properties. It gives the channel's life as one state machine: a channel
is opened, updated, and then closed cooperatively or by one node publishing
a commitment, whose outputs are then spent one by one. Every step that puts
a transaction on chain is labelled by the function of `PqChain.Tx` that
builds it. The commitments the machine holds can be derived from the ledger
model of [`../lean`](../lean/README.md), which this layer imports.

**Nothing here says the channel is secure.** The machine is a model of what
the specification has the two nodes do. It has no model of what a party
knows, no assumption that a signature cannot be forged, and no network or
timing adversary. A step takes its signatures and secrets as material.
Who can produce them is the layer above,
[`PqChain.Know`](#what-each-party-knows-and-that-a-step-exists). The base layer is a proposal with no BIP
text.

The file to read is
[`PqChain/Flow/Machine.lean`](PqChain/Flow/Machine.lean). It holds the
states, every step with its transaction and the rule of the specification
it implements, and nothing else. A state is a phase of the channel, drawn
below, and the list of every outpoint a transaction of the run has spent
so far. `step rule p a` is the transition table: the move of action `a`
from phase `p`, or `none` when `a` is not a step from `p`. `fire rule s a`
is that move when it spends no outpoint twice, and the next state is
`s.after m`.

```mermaid
stateDiagram-v2
    [*] --> unfunded
    unfunded --> funded: fund
    funded --> funded: update
    funded --> closed: close
    funded --> published: forceClose
    funded --> published: publishRevoked
    published --> published: sweepLocal, sweepRemote, secondLevel, remoteSuccess, remoteTimeout, ptlcClaim, punish, bump
    closed --> [*]
    published --> [*]: no output left
```

| Step | From | Transaction | To | Rule |
|---|---|---|---|---|
| `fund` | `unfunded` | `fundingTx`. Both first commitments have number 0 and are the two sides of one state | `funded` | FO6, MF1 |
| `update` | `funded` | none: both commitments are replaced off chain by the two sides of one new state, each with the next commitment number and a `per_commitment_hash` not used before, and each node hands over the secret of the commitment it revokes | `funded` | C1, C2, R1 to R3, MV1, MV3, KY6. C7 in part: what a commitment's content must be, beyond its total and its agreement with the other node's, is not checked |
| `close` | `funded` | `closingTx`, when no HTLC or PTLC is pending, paying the closee its balance and the closer at most its own (`ClosePays`) | `closed` | CL1 and CL3 for the leaf spent; the amounts are BOLT 2's simple close, as recalled |
| `forceClose who` | `funded` | `Commitment.tx` of the current commitment of `who` | `published` | FC1, FC2 |
| `publishRevoked n` | `funded` | `Commitment.tx` of the `n`th revoked commitment | `published` | none: a violation, which FC6 answers |
| `sweepLocal` | `published` | `toLocalSweep` of a `to_local` or second-level output, by its owner after `to_self_delay` | `published` | CT6, HT5 |
| `sweepRemote` | `published` | `toRemoteSweep` of a `to_remote` or PTLC-claim output, by the remote node | `published` | CT7, PT12 |
| `secondLevel` | `published` | `secondLevelTx` of an HTLC or PTLC output, by the owner. Creates a second-level output | `published` | HT4 to HT6, PT11 |
| `remoteSuccess` | `published` | `spendTx` of an offered HTLC output with the preimage, by the remote node | `published` | HT1 |
| `remoteTimeout` | `published` | `spendTx` of a received HTLC or PTLC output after `cltv_expiry`, by the remote node | `published` | HT2, PT10 |
| `ptlcClaim` | `published` | `ptlcClaimTx` of an offered PTLC output, by the remote node. Creates a PTLC-claim output | `published` | PT12, PT13 |
| `punish` | `published` | `spendTx` of a `to_local`, second-level, HTLC or PTLC output through a revocation leaf, by the remote node | `published` | FC6 |
| `bump` | `published` | `feeChild`, which spends the anchor and a wallet coin | `published` | FC3, CT9 |

A `funded` phase holds the funding outpoint, keys and amount, the
obscuring factor, each node's current commitment, and every revoked
commitment with the secret its owner handed over. A `published` phase
holds the channel outputs no step has spent yet, each with its outpoint
and what it is: the kind of tree, its keys and its amount. `published []`
is the resolved channel.

Every step has one more guard, `Move.Fresh`, which is about the run and
not the phase. A step is refused when two inputs of its transaction name
one outpoint, when an input names an outpoint an earlier transaction of
the run spent, or when a wallet coin names the outpoint of an unspent
channel output.

### Files

| File | What it holds |
|---|---|
| `PqChain/Flow/Machine.lean` | The phases, the actions, each step as a function, the transition table `step`, the state with its spent outpoints, `fire`, runs, and `runFrom`, which runs a list of actions. |
| `PqChain/Flow/Commit.lean` | What the outputs of a commitment transaction are and what they add up to. |
| `PqChain/Flow/Sound.lean` | The channel's invariant, and what every step satisfies (`Sound`), proved step by step. |
| `PqChain/Flow/Run.lean` | The theorems about runs: acceptance, value, lineage, and no outpoint spent twice. |
| `PqChain/Flow/Resolution.lean` | The path each step takes, the paths of any accepted spend of a channel output, the revocation hand-off, and that a current commitment is not a revoked one. |
| `PqChain/Flow/Ledger.lean` | The commitment of a ledger state, and its theorems. |
| `PqChain/Flow/Tests.lean` | Four runs on the toy channel, and steps the machine refuses. |
| `PqChain/Flow/Axioms.lean` | The axiom audit of this layer. |

### The theorems

Two kinds of statement are kept apart. A statement about a step is about
the witness the builder made, and its only hypothesis is that the step
exists. A statement about any witness holds whoever built the witness, and
takes the hypotheses of `PqChain.Props`: the tree's binding hypothesis and
`Active`.

The channel's invariant, `Channel.Wf`, says that both current commitments
and every revoked one spend this channel's funding output and add up to its
amount, that each revoked commitment's secret hashes to its
`per_commitment_hash`, that the two current commitments are the two sides
of one state and have the same commitment number, and that every revoked
commitment has a lower number and a `per_commitment_hash` that is not a
current one. The first state, `State.start`, satisfies it and every step
keeps it (`fire_wf`), so no theorem about a run from the first state takes
it as a hypothesis.

| Statement | Theorem | Hypotheses | What a reader must add |
|---|---|---|---|
| **Acceptance, and the outputs line up.** In a run from the first state, take a step with a transaction and a channel output it spends at input `i`. An earlier step's transaction created that output: input `i` names its txid and an index, and at that index it pays the output's amount to the output's tree. The base-layer rule accepts the witness of input `i` for that tree's root | `Run.accepted`, from `fire_sound_wf` | For the acceptance, `Active`, and that the tree of the wallet coin of a `bump` step is within the proof depth. The step must exist | That the step can be taken: someone holds the material. The acceptance is of the builder's witness. The consensus rule is btclean's `verifyScript`, which the runs evaluate and the theorem does not mention |
| **No outpoint is spent twice.** Along a run from the first state, the inputs of all the run's transactions, taken together, are pairwise distinct outpoints. So no transaction has two inputs that name one outpoint, and no two transactions spend one output, channel output or wallet coin. No wallet coin of a step names an unspent channel output | `Run.no_double_spend`, `fire_wallet` | none | That no transaction outside the run spends one of those outpoints: there is no chain here |
| **No step creates value.** For every step, what it spends is what it creates, pays out and leaves as fee. Along a run, what the unspent outputs held at the start and what wallets added is what the unspent outputs hold at the end, what was paid out and what was left as fee | `Sound.value`, `Run.value` | The first state satisfies the invariant | It is arithmetic on the amounts of the built transactions and of the wallet coins the actions name. It does not say which node is paid, and it does not say a transaction created a wallet coin |
| **A whole life creates no value.** In a run from the first state to `closed` or to `published []`, what wallets put in is what was paid out and what was left as fee | `Run.whole` | none | The same |
| **The outputs of a commitment transaction** are `to_local` and `to_remote` when at or above the dust limit, one output for each entry at or above it, and the anchor. With the fee they add up to the two balances and the entries | `Commitment.mem_outputs_iff`, `Commitment.outSum_outputs` | none | Nothing. The fee is defined by this model: see the choices below |
| **Lineage.** In every state a run from the first state reaches, each unspent channel output is an output of a transaction of the run, at the outpoint the state names, with the amount and tree the state names | `Run.lineage` | none | That the transactions of the run are on chain and no other transaction spent the output: there is no chain here |
| **What any accepted spend of a channel output contains.** A witness the rule accepts for a channel output's tree is on one of that output's paths: `Funding` for the funding output, and the paths of `PqChain.Props` for the rest | `Kind.paths`, `funding_paths` | binding, `Active` | What `PqChain.Props` says for the path at hand: see [the summary of the properties](#summary-of-the-properties). With `Run.lineage`, this is what a reader can conclude about any accepted transaction that spends an output of a run |
| **Each resolution step takes the path it is for.** The witness of `sweepLocal` is `Delayed`, of `sweepRemote` is `Payment`, of `secondLevel` is `TwoKey` or, for a received HTLC, `OwnerSuccess`, of `remoteSuccess` is `RemoteSuccess`, of `remoteTimeout` is `RemoteTimeout`, of `ptlcClaim` is `Claim`, and of `punish` is `Revocation` | `fire_path` | The step exists | What a witness on the path must contain is `PqChain.Props`: `toLocal_delay`, `Revocation.p521`, `offeredHtlc_preimage`, `receivedHtlc_expiry`, `TwoKey.presigned`, `offeredPtlc_claim_reveals` and the rest. That a step exists for each output is `PqChain.Know.Who` |
| **The revocation hand-off, as data.** After `update` the channel holds, for each of the two commitments the step revoked, a secret that hashes to that commitment's `per_commitment_hash` | `update_hands_over` | The step exists | That the other node did not have the secret before and nobody else has it. `PqChain.Know` models a view that holds the received secret, but does not derive the views from a run |
| **A published revoked commitment is one whose secret the channel holds.** After `publishRevoked n`, every output with revocation leaves has the `per_commitment_hash` of the `n`th revoked commitment's secret | `publishRevoked_secret` | The channel's invariant, which every state of a run from the first state has (`Run.funded_wf`) | The same |
| **No secret the channel holds is a current commitment's.** In every funded state a run from the first state reaches, the two current commitments have one commitment number, every revoked commitment's number is below it, and no held secret hashes to a current `per_commitment_hash`. After `forceClose`, no held secret hashes to the `per_commitment_hash` of an output with revocation leaves | `Run.current_unrevoked`, `forceClose_unrevoked` | none for the first. The channel's invariant for the second | With `punish_needs`: a revocation spend of a current commitment through the hybrid leaf needs a preimage that no `update` handed over, and that nobody else has it is not modelled. Through the ECC leaf it needs only a signature under `revocation_pubkey`, which the machine does not connect to the secret (KY1) |
| **What a revocation step's witness needs.** The witness of a `punish` step has an item that verifies under `revocation_pubkey`, and through the hybrid leaf a preimage of `per_commitment_hash` | `punish_needs`, by `Revocation.p521` | The step exists | The machine does not use the key derivation of rule KY1, so nothing here says the signature under `revocation_pubkey` can be made from the secret. `PqChain.Ecc.revocation_signs` says it outside the machine. The hybrid leaf checks the secret itself |

### The ledger

The turn protocol's state is the ledger of
[`../lean`](../lean/README.md), a model of the Go package `ledger` checked
against calls recorded from the Go code. `PqChain/Flow/Ledger.lean` imports
`PqChannels.Ledger.Bounds`, which imports `PqChannels.Ledger.Amounts`, and
copies nothing.

**How it is imported.** The two packages pin different toolchains: this one
Lean 4.34.1, which btclean pins, and `../lean` Lean 4.36.0. The ledger
model has no dependency and its modules compile unchanged under 4.34.1, so
this package's `lakefile.toml` declares a second library, `PqChannels`,
whose sources are in `../lean`. Its build products go to this package's
`.lake` directory. Nothing under `../lean` changed, `make lean` builds that
package as before under its own toolchain, and the Go vectors are checked
there, not here. If a later change to the ledger model uses something Lean
4.34.1 does not have, `make chain` fails, and the fix is to move btclean's
pin.

**What the ledger does not hold.** A ledger commitment is a height and a
table of entries with a status and a lock kind. The ledger model holds no
amounts, payment hashes or expiries; the Go ledger has held an amount on
each entry since 2026-12-14, and no hashes or expiries. The Lean model's
`Funding` adds amounts and proves conservation for them, and its `Bounds` layer adds
BOLT 2's bound on offers and proves that with it no balance of a reachable
state is negative ([the Lean README](../lean/README.md#amounts)). So
`commitmentOf` takes, beside the ledger commitment, `Terms` (the model's
`Funding` in millisatoshis, and each entry's payment hash and
`cltv_expiry`), `Params` (the funding outpoint, keys and amount, the dust
limits and the obscuring factor) and the commitment's keys. It rounds each
balance and each entry's amount down to whole satoshis (`msatToSat`), as
BOLT 3 does. `ofLedger` picks the node's own commitment or its peer's from
a ledger.

| Statement | Theorem | Hypotheses | What a reader must add |
|---|---|---|---|
| The commitment's entries are exactly the table's live entries, each with the model's amount, the ledger's lock kind, its expiry, and offered exactly when its offerer is the owner | `mem_entries_iff`, `entryOf` | none | That the terms are the ones the two nodes agreed on: the ledger does not hold them |
| The outputs of the commitment transaction are `to_local` with the owner's ledger balance and `to_remote` with the other party's, each rounded down to satoshis and present when at or above the dust limit, each live entry whose rounded amount is at or above it, and the anchor | `outputs_iff` | none | The same |
| An entry is trimmed exactly when its amount, rounded down to satoshis, is below the owner's dust limit (CT4) | `trimmed_entryOf` | none | Nothing |
| The commitment number read back from the built transaction's sequence and lock time is the ledger's height | `commitmentNumber_tx` | The height and the obscuring factor are below `2 ^ 48` | Nothing |
| A thousand times the balances and entries of the commitment, in satoshis, and the millisatoshis rounding leaves out (`residue`) add up to the funding amount in millisatoshis | `total_commitmentOf`, from the ledger model's `conservation` | `Solvent`: neither ledger balance is negative, and the opening balances add up to the funding amount in millisatoshis | That the ledger state is reachable with the bound on offers, which gives `Solvent` (`solvent_of_reachableA`) |
| The balances and entries are at most the funding amount, short by the residue divided by 1,000, which is less than the number of entries plus two, and exactly the funding amount when the residue is 0 | `shortfall_commitmentOf`, `total_exact` | `Solvent` | The same |
| The outputs of the commitment transaction, its fee and that shortfall add up to the funding amount | `outputs_conserved` | `Solvent` | The same |
| Every commitment of a ledger state reachable with the bound on offers is `Solvent` | `solvent_of_reachableA` | The opening balances add up to the funding amount in millisatoshis | The bound's values, `Limits`, which the spec leaves open |
| The commitment passes the `Admits` guard of the `fund` and `update` steps | `admits_commitmentOf` | `Solvent`, and the channel is the one the parameters describe | The same |
| A cooperative close the machine accepts pays at most the two ledger balances, rounded down; that the closee's output is its balance is the definition of `ClosePays` | `closePays_le` | The channel's two commitments are the two sides of the ledger commitment | The closing split, which is a choice (see below) |
| The commitment's number, as the channel reads it, is the ledger's height | `number_commitmentOf` | The channel's obscuring factor is the parameters' | That heights advance by one, which the Go ledger checks (`ErrWrongHeight`) |
| The two parties' commitments over one ledger commitment are the two sides of one state, and so are the two commitments of a ledger between turns | `mirror_commitmentOf`, `mirror_ofLedger_idle` | For the second: the ledger model's invariant `WF`, which every reachable ledger has (`wf_reachable`), and the ledger is idle | That the peer's ledger holds the same commitments: this is one node's ledger |

### The runs on the toy channel

`PqChain/Flow/Tests.lean` runs the machine with the toy schemes of
`PqChain/Tx/Tests.lean`, under which anyone can sign. Each run is taken
through ECC leaves and through hybrid leaves with stateful SHRINCS
signatures. Every commitment of the runs is `ofLedger` of a ledger whose
table the ledger model's own `Table.apply` produced.

| Run | Steps | Transactions |
|---|---|---|
| A cooperative life | `fund`, an `update` that adds an HTLC, one that adds a PTLC, one that fulfils both, `close` | 2 |
| The opener closes unilaterally | `fund`, four `update`s to five pending entries, `forceClose`, then `bump`, `remoteTimeout`, `secondLevel`, `ptlcClaim`, `remoteSuccess`, `sweepRemote`, `sweepLocal`, and the sweeps of the second-level and PTLC-claim outputs | 11 |
| The acceptor closes unilaterally | The same entries seen from the other side: `secondLevel` as HTLC-timeout and as HTLC-success, `ptlcClaim`, `remoteTimeout` of a PTLC, and five sweeps | 12 |
| A revoked commitment is published | One more `update`, `publishRevoked`, then `bump`, `sweepRemote` and five `punish` steps, one of them on the output of the owner's second-level transaction | 10 |

Each run is checked to end in `closed` or `published []`, and to be an
instance of the theorems: every input of every transaction is accepted by
`verifyScript` with every flag set, every spent output is an output of an
earlier transaction of the run at the outpoint named, the inputs of all
the transactions are pairwise distinct outpoints, and the amounts balance.

Twenty-two more checks are steps the machine refuses: a turn with the wrong
secret, a turn to a commitment whose amounts are not the channel's or
fall short of it by more than rounding, a turn
that installs again the commitments it revokes, goes back or skips a
commitment number, or uses a revoked `per_commitment_hash`, a turn after
which the two commitments disagree, a close with an HTLC pending, a
close that pays the whole funding amount to one output or the closee less
than its balance, a timeout before the expiry, a success spend with the wrong preimage, a
hybrid revocation spend without the published commitment's secret, a
fee-paying child whose wallet coin is the unspent `to_remote` output, the
anchor's own outpoint or a coin the funding transaction spent, and a
funding transaction that spends one coin twice, among them. Three checks
show closes that are accepted: either node as the closer paying the fee,
and the closer leaving its own output out.

What the runs instantiate, and what they do not:

| Hypothesis | Instantiated | How |
|---|---|---|
| `Active`, of `Run.accepted`, `Kind.paths` and `funding_paths` | Yes | `PqChain.Tx.Tests.active` proves it for the toy rule with every flag set, and `activeOff` with ECC leaves disabled. Before 2026-12-12 the toy SHRINCS scheme accepted the empty signature under the empty key, so `Active` was false of it; the scheme now refuses a signature under 49 bytes |
| `Solvent` | Yes | Proved at each of the seven tables of the runs, and at one table with amounts that are not whole satoshis, where the commitment is 3 satoshis short of the funding amount |
| The channel's invariant | Yes | Every state of a run from the first state has it, and the runs are such runs (`runFrom_run`) |
| The existence of each step | Yes, on the toy channel only | Each of the thirteen steps is taken in some run, with schemes anyone can sign under |
| A tree's binding hypothesis, of `Kind.paths` and `funding_paths` | No | `Output.Binding` says no tagged-hash input of the tree has a second preimage. No concrete hash function meets it, since collisions exist. It is an idealisation, as in `PqChain.Props` |
| `KeyHashBinding`, of `Funding.agg` and `FundingKeys.disabled_spend_agg` | No | It says no string but `P_agg` has the SHA-256 of `P_agg`. Nothing here proves it of any key, and it probably fails, since there are more strings than digests. It is an idealisation that stands for "no other one is found" |
| The wallet-coin depth bound of `Run.accepted` | Yes | The toy wallet tree has two leaves |

These checks show that the guards refuse something and that the listed
hypotheses can be met. They say nothing about a real signature scheme.

### Choices where the spec is silent

The Go code of this repository builds no transaction (`docs/next.md`), so
it settles none of these.

| Where | What the spec says | What is modelled |
|---|---|---|
| Version, lock time and sequence of the funding, closing and sweep transactions | Nothing | Fields of the action, as they are parameters of the builders. The runs use version 2, lock time 0 and sequence `0xfffffffd`, and for a timeout the lock time `cltv_expiry` with sequence 0 |
| The fee of a commitment transaction | CT1: it "pays zero fee" | `Commitment.fee`: a balance below the dust limit, which has no output, and the trimmed amounts beyond the anchor's cap of 240. It is zero when no balance is dust and at most 240 satoshis are trimmed |
| The fee of every other transaction | Nothing | What the transaction's inputs hold beyond its outputs. A step's guard only refuses outputs that exceed the inputs |
| The fee of a second-level or PTLC-claim transaction | HT6, PT13: the broadcaster adds inputs | None: the one-input, one-output transaction the nodes sign, as in `PqChain.Tx` |
| Closing with entries pending | Nothing: the closing rules do not restate BOLT 2 | `close` requires both commitments to have no entry |
| What a turn is | The turn protocol has seven phases | `update` is one whole turn: both commitments replaced and both old ones revoked. The states inside a turn are not states here |
| Which commitments a channel accepts | C7: the receiver computes the commitment itself | `Channel.Admits`: the commitment spends this channel's funding output and its balances and entries add up to at most the funding amount, and fall short of it by less than the number of entries plus two satoshis, the bound `shortfall_commitmentOf` proves of the rounding for a commitment from the ledger. `Mirror`: the two nodes' commitments have mirrored balances and the same entries, each offered in one and received in the other, before dust and trimming. The number advances by one and the `per_commitment_hash` is new. What the balances and entries are is not checked by the machine. `ofLedger` gives them |
| The closing amounts | CL1 and CL3 name the leaf and the messages of BOLT 2's simple close, CL5 implies in passing that the closer pays the fee, and CL7 leaves the output scripts open | `ClosePays`: the closee's output is its balance, the closer's at most its own, in either order; the closer may leave its own output out, and the closee's may be left out only below the closee's dust limit. No more than two outputs. This is BOLT 2's simple close as recalled, not read |
| Where the rounded-off millisatoshis go | CT9: the anchor holds "the trimmed and rounded value", citing a rule that was not read | To the miner: no output holds them, and the anchor holds only the trimmed amounts, as `PqChain.Tx` builds it |
| The first commitment number | Nothing in these documents; the Go ledger starts both commitments at height 0 | 0 for both, and each `update` adds one to both |
| The index of an output | CT3 orders the outputs | The outpoint of the output at position `i` is the transaction's id and `i` |
| Who takes a step | The spec names the node | The step's name and documentation. The machine has no notion of a node acting, so "by the remote node" is not checked |

### Axioms of this layer

`PqChain/Flow/Axioms.lean` fixes the axioms of 36 theorems: the ones the
tables above name, `Active` for the toy rule, and the ledger model's
`conservation` and `nonneg_reachableA` as this toolchain checks them. Each list is a subset of Lean's three and the one `bv_decide`
certificate inherited from btclean's CompactSize codec. This layer adds no
axiom.

### What this layer does not do

- **Knowledge and forgery.** This layer has no model of what a party
  knows and no assumption that a signature cannot be forged. Since
  2026-12-14 `PqChain.Know` adds both above it: which party has a step for
  each output, and, under named no-forgery hypotheses, who else can have
  made a spend. See [what each party knows](#what-each-party-knows-and-that-a-step-exists).
- **Existence of a step.** In this layer no theorem says that from a
  published commitment each output has a step that spends it. `fire_path`
  says what a step is when it exists, and the runs take each step on the
  toy channel. `PqChain.Know` proves that a step exists for each output,
  for the party that holds the material, in [what each party knows](#what-each-party-knows-and-that-a-step-exists).
- **The chain and time.** There are no blocks in this layer. A step
  checks a lock against its own transaction's fields, as the script does.
  The blocks, the confirmation of those locks and the revocation race are
  in [the channel on a chain](#the-channel-on-a-chain). No two
  transactions of a run spend one outpoint (`Run.no_double_spend`), which
  the machine enforces by recording every outpoint spent and refusing a
  step that names one again. That is about the transactions of one run:
  `funding_spent_once` of `PqChain.Chain` is the statement for a
  conflicting transaction on a chain; which of two conflicting chains a
  node would follow is not modelled.
- **Wallet coins.** A wallet coin is an outpoint, an amount and a tree
  that the action names. The machine checks that it is not spent twice
  and is not an unspent channel output. It does not check that any
  transaction created it, so "what wallets put in" is the sum of the
  amounts the actions name.
- **The network.** No message is sent, lost or reordered. The message
  flows of the funding, the turn and reconnection are not modelled here.
  The turn protocol's own models are in `docs/formal`.
- **Both nodes' ledgers.** `ofLedger` reads one node's ledger. Nothing
  says the peer's ledger holds the same table.
- **A revocation spend of a current commitment through the ECC leaf.**
  `punish` is a step on an output of any published commitment for which
  material makes a revocation witness. For a current commitment the
  hybrid leaf needs a preimage of its `per_commitment_hash`, and no secret
  the channel holds is one (`forceClose_unrevoked`). The ECC leaf needs
  only a signature under `revocation_pubkey`, so there the machine refuses
  the step only when the material makes no such signature. What keeps
  that signature from being made is rule KY1, which `PqChain.Ecc` models
  outside the machine, and the hardness of discrete logarithms, which is
  not modelled. `Unrevoked.not_revocation` of
  `PqChain.Props` is the statement for that case, in its witness-content
  form.
- **The two nodes' commitments beyond `Mirror`.** The machine does not
  check what a commitment's balances and entries are, only that the two
  nodes' agree and add up to the funding amount up to rounding. `ofLedger` and
  `closePays_le` give the amounts from the ledger, outside the machine.
- **Key derivation.** The machine's keys are the toy channel's. The secret
  of `update_hands_over` is tied to the hybrid revocation leaf, which checks
  it. `PqChain.Ecc.commitKeys_revocation` ties it to `revocation_pubkey`,
  outside the machine.
- **Reserves and fee rates in the machine.** The machine's amounts are
  satoshis. The ledger's are millisatoshis, rounded down by `ofLedger`,
  and the reserve and the other bounds on offers are in the ledger model
  (`PqChannels.Ledger.Bounds`), not in the machine. The fee rate is 0
  (CT5), and the closing fee is whatever the closer leaves out; no fee
  negotiation is modelled.

## SHRINCS

Until 2026-12-14 no layer modelled SHRINCS: its verification was a parameter
of the rule, its signature sizes were inputs to the size theorems, and the
runs signed with a toy scheme that accepts anyone's signature. Since then
btclean's transcription of the SHRINCS reference is under the layers above,
in two places. btclean's `BtcLean/Crypto/Shrincs/Layout/` transcribes btcd's
signer for the layouts btcd adds to the reference's two: `Join(l, r)`, and
keys with one path disabled. That is scheme-level and lives in btclean.
`PqChain/Shrincs` holds what is about this channel type.

Nothing here is about the security of SHRINCS. A theorem says which
signatures a function accepts and how long they are, not that no one else
can make them.

### Files

| File | What it holds |
|---|---|
| `PqChain/Shrincs/Schemes.lean` | `shrincsSchemes`: the rule's verification parameters with btclean's `shrincsVerify` as the SHRINCS check, under a context string given as an argument. `shrincsItemSize`: such a rule meets the spend theorems' standing hypothesis that every accepted SHRINCS signature is at least 49 bytes. |
| `PqChain/Shrincs/Closing.lean` | The closing-leaf layout of `pqsig/closing.go` (pull request 38), `pqsig`'s `checkLeaf`, `VerifyWithClosing` and `VerifyClosing`, and the facts the proposal rests on. |
| `PqChain/Shrincs/Sizes.lean` | The SHRINCS sizes the size theorems take as arguments, proved of the signatures the signer makes. |
| `PqChain/Shrincs/Vectors.lean` | The parser and the check of one row of `data/shrincs.csv`. |
| `PqChain/Shrincs/Run.lean` | The channel's transactions built and checked with real SHRINCS signatures, each key at successive leaves. |
| `PqChain/Shrincs/Axioms.lean` | The axiom audit. |
| `PqChain/Shrincs/Leaves.lean` | What a one-time leaf is (`LeafId`, the inputs of its WOTS+C secret), and that a valid layout maps distinct counters to distinct leaves. |
| `PqChain/Shrincs/Signer.lean` | The funding-key signer whose counter is the ledger's height (KY4, LF1), run beside the ledger model. |
| `PqChain/Shrincs/Keys.lean` | Every SHRINCS key of KY3 to KY11 from `LayoutKey.generate`, with the open derivations as named parameters, and which counter signs what. |
| `PqChain/Shrincs/Game.lean` | The hypothesis of the VCVio game's `history_of_noReuse`, proved of the funding signer. |
| `PqChain/Shrincs/KeyTests.lean` | One value of the key model's parameters, so `Params` is inhabited, and `#guard`s of the layout facts the pages quote. |
| `PqChain/Shrincs/KeyAxioms.lean` | The axiom audit of the four modules above. |
| `ShrincsMain.lean` | `lake exe pqchain-shrincs`: replays the vectors, then runs the channel. |
| `gen/shrincs/main.go` | The generator of `data/shrincs.csv`, on the btcd module `go.mod` pins. |

### The theorems

| Theorem | Says | Hypotheses |
|---|---|---|
| btclean's `shrincsVerify_sign` | Every signature `LayoutKey.sign` returns verifies under the key's public key by the reference's `shrincsVerify`, on either path, for every valid layout and every mode | the key comes from `LayoutKey.generate` |
| `shrincsStateful_eq`, `balanced_sig_length` | A stateful signature of a key whose layout is a balanced tree of depth d, 1 ≤ d ≤ 64, is `shrincsStateful d` = 531 + ceil(d/8) + 16 d bytes: 854 at depth 20, 644 at depth 7, 548 at depth 1 (`funding_sig_length`, `htlc_sig_length`, `fixed_sig_length`) | as above |
| `stateless_sig_length` | A stateless signature is `shrincsStateless`, 5,777 bytes | none |
| `closing_commitment_sig_length` | With closing leaves a commitment signature is at depth d + 1, so `shrincsStateful (d + 1)` bytes: 870 at d = 20 | d ≤ 30 |
| `htlc_capacity_signed` | `htlc_capacity` for signatures made by a funding key of depth 20 and an HTLC key of depth 7: at most 70 HTLCs | the keys and signatures come from the signer |
| `htlc_capacity_closing` | With closing leaves the commitment signature is 16 bytes longer, `commitment_signed` is 1,440 + 910 n bytes from n = 2 (`csLen_htlcs_closing`), and the bound is still 70 | as above |
| `commitment_leafAt`, `closing_leafAt_chain`, `closing_leafAt_last` | In `closingLayout d c`, commitment leaf n is at depth d + 1 and index n; closing leaf i below the last at depth i + 2 and index 2^(i+1) + 1; the last, c - 1, at depth c and index 2^(c-1) | n < 2^d, i < c |
| `closingLayout_valid` | btcd's constructors accept the layout | 1 ≤ c ≤ 64, d ≤ 30, the bounds `pqsig` enforces |
| `checkLeaf_unique`, `closing_ne_commitment` | A signature passes `checkLeaf` for at most one leaf, and no closing leaf is at a commitment leaf's position | depths at most 64 |
| `verifyClosing_not_commitment`, `verifyCommitment_not_closing` | A stateful signature `VerifyClosing` accepts for a closing leaf is refused by `VerifyWithClosing` for the same layout at every height, for any digest, and the reverse | none: both functions check `closingTree`'s bounds, 1 ≤ d ≤ 30 and 1 ≤ c ≤ 64, first (`bounds`) |
| `checkLeaf_sign`, `commitment_sig_verifies`, `closing_sig_verifies` | The signatures a key with closing leaves makes at a commitment leaf or a closing leaf pass `VerifyWithClosing` or `VerifyClosing` | 1 ≤ d ≤ 30, 1 ≤ c ≤ 64, and the key comes from `GenerateKeyWithClosing`'s model, `closingKey` |
| `wrong_layout_accepts` | A signature by closing leaf 0 of a key with d = 2 and two closing leaves passes `checkLeaf` for leaf 3 of a balanced tree of depth 2, the leaf of commitment 3 in a key without closing leaves. The bytes `checkLeaf` reads name different leaves in different layouts, so both nodes must agree on the layout | none |

`verifyCommitment` and `verifyClosing` cover a stateful signature. On the
stateless path a signature names no leaf, and `pqsig` accepts it in both
functions when it allows one.

### The SHRINCS keys and their counters

`PqChain/Shrincs/Keys.lean` generates every SHRINCS key of document 2,
section 2.2, with `LayoutKey.generate`, and says which counter signs what.
`PqChain/Shrincs/Leaves.lean` says what a leaf is: `LeafId` holds the
arguments `LayoutKey.signStateful` passes to `wotsCSecret` other than the
chain, so two stateful signatures with one `LeafId` use one one-time secret.
`leafId k ctr` is the leaf counter `ctr` selects, or `none` when it selects
none and `LayoutKey.sign` falls back to the stateless path.

| Rule | Key | Generated from | Counter |
|---|---|---|---|
| KY3, KY4 | `pq_funding_key` | `fixedSeed s .funding`, layout `fundingLayout`, both paths | the commitment number, the ledger's height (`PqChain.Shrincs.Signer`) |
| KY3, KY5, KY6, KY11 | `pq_revocation_key`, `pq_delayed_key`, `pq_payment_key` | `fixedSeed s r`, layout `fixedLayout`, both paths | the key's own, as the counter model of `../lean` keeps it, or none (stateless) once it may be lost |
| KY8, KY9 | the signer's `pq_htlc_key`, fresh for each commitment | `signerSeed s n (contentHash c)`, layout `signerLayout k` for `k` HTLC outputs | leaf `i` signs the `i`-th second-level transaction |
| KY10 | the owner's `local_pq_htlc_key` | `ownerSeed s n`, layout `ownerLayout` | as above |

**Named parameters.** The spec leaves these open, and `Params` takes each
as given, with only what the rules require of it: `fixedSeed` (KY3 says the
fixed keys are sent once, not how they are made); `contentHash`, KY9's hash,
whose encoding KY9 leaves to the node; `signerSeed` and `ownerSeed`, the
derivations of KY9 and KY10, whose inputs the rules name and whose
functions they do not; the four layouts; `maxHtlcs`, the sum of the two
nodes' `max_accepted_htlcs`; and `htlcMode`, whether the per-commitment keys
also have the stateless path. `KeyTests.specShaped` is one value, with
placeholder derivations, so `Params` is inhabited. Its derivations ignore
their inputs, so the separation hypotheses below fail for it on lists with
two numbers; no value is shown that meets them together with `Params`.

**Named hypotheses.** That a fresh key shares no leaf with another needs
the derivations to separate their inputs, which no theorem can give for a
real hash: `HashSeparates` (two commitments signed at one number with one
`contentHash` have the same contents), `SignerSeparates` (signer keys from
different pairs of number and hash have different `(leafSeed, pkSeed)`)
and `OwnerSeparates` (the same for the owner's keys at different numbers).
Each holds within one family of keys. Nothing rules out a collision across
families, an owner's key with a signer's key or a fixed key, though a node
makes all of them from its seeds.

| Theorem | Says | Hypotheses |
|---|---|---|
| `Layouts.leafAt_injective`, `leafId_injective` | Two counters of a key that select the same leaf are equal | the layout is valid, as every generated key's is (`generate_valid`) |
| `sign_leafId` | At a counter that selects the leaf at `(index, depth)`, `LayoutKey.sign` is `signStateful` there | the key signs statefully; a context of at most 255 bytes |
| `noReuse_leafLog` | A log with no counter used for two messages uses no leaf for two messages | as `leafId_injective` |
| `fixed_no_leaf_reuse`, `lost_stateless` | A fixed key signing from the counter model's persist-before-sign counter reuses no leaf in any order of persist, sign and crash; with no counter it signs statelessly, using no leaf (KY5, LF8) | none beyond `Params` |
| `signerKey_of_hash`, `signer_leaves` | The signer's key depends on the contents only through their hash and HTLC count, so a retransmission gets the same key and signatures; each HTLC output has its own stateful leaf (KY8, KY9) | at most `maxHtlcs` outputs, for `signer_leaves` |
| `signer_no_leaf_reuse` | Over any list of commitments a signer signs, two at one number included, no leaf of its HTLC keys signs two messages | `HashSeparates`, `SignerSeparates` |
| `own_unique` | Over every run of the ledger model, two commitments a node has held as its own at one number are the same, which is what KY10 takes from rule C7; from `both_halves` | none |
| `owner_leaves`, `owner_no_leaf_reuse` | The owner's key has a stateful leaf for each of `maxHtlcs` outputs, and over every run, however often it broadcasts which of its commitments, no leaf signs two messages (KY10) | `OwnerSeparates` |
| `one_leaf_stateless` | A layout with one leaf has no stateful leaf | none |
| `commitKeysOf_keys` | With `PqChain.Ecc.commitKeys` fed the generated keys, the trees name the owner's and the signer's HTLC keys and the signer's fixed payment key (KY11) | none |

**A finding about KY8.** KY8 says the signer's tree has "exactly one leaf
for each second-level transaction". btcd's smallest layout with a stateful
leaf has two leaves (`one_leaf_stateless`), so a commitment with one HTLC
output cannot have such a tree. `Params.signerLayout_fits` asks for at least
as many leaves as outputs. This is reported here and not decided.

### The funding signer and the ledger

`PqChain/Shrincs/Signer.lean` ties rule LF1 to a signer. `Funding` holds a
generated key, a context string, the number of commitment leaves `bound`
and the bytes signed for a ledger digest, `msg`; it holds no counter.
`Funding.Reach` runs it beside the ledger model of `../lean`: after each
step of `Ledger.exec`, every `commitment_signed` the step releases is signed
by `LayoutKey.sign` at the counter that is its height. Heights at and past
`bound` are not signed: rule LF7 allows a splice or stateless signing there,
how the nodes agree is open point 4, and neither is modelled. The log holds
commitment signatures only; closing signatures and the reserve (LF3, LF5)
also use funding-key leaves and are outside it, and that the counters below
`bound` are commitment leaves is the choice of `bound`.

| Theorem | Says |
|---|---|
| `reach_log` | The signer's log is the signatures of the ledger's log of released `(height, digest)` pairs |
| `same_counter`, `same_leaf` | Two signatures of a run at one counter, or at one leaf, are the same entry: the same message and the same signature bytes |
| `funding_no_leaf_reuse` | **In every state the ledger reaches, under any peer messages and with a restart at any point, no one-time leaf of the funding key signs two different commitment messages** |
| `stateful_at_leaf` | Every signature is `signStateful` at the leaf its height selects, when the commitment leaves are leaves of the layout |
| `unguarded_closing` | Why the signer stops at `bound`: in `pqsig`'s closing layout, height `2 ^ d` selects closing leaf 0 |

`msg` is a parameter: in the channel it is the signature hash of the
commitment transaction a digest describes, which `PqChain.Flow.Ledger`
builds from a ledger commitment and the terms the ledger lacks. The
theorems hold for every function. A step's write and send are atomic, as in
`ledger_no_leaf_reuse`. The Go `pqsig.Signer` still holds no state, and
whether it should is issue 26.

`PqChain/Shrincs/Game.lean` connects this to `docs/formal/vcvio`. The
game's `history_of_noReuse` replays a node's released `(leaf, digest)`
pairs through VCVio's synchronized oracle and needs `NoReuse` of that log.
`game_hypothesis` proves it of the funding signer's log, newest first and
oldest first, and `released_first` restates the conclusion: every released
signature is the first request at its counter. `balanced_counter` and
`closing_counter` show the counter is the index of the game's leaf. **The
tie is by hand.** The VCVio workspace is on Lean v4.36.0 and this package
on v4.34.1, so neither imports the other and no definition is shared as a
term. `PqVcv.Shrincs.Ledger.NoReuse` restates `PqChannels.Leaf.NoReuse`,
and `noReuse_def` states the text both definitions have, `∀ n d d', (n, d)
∈ log → (n, d') ∈ log → d = d'`, for comparison by reading.

### The vectors

`gen/shrincs` drives btcd's Go, the `shrincs` package and `pqsig`, at the
revisions `go.mod` pins, and prints 43 rows from 10 keys: balanced and
unbalanced layouts, three joined layouts, the closing layout from
`pqsig.GenerateKeyWithClosing`, a stateful-only key with the closing layout,
a stateless-only key, and two stateful-only keys with deeper leaves (a join
whose leaves go 13 deep, so that a leaf index takes two bytes, and a
balanced tree of depth 11, past the 10 levels btcd computes without
splitting the tree). They are signed at several counters, statelessly, and
with a counter past the last leaf, where btcd falls back to the stateless
path. Each
row holds the seed, the layout's encoding, the mode, the public key, the
message, the context, the counter and the signature. For every row
`lake exe pqchain-shrincs` checks that `LayoutKey.generate` gives the same
public key, that `LayoutKey.sign` gives the same signature byte for byte,
that `shrincsVerify` accepts btcd's signature, and for a stateful row that it
refuses the signature with its last byte changed. `make chain` fails if the
generator's output differs from the file; `make chain-vectors` rewrites it.

To see that the check can fail, copies of the file, at its first 35 rows,
were replayed on 2026-12-14 with one byte of a signature, one byte of a
public key and the layout changed in two rows, `join-closing/5` and `stateful-only/3`: the
program reported 12 failures and exited with status 1.

### The channel run

`PqChain/Shrincs/Run.lean` builds the channel of `PqChain/Tx/Tests.lean`
again, through its hybrid leaves, with every SHRINCS signature made by
`LayoutKey.sign` from a key generated from a fixed seed, and checks each
transaction with the rule whose SHRINCS verification is `shrincsSchemes` under
`pqsig`'s context string. P-521 stays the toy scheme. The run checks:

- the 19 intended spends of `Setup.allAccepted`, among them a cooperative
  close signed at the funding keys' closing leaves, and a 20th, a close in
  which the second funding key signs statelessly;
- that the closing signature in the closing transaction passes
  `verifyClosing` and fails `verifyCommitment` at every height, and that the
  commitment signature in the commitment transaction does the reverse;
- that a hand-made spend of the funding output is accepted, and refused when
  the first funding key's signature is made with another key's secrets or
  has one byte changed;
- that no two keys share the seeds their one-time leaves are derived from.

The run's keys are small, because generating a key computes its whole tree:
commitment leaves of depth 2 with two closing leaves for the funding keys,
and for every other key a tree with one leaf for each signature it makes in
the run, balanced where that number is a power of two (the HTLC keys and the
revocation key at depth 2, the delayed key at depth 1) and an unbalanced
chain otherwise (the payment key's five leaves and the wallet's three). The
verifier does not see the layout, and `PqChain.Shrincs.Sizes` gives the
sizes at the spec's depths. The funding keys have both paths; the others are
stateful-only, which skips the SLH-DSA root and makes a signature at a
counter the schedule does not name fail rather than go stateless.

**Each key signs at successive leaves.** The signing oracle sees a key and a
message, not a state counter, so the counter comes from where the signature
is made. `uses` is the schedule: for each key, the places it signs, one
input of one transaction each, and the counter it signs each at. The HTLC
keys sign the second-level transaction of the `i`-th HTLC output at leaf
`i` (KY8, KY10); the funding keys sign a hand-made spend of the funding
output at commitment leaf 2, the commitment at commitment leaf 3 and the
cooperative close at closing leaf 0, counter `2 ^ 2 + 0`. `#guard`s check
that no key has a counter at two places, that each key's counters are
successive, that each selects a leaf of the key's layout, and that each
layout but the funding keys' has exactly as many leaves as signatures.
`leafId_injective` turns distinct counters of one key into distinct leaves,
and the run's last check covers distinct keys. The guards check the
schedule, not that each transaction is built with its own place: two
transactions built with one `Site` would share counters unseen. The funding
keys have both paths, so a funding key asked to sign at a place with no
counter would sign statelessly, which uses no leaf. Before 2026-12-14 each key
signed at one fixed leaf and reused it. To see the guards bite, two copies
of the module were checked on 2026-12-14, one with the wallet's second
counter equal to its first and one with the payment key's chain one leaf
short; each failed two `#guard`s.

`lake exe pqchain-shrincs data/shrincs.csv` on 2026-12-14, on arm64 macOS,
printed `43 vectors from btcd, 0 failures, 70685 ms` and
`27 channel checks with real SHRINCS signatures, 0 failures, 10879 ms`, in
89 seconds of wall time with a peak resident size of 53 MB. After the run
moved to successive leaves, the binary built by `lake build pqchain-shrincs`
printed `43 vectors from btcd, 0 failures, 52188 ms` and `28 channel checks
with real SHRINCS signatures, 0 failures, 9713 ms`, in 64.82 seconds of
wall time with a peak resident size of 52,936,704 bytes, one run on the
same kind of machine.

### Choices

| Point | Choice |
|---|---|
| The SHRINCS context string of a signature in a script | The base layer does not say. `shrincsSchemes` takes it as an argument, and the run uses `pqsig`'s, `pq-lightning-channels/commitment_signed/v0`, which `pqsig` marks a placeholder |
| The closing leaves | `pqsig`'s proposal (pull request 38), not the spec: rule LF3 still takes the closing leaves from the top of a balanced tree. The theorems are about the proposal |
| What a leaf is | The inputs of its WOTS+C secret, `LeafId`, so that two signatures share a leaf exactly when they share a one-time secret's inputs |
| The run's trees | One leaf for each signature a key makes in the run, an unbalanced chain where the count is not a power of two, so that the guard on exact leaf counts can be stated |
| One bound for both HTLC keys | `Params.maxHtlcs`, the sum of the two nodes' `max_accepted_htlcs`, bounds the outputs of the signer's trees as KY10 bounds the owner's |
| The fixed keys' counters | The counter model of `../lean` (`PqChannels.Leaf.Counter`), persist before sign, for "a counter of its own" in KY5 |

### What is not done

- The spend theorems, the properties and the state machine still take
  signature verification as a parameter, and their toy channels still sign
  with toy schemes. Only the run of this section uses real SHRINCS.
- P-521 is libp521's in `PqChain.Ecc`, but this run signs with the toy
  P-521 scheme.
- The funding signer is a model beside the ledger model, not the Go
  `pqsig.Signer`, which holds no state (issue 26). Its tie to the VCVio
  game is by hand. The reserve (LF3 to LF5) and the stateless path past the
  last leaf (LF7) are not modelled.
- The derivations the spec leaves open are named parameters, and that they
  separate their inputs is a named hypothesis.
- The Go package `pqsig` calls btcd's SHRINCS, which is an unmerged pull
  request (btcd 2707); the vectors are pinned to the revision `go.mod` names.

### Axioms of this layer

`PqChain/Shrincs/Axioms.lean` prints the axioms of every theorem in the
table above and of `Run.active`, and fails the build if a list changes.
`PqChain/Shrincs/KeyAxioms.lean` does the same for the 22 theorems of the
key and signer modules; each list is a subset of `propext`,
`Classical.choice` and `Quot.sound`.

## P-521 from libp521: verification, adaptor signatures, MuSig2 and keys

Added on 2026-12-14. `PqChain.Ecc` gives the base-layer rule's P-521
verifier an implementation, replaces the adaptor interface's hypothesised
laws with theorems about libp521's construction, makes the funding key a
MuSig2 aggregate, and models the P-521 key derivations of rules KY1 to KY3.
Nothing in it says the channel is secure. libp521's Schnorr, adaptor and
MuSig2 constructions are drafts with no security proof, and P-521 is not
post-quantum. SHRINCS is a parameter here; `PqChain.Shrincs` instantiates
it with btclean's transcription.

### libp521

[libp521](https://github.com/Roasbeef/libp521)'s Lean package, the `lean`
directory of that repository, is a Lake dependency of this package, pinned
in `lakefile.toml` to commit `b14f9b7194f038236ec570092e85e9f7ea1f81bc` of
libp521's `main` branch. Its `lean-toolchain` is `v4.34.1` and its mathlib
is commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, the same as this
package's, so Lake builds it here unchanged and neither project is forked.
libp521's `lean-vcv` package, which is on another toolchain, is not used.

The sync rule: the pin moves only to a commit on libp521's `main` whose
`lean/lean-toolchain` and mathlib revision equal this package's. When
btclean moves its toolchain, libp521 has to move first, or the pin stays.
`lake update libp521` rewrites `lake-manifest.json`, and `make chain` must
pass on the new pin, including the axiom audit.

What this package takes from libp521 is executable functions and the
theorems proved about them: `verify`, `signChecked`, `publicX`, `preSign`,
`preVerify`, `adapt`, `roster`, `start`, `share`, `attempt`, `combine`,
and the point, scalar and parsing lemmas under them (`verify_parsed`,
`liftX_sound`, `times_correct`, `plus_correct`, `base_affine` and others).

### Files

| File | What it holds |
|---|---|
| `PqChain/Ecc/Verify.lean` | `verify`, libp521's verifier on btclean's byte lists, and `schemes`, the rule's `SigSchemes` with it for P-521 and a SHRINCS verifier as a parameter. `sign`, `publicKey`, `sign_verifies`, `verify_iff`. |
| `PqChain/Ecc/Points.lean` | Lemmas about libp521's points and byte forms: `verify_sound`, `preVerify_sound`, `unpack_point`, `liftX_flip` and the arithmetic they need. |
| `PqChain/Ecc/Adaptor.lean` | libp521's adaptor scheme at the byte level, `adapt_verifies`, `extract_reveals`, `adapt_eq`, and `adaptor`, the instance of `PqChain.Props.Adaptor`. |
| `PqChain/Ecc/Ptlc.lean` | The PTLC theorems of `PqChain.Props.Adaptor` for `adaptor`. |
| `PqChain/Ecc/Derive.lean` | `HashToScalar`, the derivations of KY1 and KY2 in the group and in libp521's executable points, `commitKeys`, and BOLT 3's shachain. |
| `PqChain/Ecc/MuSig.lean` | `aggregate`, `fundingKeys` (FO1, FO2) and the nonce flow over libp521's session functions (KY12, KY13). |
| `PqChain/Ecc/Tests.lean` | 30 `#guard` checks: the shachain vectors and one channel with real P-521 signatures. |
| `PqChain/Ecc/Axioms.lean` | The axiom audit. |

### Verification

`Ecc.verify` is `P521.Spec.verify P521.Spec.shake` on byte lists: a 66-byte
x-only key, a message and a 132-byte signature. `Ecc.schemes v` is a
`SigSchemes` with it as `verifyP521`. Every theorem of the layers above is
stated for any rule, so each holds for a rule built from `Ecc.schemes`;
nothing in those layers changes. `verify_iff` states what the verifier
accepts as the equation `z*G = R + e*P` over the points with even y of the
two x coordinates, which is libp521's `verify_parsed` restated for lists.

### Adaptor signatures

`Ecc.adaptor S hS` is libp521's scheme as an instance of `Adaptor S`, for
any `S` whose P-521 verifier is `Ecc.verify`. A point is compressed with
libp521's `pack`, `preVerify` is libp521's, `adapt` is libp521's `adapt`
made total (`adapt_eq` says they agree where libp521's is defined), and
`extract` is libp521's extraction without the final check against `T`.
`Completes pre sig` says the signature's first 66 bytes are the
pre-signature's nonce x coordinate, for a 133-byte pre-signature.

The three law fields are theorems. `adapt_equation` is `adapt_verifies`,
and `extract_equation` is `extract_reveals`: from libp521's `preVerify` and
`verify` on the same key and message, `extract` is a scalar of `T`. This is
the step that "The adaptor interface and libp521" above says libp521 argues
only in prose: from libp521's group identities to its byte-level
`preVerify` and `verify`. It is now checked.

`PqChain.Ecc.Ptlc` states `offeredPtlc_claim_reveals`,
`receivedPtlc_success_reveals` and `reveals_presigned` for this instance.
Their hypotheses are the tree's binding hypothesis and `Active`, and for
`reveals_presigned` that the witness item completes the pre-signature the
owner made over the one-input claim transaction. That last hypothesis is
where unforgeability under `local_htlcpubkey` would enter, and it is not
proved. The point lock goes no further than this, because no script holds
the point (document 4, section 1).

### MuSig2 and the funding key

`fundingKeys a b pqa pqb` builds the funding tree's keys from the two
nodes' keys: `P_agg` is libp521's `roster` over the two 67-byte
`funding_pubkey`s in libp521's lexicographic sort, and the two
`pq_funding_key`s are in byte order, lesser first (FO1, FO2).
`fundingKeys_comm` says the result does not depend on which node is `a`,
for distinct keys.

The nonce flow is the one the spec's README gives under "Nonces": two
sessions for each commitment, one for each funding leaf, a verification
nonce sent ahead and a signing nonce sent with the partial signature.

| Theorem | What it says | Rule |
|---|---|---|
| `verificationState_message` | a verification nonce, libp521's `start` with no message and a seed from `NonceSeed`, is bound to no message | KY13 |
| `signingState_message` | a signing nonce is bound to its message, so with libp521's `wrong_message` it gives no partial signature on another | KY13 |
| `verification_pair_stable` | the public nonce pair for a commitment and a leaf is a function of the secret, the commitment number and the leaf, so a node sends the same pair after a reconnection. It holds by the definition of `verificationState` | KY13, MC8 |
| `seeds_differ` | two sessions get different seeds, when the seed derivation separates them | KY12 with KY13 |
| `signOnce_twice` | a session's state gives one partial signature: a second `attempt` for it gives none, whatever the message (libp521's `consumed`) | KY12 |
| `runSign_once` | in any sequence of signing requests, the sessions for which a partial signature was made are pairwise distinct | KY12 |
| `combine_verifies` | a signature `combine` returns verifies under the aggregate key | FO1 |

`signOnce_twice` and `runSign_once` are about a node that takes a session's
state only from its store, where `attempt` leaves `none`. They follow from
libp521's `attempt` and say nothing about a node that derives its
verification nonce again, which KY13 recommends: such a node gets a fresh
state that signs any message, and relies on MC8 (sending the same partial
signature after a reconnection and not signing again), which is not
modelled.

`NonceSeed`, the derivation of a verification nonce's seed, is a parameter
(open point 3), and `NonceSeed.Separates` is the property KY12 needs of it,
taken as a hypothesis. The flow is checked by these theorems over libp521's
session functions and by the checks of `PqChain.Ecc.Tests`. It is not model
checked. libp521's session functions are a single node's view; the exchange
between the two nodes over the wire codecs is in
[`PqChain.Pair.Nonces`](#two-nodes).

### Key derivation

`HashToScalar` is the hash to a scalar of open point 3, a parameter:
every definition and theorem holds for every value. The group forms
(`tweak`, `derivePub`, `derivePriv`, `revocationPub`, `revocationPriv`,
`commitPoint`) are BOLT 3's formulas over libp521's curve, and the forms
ending in `J` compute the same over libp521's executable points, with a
theorem tying each pair (`derivePubJ_eq` and the others).

| Theorem | What it says |
|---|---|
| `derivePriv_spec` | the derived private key's point is the derived public key (KY1) |
| `revocationPriv_spec`, `revocation_of_secret` | the revocation private key computed from the `revocation_basepoint` secret and the per-commitment secret is the private key of `revocation_pubkey` (KY1, KY2) |
| `revocation_signs` | a signature by that private key verifies under the commitment's revocation key |
| `keys_differ`, `htlcKeys_differ` | two x-only keys differ when their scalars are nonzero, differ, and are not negatives of each other; `htlcKeys_differ` is this for `local_htlcpubkey` and `remote_htlcpubkey`, with the two derived HTLC private scalars |
| `revocation_ne_delayed` | `revocation_pubkey` and `local_delayedpubkey` differ under the same kind of condition |
| `commitKeys_fixed` | the fixed SHRINCS keys and `remotepubkey` of a commitment do not depend on the commitment (KY3) |
| `commitKeys_revocation` | the revocation key of `commitKeys` is the x-only key of the revocation private key from both secrets |
| `generate_derive` | BOLT 3's `generate_from_seed` from a prefix's secret gives the secret of any index with that prefix, which is what lets a node store one secret per prefix |

The conditions of `htlcKeys_differ` and `revocation_ne_delayed` are
hypotheses about scalars, which the derivation makes hold except with
negligible probability. That probability is not modelled.

`commitKeys` builds a commitment's `CommitKeys` from the two nodes'
basepoints, the owner's per-commitment point and `per_commitment_hash`,
and the two SHRINCS HTLC keys, which are inputs here. Since 2026-12-14
`PqChain.Shrincs.Keys.commitKeysOf` feeds it the keys `PqChain.Shrincs.Keys`
generates ([The SHRINCS keys and their
counters](#the-shrincs-keys-and-their-counters)).

### The checks with real signatures

`PqChain/Ecc/Tests.lean` runs libp521's functions on fixed secrets, under
the rule of `PqChain.Tx.Tests` with `Ecc.verify` for P-521 and the toy
SHRINCS verifier. The secrets are small fixed numbers. The hash to a scalar
and the nonce seed derivation are given test instances built from SHA-256,
which are choices for the checks and not proposals for the spec.

- `secretOf` gives the five `generate_from_seed` vectors of BOLT 3,
  appendix D, read at commit `191462825ae341f0a27098765c075f01ca9bc6c2` of
  lightning/bolts.
- Each key of the commitment from `commitKeys` is the x-only key of the
  private key the derivation gives, and the two HTLC keys differ.
- The commitment spends the funding output through `funding_ecc` with a
  MuSig2 signature: node A's verification nonce, derived and bound to no
  message, and node B's signing nonce, bound to the message, each give one
  partial signature through `attempt`, and `combine` joins them. The
  closing transaction spends it through `funding_hybrid` with a MuSig2
  signature and two toy SHRINCS signatures.
- The revocation spend of `to_local` is signed with the revocation private
  key computed from node B's `revocation_basepoint` secret and node A's
  per-commitment secret.
- The PTLC-claim transaction carries the owner's pre-signature completed
  with the payment scalar, under hash type `0x83`, and the scalar extracted
  from that pre-signature and the witness is the payment scalar.
- Each refusal takes an accepted witness and changes one item, and the
  unchanged witness is checked to be accepted first. A toy signature, a
  MuSig2 signature on another message and a signature by one funding key
  alone are refused for the funding spend. A revocation signature by the
  `revocation_basepoint` secret alone, or by the per-commitment scalar
  alone, is refused. For the claim, the completion rebuilt from the
  pre-signature is accepted, and the pre-signature not completed, in a
  signature's form and length, is refused. A signing nonce bound to one
  message gives a partial signature on it and none on another, while a
  verification nonce gives one on either.

The transaction builders run the rule's signature checks while they build,
so a builder given a bad signature returns nothing. That is why the
refusals change a built witness rather than build with bad material.

### Axioms of this layer

`PqChain/Ecc/Axioms.lean` fixes the axioms of 39 theorems and definitions
of this layer. Each list is a subset of Lean's three, and for the four
theorems of `PqChain.Ecc.Ptlc` the one `bv_decide` certificate from
btclean's CompactSize codec as well. libp521 adds no axiom to any of them.
`seeds_differ` depends on none.

### What this layer does not do

- **Unforgeability and knowledge.** As in the layers above, no theorem
  assumes that a signature cannot be forged or a discrete logarithm found.
  The theorems are about what the functions compute.
- **SHRINCS.** Its verifier is still a parameter, and the checks use the
  toy one. `commitKeys` takes the HTLC keys as inputs; KY4 to KY11, the
  SHRINCS keys' generation and counters, are in `PqChain.Shrincs.Keys`.
- **The hash to a scalar and the nonce seed.** Both are parameters (open
  point 3). The checks fix test instances only to run.
- **Two nodes exchanging nonces.** The nonce flow is stated here over one
  node's session functions. [`PqChain.Pair.Nonces`](#two-nodes) runs both
  nodes' sides over the wire codecs. The flow is not model checked.
- **libp521's reductions.** libp521's `lean-vcv` package reduces properties
  of its constructions to assumptions; composing those with this package is
  separate work and is not done here.
- **The state machine.** `PqChain.Flow` still runs on the toy channel. Its
  theorems hold for any rule, so they hold for one built from
  `Ecc.schemes`, but no run of it uses real signatures.

## What each party knows, and that a step exists

Added on 2026-12-14. `PqChain.Know` is the layer above the state machine
and the P-521 and SHRINCS layers. `PqChain.Flow` moves an output with
signing material given as a function and says nothing about where the
material comes from. This layer says where: a party's view is what it holds
and what it has received, and the material of a view is computed from it
with libp521's P-521 signer and btclean's reference SHRINCS signer. It then
states, for every output of a published commitment, which party has a step
that spends it, under which condition, and that the base-layer rule accepts
the step's witness.

**Nothing here says the channel is secure.** That a party has a step is
proved. That no other party has one is not: it needs that signatures
cannot be forged, which this layer takes as a named hypothesis for each key
it needs and ties by hand to the reductions of
[`../vcvio`](../vcvio/README.md). The base layer is a proposal with no BIP
text.

### The files of `PqChain.Know`

| File | What it holds |
|---|---|
| `PqChain/Know/Leaf.lean` | When a leaf's satisfier returns items that fit a witness (`Ready`), and one lemma for each leaf of every tree saying which material and which lock make it so. |
| `PqChain/Know/Build.lean` | A one-input spend through a ready leaf is assembled by `spendTx` and `spendPlan` (`assemble_spendPlan`). |
| `PqChain/Know/View.lean` | `Holds`, `Received`, `View`, the candidates a view puts forward for a key on a leaf, and `View.material`. |
| `PqChain/Know/Exists.lean` | For each step that spends an output of a published commitment, the step returns a move when its leaf is ready (`ReadyOn`), and `fire_one`, which makes the move a step of the machine. |
| `PqChain/Know/Who.lean` | For each output, the party whose view makes the leaf ready, and the condition. |
| `PqChain/Know/Exclusive.lean` | Who else can have made an accepted spend, under `NoForgeryP521` and `NoForgeryShrincs`. |
| `PqChain/Know/Run.lean` | The state machine run from each party's view with libp521's signatures, checked by `#guard`. |
| `PqChain/Know/Axioms.lean` | The axiom audit. |

### A party's view

`Holds` is a party's secrets: P-521 secret scalars, auxiliary randomness
for the signer, SHRINCS secrets (the 48-byte seed, the layout and mode it
was generated with, and the counter the next signature uses), its
revocation basepoint secrets, preimages and adaptor scalars. `Received` is
what it was sent: signatures by key, adaptor pre-signatures by key, the
counterparty's revealed per-commitment secrets, and preimages learnt from
the chain. `View.p521Secrets` adds, for each revocation basepoint secret
held and each per-commitment secret received, the revocation private key
of KY1, so a node that has the counterparty's secret can sign for the
revocation key without being given that key.

`View.material` is the `Mat` of a view. For each key it puts forward the
first candidate that the leaf's checker accepts and that fits a witness:
its own P-521 and SHRINCS signatures on the leaf's signature hash, the
signatures it received for the key, and each pre-signature it received for
the key completed with each adaptor scalar it holds. As secrets it puts
forward the 32-byte ones held or received.

The two signers can refuse: libp521's checked signer returns `none` when
its nonce hash is zero, and the SHRINCS signer refuses when its mode
disables the path, its counter selects no leaf, or grinding on the
stateful path finds no counter that fits. Both depend on the message, so
a key need not sign every message; that is argued here, not proved. `HoldsP521 key M` and `HoldsShrincs key M` say
the view holds the key's secret and the signer returns a signature on the
messages `M` admits, and every theorem below takes `M` to be
`StepSighash`, the one signature hash of the step's own spend.

### Which party has a step

Each theorem of `Who.lean` concludes `Steps`: from any published state in
which the output is unspent and its outpoint was not spent before, `fire`
takes the step and returns a move, and the rule accepts the move's witness
for the output. The rule is one whose verification is libp521's and the
reference SHRINCS verifier (`Real`).

| Theorem | Output | Who | Condition |
|---|---|---|---|
| `toLocal_owner` | `to_local`, second-level | owner | the input's sequence is `to_self_delay`, version 2 or more |
| `toLocal_revoked` | `to_local`, second-level | remote | the owner's per-commitment secret received, and the remote node's revocation basepoint secret held |
| `toRemote_remote` | `to_remote`, PTLC claim output | remote | none |
| `entry_revoked` | HTLC or PTLC | remote | as for `toLocal_revoked` |
| `offeredHtlc_remote` | offered HTLC | remote | the payment preimage known |
| `receivedEntry_remote` | received HTLC or PTLC | remote | the lock time at or past `cltv_expiry`, and the input not final |
| `secondLevel_owner` | HTLC or PTLC | owner | the counterparty's second-level signatures held (`Countersigned`); for a received HTLC, the preimage known |
| `offeredPtlc_remote` | offered PTLC | remote | the owner's signature on the claim held, as a received signature or the owner's pre-signature completed with the adaptor scalar |

The anchor is not in the table. `bump_exists` in `Exists.lean` says that
`step` returns a move spending the anchor and a wallet coin when the wallet
coin's leaf is ready, and that readiness is a hypothesis; the move is not
lifted to `fire`, and the anchor has no tree for the rule to check.

Each comes in an ECC form and, where the leaf has one, a hybrid form, which
takes the SHRINCS secret as well. `holdsP521_revocation` says the remote
node holds the revocation key of a commitment exactly when it holds its own
revocation basepoint secret and has received the owner's per-commitment
secret. `countersigned_received` and `countersigned_adaptor` give
`Countersigned` from a received signature and from a received pre-signature
completed with a held scalar.

The lower theorems, of `Exists.lean`, say the same at the level of the
step function for any material that makes the leaf ready:
`sweepLocal_exists`, `sweepRemote_exists`, `secondLevel_exists`,
`remoteSuccess_exists`, `remoteTimeout_exists`, `ptlcClaim_exists`,
`punishLocal_exists` and `punishEntry_exists`, with `fire_one` lifting a
step's move to `fire`, and `bump_exists` for the anchor, which stays at the
step function because the move also spends a wallet coin.

### Exclusivity, under named hypotheses

`NoForgeryP521 rule key signed` says every signature the rule's P-521
verification accepts under `key` is on a message in `signed`, the messages
the key's holder signed, and `NoForgeryShrincs` says the same of SHRINCS.
Under them, `carries_signed` and `carries_signedPq` say a spend that
carries a signature under a key was signed by the key's holder, and
`toLocal_taken`, `toRemote_taken` and `entry_taken`, with their `_pq` forms
for ECC leaves disabled, say whose signing each accepted spend of an output
rests on.

As a statement about every signature the hypothesis is false of any real
scheme, since a forger that guesses the key wins. What `../vcvio` proves is
a bound on the probability that an adversary of its channel game breaks it:
`PqVcv.Channel.channel_ecc` for P-521, `PqVcv.Channel.channel_pq` for the
SHRINCS stateless path, and `PqVcv.Channel.channel_reduction` for both. For
the keys derived from a basepoint by an additive tweak, such as
`localDelayed` and the HTLC keys, the bound is
`PqVcv.Channel.Derived.channel_derived`, and for the revocation key, an affine
tweak of its basepoint, `PqVcv.Channel.Revocation.channel_revocation`. The
VCVio workspace runs on a newer Lean and cannot import this package, so the
tie is by hand: the game's rule restates the shape of the leaf checks, and
a spend that carries the holder's signature and falsifies `SignedSpend` for
the holder's signing oracle's
messages is a win of the game. `channel_pq` does not count forgeries on
SHRINCS's stateful path, and the game's other limits are listed in
[`../vcvio/README.md`](../vcvio/README.md#what-is-not-covered).

### The run with real signatures

`Run.lean` publishes node A's commitment of `Ecc/Tests.lean`, with two
offered and two received HTLCs and one offered and one received PTLC,
through the funding output with a MuSig2 signature. From the published
state it takes every output, each by the party `Who.lean` names and with
that party's view only, signed by libp521's signer: 13 transactions, each
input accepted by the rule with libp521's verifier, and every output spent.
A second run, after node A revealed its per-commitment secret, has node B
take `to_local` and every entry through the revocation leaves, with the key
its material derives, in 9 transactions. Before the secret is revealed node
B's view has no step through the revocation leaf, node A's view has none
for `to_remote`, a view without node B's signature has none to the second
level, and a sweep of `to_local` at version 1 has none.

What the run does not use: every leaf spent is an ECC leaf, so the SHRINCS
verifier is never called, since real SHRINCS signing is too slow for
`#guard` in the interpreter; `lake exe pqchain-shrincs` runs SHRINCS
signatures in a compiled run. The counterparty's signatures are made on
`SIGHASH_DEFAULT` rather than `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY` as HT6
asks, which the rule accepts as well. The hash to a scalar is the test
hash of `Ecc/Tests.lean`, since open point 3 is not decided.

### The hypotheses this layer names

| Hypothesis | Where | What it stands for |
|---|---|---|
| `SignsP521`, `SignsShrincs`, through `HoldsP521` and `HoldsShrincs` | `View.lean`, `Who.lean` | the signer returns a signature on the one signature hash of the step's spend (`StepSighash`); libp521's refuses on a zero nonce hash, SHRINCS's when the mode or counter rules the path out or grinding finds no counter |
| `Countersigned` | `Who.lean` | the counterparty's signatures for the second-level and claim transactions are held, as `commitment_signed` hands them over; given from received items by `countersigned_received` and `countersigned_adaptor` |
| `NoForgeryP521`, `NoForgeryShrincs` | `Exclusive.lean` | no accepted signature on a message the holder did not sign; bounded by the VCVio reductions above, tied by hand |
| the outpoint not spent before | every `Steps` | `fire` checks it, and a run does not prove transaction ids unique |
| the lock conditions | `toLocal_owner`, `receivedEntry_remote` | on the spending transaction's fields; that the chain has reached them is `PqChain.Chain`'s |
| `HashToScalar` | `View.lean`, `Who.lean` | the hash to a 521-bit scalar of KY1, a parameter, since open point 3 is not decided |
| the step's own terms | every theorem of `Who.lean` | the output's value covers the spend's output (`hout`), ECC leaves are enabled for a spend that is not hybrid (`hen`), and `to_self_delay` and `cltv_expiry` are not zero |

### The axioms of `PqChain.Know`

`PqChain/Know/Axioms.lean` prints the axioms of 29 theorems of this layer
and fails the build if a list changes. Each list is a subset of Lean's three
and the `bv_decide` certificate inherited from btclean's CompactSize codec. The
hypotheses above are in the statements and are not axioms. This layer adds
none.

### What `PqChain.Know` does not do

- **Exclusivity without a hypothesis.** That only the named party has a
  step rests on `NoForgeryP521` and `NoForgeryShrincs`, which are bounded
  in a separate workspace and tied by hand.
- **SHRINCS keys from their derivation.** A SHRINCS secret is held as a
  seed and a layout. KY4 to KY11, which derive them, are modelled in
  `PqChain.Shrincs.Keys` and the funding signer in
  `PqChain.Shrincs.Signer`, but this layer does not use either, and its
  views track no counter across signatures.
- **The protocol's signing.** Which messages a node signs is `signed`, a
  parameter. That an honest node signs only what the protocol asks, and
  that `commitment_signed` hands over every signature `Countersigned`
  needs, is not derived from the message flows, which are not modelled.
- **Time.** The conditions are on the spending transaction. The chain
  reaching them is the layer below.
- **Two nodes.** The views are given. Nothing derives node B's view from a
  run of the protocol with node A.

## The channel on a chain

`PqChain.Chain` puts the channel's transactions in blocks. It connects the
layers above to btclean's consensus model: `BlockConnects`, every rule
Bitcoin Core v28.0 enforces when it connects a block, and `ValidChain`, its
fold from a genesis block. The lock times of the scripts are checked there
against block heights and the median time past, and the coins a block
spends carry the height Core recorded when it created them. Every
assumption about confirmation is a hypothesis with a name, and none is
proved.

### Files

| File | What it holds |
|---|---|
| `PqChain/Chain/Block.lean` | The base-layer rule as a soft fork on `BlockConnects`, its checker, and what one block that connects says: the base-layer rule accepted each input, BIP68 held, `IsFinalTx` held, and no coin is above the block. On a valid chain, no outpoint is spent twice. |
| `PqChain/Chain/Timing.lean` | The timing theorems: the delay of `to_local` on chain, the revocation race, the HTLC windows and the conflict. |
| `PqChain/Chain/Policy.lean` | Fees and BIP 431's rules 3 to 6 as a policy layer apart from consensus, the stateless SHRINCS theorem, and the sizes of the toy channel's commitment, child and second-level transactions. |
| `PqChain/Chain/Life.lean` | Run 4 of the state machine (a revoked commitment, published and punished) on a chain of 112 blocks after genesis that the checker accepts, and the mutations it refuses. |
| `PqChain/Chain/Axioms.lean` | The axiom audit of this layer. |

### The soft fork

An output of the proposed type has a witness version from 2 to 16. Core's
consensus leaves such an output unencumbered, so `BlockConnects` does not
run `verifyOutput`, and btclean's `Script/Pq/README.md` lists no
block-level rule for the type. `PqBlockConnects` is `BlockConnects` and
`PqBlock`: every input of every transaction that is not a coinbase, if it
spends a coin whose script is a base-layer program (rule BL1), is accepted
by `verifyOutput` with the spent outputs and the witness Core's script check
reads. The coin lists are the ones of Core's running view,
`UtxoSet.blockSpentCoinsCore?`, so both halves read the same coins.
`PqValidChain` is the fold, and `checkPqValidChain` the checker, tied to it
by `checkPqValidChain_iff`. The soft fork runs under one set of script
flags at every height: the proposal gives no activation schedule.

`Life.lean` shows that the soft fork is not empty: a spend of a wallet coin
whose witness is one byte connects under Core's rules and is refused under
the soft fork with `"pq-scripts"`.

### The theorems

`Active` and binding are the standing hypotheses of `PqChain.Props`.
`Fresh` is btclean's freshness hypotheses over a valid chain, named once:
no txid collision among the chain's transactions, the parameters' BIP34
limit at most `2 ^ 31`, repeated coinbases from before BIP34 recreating
only unspent outpoints, and a chain below the height where BIP30 is
enforced again.

| Theorem | What it says | Hypotheses |
|---|---|---|
| `ValidChain.spend_unique` | On a valid chain, two transactions that are not coinbases and spend one outpoint are the same transaction of the same block | `Fresh` |
| `coin_height_le` | A coin a block spends was recorded at a height of at most the block's | the state holds no coin above its height, which `heightsBelow_before` proves for every state after blocks from genesis |
| `BlockConnects.relativeLock`, `BlockConnects.lockTime_lt` | BIP68 and `IsFinalTx` read from one block that connects | CSV active for the first; a nonzero height lock and a non-final input for the second |
| `toLocal_confirms_after_delay`, `secondLevel_confirms_after_delay` | A spend of a `to_local` or second-level coin without the revocation key's signature, in a block that connects under the soft fork, is at least `to_self_delay` blocks above the coin | binding, `Active`, a delay below `2 ^ 16`, CSV active |
| `revocation_first` | On a valid chain under the soft fork, if a spend of a revoked commitment's `to_local` is broadcast when the next block has height `t` and is included within `d` blocks, and `t + d` is below the coin's height plus `to_self_delay`, then the coin is spent by a block at height at most `t + d`, and every spend of it carries the revocation key's signature. The owner's delayed sweep never confirms on that chain | `Fresh`, `IncludedWithin`, `ToLocalAt`, binding, `Active`, a delay below `2 ^ 16`, CSV active from the coin's height |
| `receivedHtlc_timeout_after_expiry`, `receivedPtlc_timeout_after_expiry` | A spend of a received HTLC or PTLC coin that carries neither the owner's HTLC signature nor the revocation key's is in a block above `cltv_expiry` | binding, `Active`, `cltv_expiry` below 500,000,000 |
| `htlcTimeoutTx_after_expiry` | An HTLC-timeout or PTLC-timeout transaction the builder returns is in a block above `cltv_expiry` | the builder returned it, a nonzero `cltv_expiry` below 500,000,000 |
| `htlcSuccessTx_final` | An HTLC-success or PTLC-success transaction the builder returns meets the finality rule at every height and time, and its input's sequence is 0 | the builder returned it |
| `funding_spent_once` | If the transaction a run publishes to spend the funding output is on the chain, no other transaction of the chain spends it | `Fresh` |
| `stateless_input_over_child_limit` | A transaction with an input whose witness is at least a stateless SHRINCS signature, 5,777 bytes, is over 1,000 virtual bytes by the method of appendix A | none |
| `TrucPackage.childPays` | In a version 3 package whose parent pays no fee, the child pays the minimum rate on both sizes | the package |

Together the HTLC theorems give the windows of HT2 and HT4 on chain: the
remote node's timeout of a received HTLC, and the owner's HTLC-timeout
transaction of an offered one, confirm only above `cltv_expiry`, and the
success paths carry no lock. That the offered output's timeout is only the
transaction the remote node signed is `TwoKey.lockTime_of_presigned` of
`PqChain.Props`, under `OnlySigned`.

### The named hypotheses

| Hypothesis | What it stands for |
|---|---|
| `IncludedWithin blocks tx o t d` | Miner inclusion. `tx` spends `o`, and it or a conflicting spend of `o` is in a block at height at most `t + d`. Whether miners include a transaction depends on its fee and the relay policy, which nothing in the consensus model decides |
| `ToLocalAt rule params blocks o k h₀` | Every spend of `o` on the chain reads a `to_local` coin of the keys `k` that consensus recorded at height `h₀`: "the commitment confirmed at `h₀`", stated as what the spends read. That the coin is the one the commitment created is not derived from the commitment's place in the chain |
| `Fresh params blocks` | btclean's freshness hypotheses, above |

### The chain on the toy channel

`Life.lean` builds a chain with the parameters of btclean's synthetic test
chain: every soft fork active from block 1 or 2, a proof-of-work limit of
`2 ^ 256 - 1` with no retargeting, and a halving every 150 blocks. Blocks 1
to 101 hold only a coinbase. Block 102 spends block 1's coinbase output to
three wallet coins of the new type. From block 103, one block holds each of
the ten transactions of run 4 of `PqChain.Flow.Tests`, with its wallet coins
moved to block 102's outputs. Blocks that carry witness data commit to it
(BIP141). Block times start at 1,700,000,000 seconds, because the
commitment's lock time is a time lock that the finality rule checks against
the median time past.

| Check | Result |
|---|---|
| The chain under the soft fork and under Core's rules alone | both accept it |
| The owner's delayed sweep of the revoked commitment's `to_local`, made by the machine's `sweepLocal` with sequence 144, in a block 1 and 143 blocks after the commitment's | refused, `"bad-txns-nonfinal (BIP68)"` |
| The same sweep 144 blocks after the commitment's | accepted |
| The opener's current commitment, which spends the funding output, in the block after the revoked one | refused, `"inputs"` |
| The current commitment in place of the revoked one | accepted |
| A spend of a wallet coin with a one-byte witness | accepted by Core's rules, refused by the soft fork with `"pq-scripts"` |

The toy schemes accept anyone's signature, so these checks show that the
definitions evaluate as stated and that each rule refuses what it should.
They say nothing about any signature scheme.

### Fees and relay

`Policy.lean` is apart from the consensus modules because none of it is
consensus. It states rules 3 to 6 of BIP 431, read at a pinned commit of
bitcoin/bips (see [the source page](../../wiki/sources/bip-431-433.md)), as
`TrucPackage`, a parent and its one child. The sizes are not sigop-adjusted,
because btclean's model has no signature-operation count for the new type.
Under btclean's serialization, for the toy channel's commitment with seven
outputs:

| Leaves | Commitment (vB) | Fee-paying child (vB) | A package with the commitment |
|---|---|---|---|
| ECC | 382 | 195 | yes, at 1 sat/vB |
| Hybrid, stateful | 845 | 346 | yes, at 1 sat/vB |
| Hybrid, stateless | 3307 | 1653 | no: the child is over 1,000 |

The three child sizes, 195, 346 and 1,653, equal the child column of
appendix A, section 3, as `Tx/Sizes.lean` reproduces it. Every second-level transaction is version 3
within rule 4, and through stateless leaves each is over the child limit as
well. `shrincsStateless_vbytes` says the signature alone is 1,444 virtual
bytes, rounded down.

### Axioms of this layer

`PqChain/Chain/Axioms.lean` fixes the axioms of 27 theorems. Each list is a
subset of Lean's three, the `bv_decide` certificate of btclean's
`CompactSize.decode_encode` that the other layers inherit, and a second one
of `CompactSize.encode_head`, which enters through btclean's transaction
codec and so reaches every theorem about blocks. btclean's own audit admits
both. This layer uses no `bv_decide` and adds no axiom.

### What this layer does not do

- **Knowledge and forgery.** `revocation_first` says every spend of the
  coin carries the revocation key's signature. It does not say who made
  it.
- **Reorganisations.** Every theorem is about one valid chain. Nothing says
  which of two chains a node follows, or what survives a reorganisation.
- **Miner behaviour and fees.** Inclusion is the hypothesis
  `IncludedWithin`. No theorem says a fee is enough for a miner to include
  a transaction.
- **Which coin a spend reads.** `ToLocalAt` is a hypothesis. That the coin
  at the commitment's outpoint is the one the commitment created, and stays
  so until spent, is not derived here.
- **Time locks in seconds.** The theorems take heights. The commitment's
  own time lock is checked only by the chain of `Life.lean`.
- **Activation.** The soft fork runs under one set of flags at every height.
- **Relay beyond rules 3 to 6.** Sigop adjustment, sibling eviction,
  replacement and the ephemeral dust rule are not modelled.
- **Stateful and stateless runs on the chain.** `Life.lean` runs the ECC
  setup only.

## Two nodes

Every theorem of [`../lean`](../lean/README.md) is about one node's ledger.
`PqChain.Pair`, since 2026-12-14, puts two ledgers of that model side by
side, unchanged, and joins them by a network, so that the turn protocol's
properties between the nodes are stated and proved over every behaviour.
It then runs the same world on bytes, through the codecs of
`PqChain.Wire`, and adds the funding flow, the closing flow and the MuSig2
nonce exchange between the two nodes.

### The model

A `World` is two ledgers, the messages in flight to each, whether the
connection is up, and whether a node has failed the channel. A node
receives from the front of its own queue, so each direction is delivered in
order, as BOLT 8's transport does, and nothing orders the two directions.
The steps are a local command (`add`, `fulfill`, `fail`, `sign`,
`requestTurn`), a receive, a rejection that fails the channel, a cut that
drops everything in flight, and a reconnection at which both nodes restart
from disk and exchange `channel_reestablish` (rules E1 to E7). A crash is a
cut, since a node restarts from its persisted state either way (rule E1,
and the owner's ruling on issue 23). The states inside a turn (an update
sent and not received, a `commitment_signed` in flight, a revocation in
flight) are states of the world. No step corrupts or forges a message.

`Conf` lists six shapes of a world, in the order a turn goes through them,
and `reach_inv` proves that every reachable world has one of them, with
either node as the holder. Each step was computed exactly in each shape
(`PqChain.Pair.Deliver` for messages, `PqChain.Pair.Relink` for
reconnection).

### The theorems

| Theorem | What it says | Property |
|---|---|---|
| `agreement` | in a reachable world in which both nodes rest, each node's current commitment is the other's view of it, and the two have one height (`rest_heights`) | P2 |
| `views_agree_pair` | at every moment, inside a turn as well, the nodes agree on every commitment of one owner and height that both hold | P2 |
| `one_holder` | no reachable world has both nodes holding the turn | P6 |
| `never_fails`, `step_never_fails` | no reachable world has failed the channel, and no step from one fails it: neither node rejects a message of the other or fails to reestablish | P8 |
| `liveness` | under `Fair σ n`, node `n` holds the turn at some instant after any instant | P7 |
| `reach_normal` | every removal in a reachable world has the hash lock kind, which is what lets a codec without a lock kind on removals give back the sender's update | |
| `Material.dec_enc` | a message the receiver's ledger accepts decodes from its encoding to itself | |
| `wreach_sim` | every world the byte-level world reaches is the encoding of a world the message-level world reaches | |
| `wired_agreement`, `wired_one_holder`, `wired_never_fails` | P2, P6 and P8 on bytes | P2, P6, P8 |
| `wxstep_complete` | every step of the message-level world whose messages fit the `u64` fields is a step on bytes. It is stated step by step; no theorem composes it over a run | |
| `testMaterial_opens` | the test material satisfies `Material.Opens`, so that hypothesis can be met | |
| `fund_agrees` | the funding flow completes and each node reads exactly what the other sent. It is about the codecs: the nodes keep no state and check only each message's type and channel id, and nothing ties the result to `World.init` | |
| `close_agrees`, `close_from_rest` | the closing flow completes, each node reads exactly what the other sent, and the closer builds `closing_complete` from the closee's own `shutdown`. `close_from_rest` sets this beside P2 for a resting world; the flow does not take the commitments | CL1 |
| `same_pairs`, `exchange_verifies`, `announce_stable` | in the MuSig2 exchange, both nodes sign over the same public nonce pairs; a signature the exchange returns verifies under the aggregate key, which holds by libp521's `combine`, which checks before it returns (one `#guard` shows that the exchange returns one with libp521 keys); and a node announces the same verification nonce after a reconnection | KY13, FO1 |

`liveness` is proved by a ranking argument: after the last disconnection
the connection comes back and stays up, from then on no step raises the
rank of a node that does not hold the turn (`progress`), and the step
`helper` names is always enabled (`helper_enabled`) and lowers it.

### Named hypotheses and parameters

| Name | Kind | What it stands for |
|---|---|---|
| `Fair σ n` | hypothesis of `liveness` | weak fairness of each node's receive and sign, of `n`'s own request for the turn, and of reconnection, and finitely many cuts. The TLA+ model's `TurnLiveness` takes weak fairness of each node's whole protocol process and of reconnection, a `wants` set once by an unfair user step, and at most `MaxFaults` faults. `Fair` is stronger: per-step fairness, and `n` wanting the turn for the whole behaviour. It can be met (a scheduler that takes the enabled steps in turn and never cuts), but no such behaviour is built in Lean |
| `Material` | parameter of the byte-level world | how a node makes its `commitment_signed` (`sealSig`) and reads one (`readSig`), its per-commitment points and secrets, the TLVs of `revoke_and_ack` and the nonces of `channel_reestablish`, the channel id, and the shape of a commitment's HTLC outputs that a receiver parses `commitment_signed` against (`shapeOf`) |
| `Material.Opens` | hypothesis of the byte-level theorems | for a signature at its digest's height, the receiver that expects that digest reads back from the sealed `commitment_signed` the flag the sender sealed. It stands for "a signature on the digest the receiver expects verifies exactly when the sender's did", which is about the signature schemes and is not proved here. `testMaterial_opens` shows that it can be met |
| `Msg.Fits`, `Reest.Fits` | hypothesis | every HTLC id and commitment height is below 2^64, so it fits BOLT 2's `u64` fields |
| `NonceSeed` | parameter of the MuSig2 exchange | the derivation of a verification nonce's seed (open point 3), as in `PqChain.Ecc.MuSig` |

### Choices where the spec is silent

The turn's types are the spec's for `update_noop` (129) and `yield` (138)
and BOLT 2's for the rest (128, 130 to 133, 136); the funding flow's are
BOLT 2's (32 to 36) and `shutdown` is BOLT 2's 38; `closing_complete` (40)
and `closing_sig` (41) are PR 1330's. The BOLT types were recalled and not
re-read. Each message is its type, the channel id, the fixed fields the
ledger reads, and the message's TLV stream; the rest of BOLT 2's fixed
fields (an add's amount, hash, expiry and onion, a fulfill's preimage, a
failure's reason, and the funding and closing flows' amounts, scripts and
fees) are not modelled. Neither are `payment_scalar` (rule PT15), BOLT 2's
33-byte `next_per_commitment_point` in `revoke_and_ack`, which the spec
neither keeps nor drops, and the data-loss fields of `channel_reestablish`
(open point 8). The funding and closing flows run over a connection that stays up.

### Files

| File | What it holds |
|---|---|
| `World.lean` | the world, its steps, reachability, and the module's account of the network |
| `Deliver.lean`, `Relink.lean` | each message and each reconnection, computed in each shape |
| `Shape.lean`, `Preserve.lean` | the six shapes and the proof that every step keeps them |
| `Props.lean` | P2, P6 and P8 |
| `Rank.lean`, `Advance.lean`, `Enable.lean`, `Live.lean` | the rank, progress of each step, the helper step, and P7 |
| `Normal.lean` | removals carry the hash lock kind |
| `Frame.lean`, `Wired.lean` | the turn's messages as bytes, and the world on bytes |
| `Nonces.lean` | the MuSig2 exchange between the two nodes |
| `Flows.lean` | the funding and closing flows |
| `Tests.lean` | the test material and `testMaterial_opens`, and 13 `#guard` runs: a turn, a turn cut and reconnected, the same on bytes, both flows, and the MuSig2 exchange with libp521 keys |
| `Axioms.lean` | the axiom audit of 19 theorems |

### Axioms of this layer

`PqChain/Pair/Axioms.lean` fixes the axioms of 19 theorems with
`#guard_msgs`. Each list is a subset of `propext`, `Classical.choice` and
`Quot.sound`. The named hypotheses are arguments of the theorems that use
them, not axioms.

### What this layer does not do

- **Corruption and forgery.** No step corrupts or forges a message, so P8
  is about two honest nodes. The TLA+ model corrupts a signature in flight
  (`MaxCorrupt`); here no step does.
- **P9.** Forwarding is left out of the turn protocol by the spec (section
  11 of document 1), and no model has a second channel to forward to.
- **P1, P3, P4, P5 for the pair.** They are proved for one node in
  `../lean` and are not restated over the two-node world.
- **The signatures in the turn.** `commitment_signed` carries its
  signatures through `Material`. The MuSig2 exchange of `Nonces.lean` is a
  function of one session and is not composed into the world, and MC8 is
  not modelled.
- **Amounts and fees**, as in the ledger model.
- **Disconnection during funding and fee bumps during closing.**
