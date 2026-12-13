# Lean on btclean: the channel's message codecs and sizes

This directory is a Lean 4 package, `pqchain`, whose library `PqChain` will
hold the specification of this repository's channel type on top of
[btclean](https://github.com/Roasbeef/btclean), a Lean model of Bitcoin with
verified serialization and a script language, LeanScript. Today it holds one
layer, `PqChain.Wire`: the fields of the channel's messages as codecs with
round-trip and canonicality laws, and theorems about the size of
`commitment_signed`.

It is separate from the other Lean project, [`../lean`](../lean/README.md),
which models the leaf-reuse rule and the ledger, has no dependency, and uses a
different toolchain. Neither imports the other.

Nothing here is about the channel type's security, and nothing here proves it
secure. The theorems are about encodings: that a decoder accepts exactly the
encodings an encoder produces, and how many bytes they take. No signature is
checked, no key is checked to be a point, and no transaction is built.

## Building it

`make chain` from the repository root runs `lake exe cache get` and then
`lake build` in this directory, and fails if a proof uses `sorry` or if the
axiom audit changes. It is not part of `make check`. By hand:

```sh
cd docs/formal/chain
lake exe cache get   # fetch mathlib's build cache; without it mathlib builds from source
lake build
```

| Pin | Value |
|---|---|
| Toolchain | `leanprover/lean4:v4.34.1`, btclean's |
| btclean | `https://github.com/Roasbeef/btclean.git` at `57cb0a04efc5fef8009c9475c7d014dc83367f96`, the tip of `origin/master` on 2026-12-12 |
| mathlib | `v4.34.1`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, through btclean |

btclean's manifest also requires Perennial and Iris, so Lake clones them, but
nothing here imports the module of btclean that uses them, and they are not
built.

Run on 2026-12-12 on arm64 macOS, from a fresh `git clone` of the branch with
mathlib's cache files already in `~/.cache/mathlib` from earlier runs:
`lake exe cache get` followed by `lake build` exited 0 after 1 minute 53
seconds of wall time, most of it cloning the dependencies, and the build's last
line was `Build completed successfully (845 jobs).` A machine without the
cache files downloads mathlib's cache first, which was not timed. Once the
dependencies are in place, `make chain` after a change to one module took 13
seconds of wall time.

## Layout

The package is laid out for the work still to come. Only `PqChain.Wire`
exists; the other namespaces are reserved, and no file has been made for them.

| Namespace | What it holds | State |
|---|---|---|
| `PqChain.Wire` | Message fields as codecs, and the size of `commitment_signed`. | This change. |
| `PqChain.Script` | The output trees of the channel spec, sections 6, 7, 8 and 19, in LeanScript. | Not started. Needs btclean's base-layer model of the new output type. |
| `PqChain.Tx` | The funding, commitment, HTLC and PTLC transactions. | Not started. |
| `PqChain.Flow` | The message flows of the funding, the turn and reconnection. | Not started. |

| File | What it holds |
|---|---|
| `PqChain/Wire/Whole.lean` | `WholeCodec`, btclean's two laws for a decoder that reads to the end of its input, and its links to btclean's `Codec`. |
| `PqChain/Wire/BigSize.lean` | Big-endian integers and BOLT 1's BigSize. |
| `PqChain/Wire/Tlv.lean` | TLV records and streams, typed fields, message schemas and the lenient decoder. |
| `PqChain/Wire/Prim.lean` | The encodings of section 4.4 and rule PT6: keys, nonces, signatures, pre-signatures, SHRINCS signatures. |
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

The SHRINCS sizes are inputs to these theorems, not results. 854 and 644 are
531 + ceil(d/8) + 16 d at depths 20 and 7, the size the Go package `pqsig`
tests against signatures it makes (`TestSignatureSize`, depths 1 to 12) and
that a run on 2026-12-12 measured at depths 2, 7, 16, 17 and 20. Until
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
