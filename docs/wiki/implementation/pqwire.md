---
title: The pqwire package
type: implementation
updated: 2026-12-15
sources: [docs/formal/chain/README.md, pqwire/doc.go, pqwire/tlv.go, pqwire/values.go, pqwire/messages.go, pqwire/commitment_signed.go, pqwire/vectors_test.go, docs/formal/chain/PqChain/Wire/Messages.lean, testdata/vectors/wire.json]
---

# The pqwire package

`pqwire` encodes and decodes the TLV sets of the nine messages the Lean
package covers (`open_channel` and `accept_channel`, `funding_created` and
`funding_signed`, `channel_ready`, `commitment_signed`, `revoke_and_ack`,
`channel_reestablish`, `shutdown`, `closing_complete` and `closing_sig`),
and the whole `commitment_signed` with its fixed fields. It is a
transcription of `PqChain/Wire` in the [Lean package on btclean](../../formal/chain/README.md):
one struct per TLV set with a field per record, in type order, and the same
choices where the spec is silent, which `Messages.lean` lists.

Each set has a strict decoder and a lenient one, as Lean does. The strict
decoder reads the stream, decodes the records it knows, encodes the result
and accepts only if that gives back the input, so it rejects any record of a
type the message does not know and any form that is not the one canonical
encoding (Lean's `Schema.decode_canonical`). The lenient decoder rejects an
unknown even type, drops unknown odd records and then decodes strictly. The
receiver's shape, which says for each HTLC signature entry whether it is a
plain signature or a pre-signature, is an argument of the
`commitment_signed` codecs, as in Lean.

What ties it to Lean is a set of vectors the Lean decoders compute: 616
TLV-set inputs over the nine schemas and 20 whole `commitment_signed`
messages, valid streams and mutations of them that break one rule each
(truncation, unknown types, order, duplicates, lengths, non-minimal
BigSize, invalid SHRINCS lengths, empty claim lists, a non-empty
`turn_unfinished`). `TestWireVectors` checks that the Go decoders accept
exactly what the Lean decoders accept, strict and lenient, and that what
they accept encodes back to the bytes Lean gives. How the vectors are made
and kept current is on [the chain vectors page](chain-vectors.md).

The stream layer's decoders are also proved. `make goose` checks Go
triples that Goose's translation of `ReadBigSize`, `ReadRecord` and
`DecodeStream` returns, on every input, the value, record or records
`PqChain.Wire`'s decoders return, with a nil error exactly when they
accept, given read access to the input, the package's error variables and
the named hypothesis that `fmt.Errorf` returns a non-nil error. The
encoders `AppendBigSize`, `AppendRecord` and `EncodeStream` are proved to
return `PqChain.Wire`'s encodings, and `wpEncodeDecodeStream` runs the
stream round trip through the two Go functions. Since 2026-12-15 the
`shutdown` set is proved end to end: `Encode` returns
`ShutdownTlvs.schema.encode`, and `DecodeShutdownTlvs` and
`DecodeShutdownTlvsLenient` return what `Schema.decode` and
`Schema.decodeLenient` return, through triples for `readSet`,
`requiredFixed`, `checkCanonical` and `decodeWith` that the other sets can
reuse. The same holds for `channel_ready`, `revoke_and_ack`,
`open_channel`, `funding_created`, `channel_reestablish`,
`closing_complete` and `closing_sig`, with the value codecs they carry:
`PartialSigWithNonce`, the two channel key sets, the funding nonce lists,
`NewShrincsSig` and the hybrid closer and closee sets. To make them
provable, the field loops of `channel_ready`, `revoke_and_ack` and the two
closing sets were unrolled into one block or helper call per field, and the
closee readers copy a partial signature into an array instead of
converting a slice to one, which Perennial's semantics has no rule for;
behaviour is unchanged. Also since 2026-12-15 the `commitment_signed`
set for a shape, the whole `commitment_signed` (encoder and decoder) and
the value codecs only they use (pre-signatures and their list, the SHRINCS
signature list, the HTLC signature list by shape and `checkShape`) are
proved against `PqChain.Wire`, with their loops proved as written
([The Go code](../../formal/chain/README.md#the-go-code)).

The package does no I/O and starts no goroutines. It encodes the TLV
sets, not BOLT 2's own fields of these messages beyond the fixed fields of
`commitment_signed`, which the Lean package does not model either.
