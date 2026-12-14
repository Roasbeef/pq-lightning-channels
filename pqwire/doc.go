// Package pqwire encodes and decodes the TLV sets of the channel's messages:
// the fields of docs/spec/02-funding-and-messages.md, section 4, and of
// docs/spec/04-ptlcs.md, section 4, in the nine TLV sets that the Lean module
// PqChain.Wire.Messages defines, and the whole commitment_signed of
// PqChain.Wire.CommitmentSigned.
//
// The package is a transcription of the Lean definitions, and the Lean
// package is its specification: a Lean executable writes the vectors in
// testdata/vectors/wire.json, and the tests here reproduce every encoding byte
// for byte and reach the same verdict as the Lean decoders on every input the
// vectors list, accepted or rejected. The boundary exists so that the codecs
// are one transcription of one specification, kept apart from the signature
// and transaction code that fills their fields.
//
// The decoders follow the Lean ones exactly, which fixes three choices:
//
//   - A TLV stream is read whole: BigSize types and lengths in their shortest
//     form, each length within the bytes that remain, and types strictly
//     increasing (BOLT 1, as PqChain.Wire.Tlv states it).
//   - The strict decoder of a set reads every field it knows by type, then
//     encodes what it read and requires the result to be the stream it was
//     given. So a record of a type the set does not know, of either parity,
//     is rejected, and so is an optional list sent empty, since its encoding
//     leaves the record out. Every strict decoder therefore accepts an input
//     only in its one canonical form (Lean: Schema.decode_canonical).
//   - The lenient decoder rejects a record of an unknown even type, drops the
//     records of unknown odd types, and decodes what is left strictly (Lean:
//     Schema.decodeLenient). It accepts whatever the strict decoder accepts,
//     with the same result.
//
// Nothing here checks that a key is a point on the curve or that a signature
// verifies: those are checks of the receiver, not of the encoding.
//
// The code is written as plain functions over byte slices, with no
// reflection and no goroutines, so that a later translation of it into a
// proof assistant has nothing but data and control flow to model.
package pqwire
