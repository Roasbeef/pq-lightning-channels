package pqwire

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
)

// This file holds BOLT 1's BigSize and TLV stream, as PqChain.Wire.BigSize and
// PqChain.Wire.Tlv define them.

var (
	// ErrShort is returned when the input ends before a value it declares.
	ErrShort = errors.New("pqwire: input too short")

	// ErrNonMinimal is returned for a BigSize that is not in its shortest
	// form.
	ErrNonMinimal = errors.New("pqwire: non-minimal BigSize")

	// ErrOrder is returned for a TLV stream whose types do not strictly
	// increase, which includes a type that repeats.
	ErrOrder = errors.New("pqwire: TLV types not strictly increasing")

	// ErrUnknownEven is returned by a lenient decoder for a record of an
	// unknown even type.
	ErrUnknownEven = errors.New("pqwire: unknown even TLV type")

	// ErrMissing is returned when a required record is absent.
	ErrMissing = errors.New("pqwire: required TLV absent")

	// ErrBadValue is returned for a record whose value does not decode as
	// its type's value, including a value of the wrong length.
	ErrBadValue = errors.New("pqwire: bad TLV value")

	// ErrNotCanonical is returned by a strict decoder when what it read does
	// not encode back to the stream it was given: a record of a type the
	// message does not know, or an optional list sent empty.
	ErrNotCanonical = errors.New("pqwire: stream not in canonical form")

	// ErrTooMany is returned for a list of 2^16 entries or more, which no
	// field holds.
	ErrTooMany = errors.New("pqwire: list too long")
)

// AppendBigSize appends the shortest BigSize encoding of n: one byte below
// 0xfd, then 0xfd, 0xfe or 0xff followed by a big-endian u16, u32 or u64.
func AppendBigSize(b []byte, n uint64) []byte {
	switch {
	case n < 0xfd:
		return append(b, byte(n))

	case n < 1<<16:
		b = append(b, 0xfd)
		return binary.BigEndian.AppendUint16(b, uint16(n))

	case n < 1<<32:
		b = append(b, 0xfe)
		return binary.BigEndian.AppendUint32(b, uint32(n))

	default:
		b = append(b, 0xff)
		return binary.BigEndian.AppendUint64(b, n)
	}
}

// ReadBigSize reads a BigSize from the front of b and returns it and the
// bytes after it. A form longer than the value needs, and an input that ends
// early, are rejected (Lean: BigSize.decode).
func ReadBigSize(b []byte) (uint64, []byte, error) {
	if len(b) == 0 {
		return 0, nil, ErrShort
	}

	var (
		n     uint64
		width int
		min   uint64
	)
	switch b[0] {
	case 0xfd:
		width, min = 2, 0xfd
	case 0xfe:
		width, min = 4, 1<<16
	case 0xff:
		width, min = 8, 1<<32
	default:
		return uint64(b[0]), b[1:], nil
	}

	rest := b[1:]
	if len(rest) < width {
		return 0, nil, ErrShort
	}
	for i := 0; i < width; i++ {
		n = n<<8 | uint64(rest[i])
	}
	if n < min {
		return 0, nil, fmt.Errorf("%w: %d in %d bytes", ErrNonMinimal,
			n, width)
	}

	return n, rest[width:], nil
}

// Record is one TLV record: a type and a value.
type Record struct {
	// Type is the record's type.
	Type uint64

	// Value is the record's value, whose length the encoding writes.
	Value []byte
}

// AppendRecord appends a record: its type and its length as BigSize, then
// its value.
func AppendRecord(b []byte, r Record) []byte {
	b = AppendBigSize(b, r.Type)
	b = AppendBigSize(b, uint64(len(r.Value)))

	return append(b, r.Value...)
}

// ReadRecord reads one record from the front of b and returns it and the
// bytes after it. The value aliases b.
func ReadRecord(b []byte) (Record, []byte, error) {
	t, rest, err := ReadBigSize(b)
	if err != nil {
		return Record{}, nil, err
	}
	n, rest, err := ReadBigSize(rest)
	if err != nil {
		return Record{}, nil, err
	}
	if uint64(len(rest)) < n {
		return Record{}, nil, fmt.Errorf("%w: value of %d bytes, %d "+
			"left", ErrShort, n, len(rest))
	}

	return Record{Type: t, Value: rest[:n]}, rest[n:], nil
}

// EncodeStream returns the records one after another. The caller gives them
// in strictly increasing type order, as every message's records are.
func EncodeStream(rs []Record) []byte {
	var b []byte
	for _, r := range rs {
		b = AppendRecord(b, r)
	}

	return b
}

// DecodeStream reads records to the end of b and rejects the stream unless
// their types strictly increase (Lean: TlvStream.decode).
func DecodeStream(b []byte) ([]Record, error) {
	var rs []Record
	for len(b) > 0 {
		r, rest, err := ReadRecord(b)
		if err != nil {
			return nil, err
		}
		if len(rs) > 0 && rs[len(rs)-1].Type >= r.Type {
			return nil, fmt.Errorf("%w: %d after %d", ErrOrder,
				r.Type, rs[len(rs)-1].Type)
		}
		rs = append(rs, r)
		b = rest
	}

	return rs, nil
}

// sameRecords reports whether two lists of records are equal, type and
// value, in order.
func sameRecords(a, b []Record) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Type != b[i].Type ||
			!bytes.Equal(a[i].Value, b[i].Value) {

			return false
		}
	}

	return true
}

// lookup returns the first record of type t (Lean: Field.lookup's find?). A
// decoded stream has at most one.
func lookup(rs []Record, t uint64) (Record, bool) {
	for _, r := range rs {
		if r.Type == t {
			return r, true
		}
	}

	return Record{}, false
}

// isKnown reports whether t is one of the known types.
func isKnown(known []uint64, t uint64) bool {
	for _, k := range known {
		if k == t {
			return true
		}
	}

	return false
}

// readSet decodes a message's TLV stream. Strictly, every record is kept.
// Leniently, a record of an unknown even type rejects the stream and the
// records of unknown odd types are dropped (Lean: Schema.decodeLenient).
func readSet(b []byte, known []uint64, lenient bool) ([]Record, error) {
	rs, err := DecodeStream(b)
	if err != nil {
		return nil, err
	}
	if !lenient {
		return rs, nil
	}

	kept := make([]Record, 0, len(rs))
	for _, r := range rs {
		if isKnown(known, r.Type) {
			kept = append(kept, r)
			continue
		}
		if r.Type%2 == 0 {
			return nil, fmt.Errorf("%w: %d", ErrUnknownEven, r.Type)
		}
	}

	return kept, nil
}

// checkCanonical returns ErrNotCanonical unless the records a decoded message
// encodes to are the records it was read from (Lean: Schema.ofStream).
func checkCanonical(read, encoded []Record) error {
	if !sameRecords(read, encoded) {
		return ErrNotCanonical
	}

	return nil
}
