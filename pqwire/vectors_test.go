package pqwire

import (
	"bytes"
	"encoding/hex"
	"encoding/json"
	"os"
	"testing"

	"github.com/stretchr/testify/require"
)

// wireVectorsPath is the file docs/formal/chain/Vectors writes from the Lean
// decoders.
const wireVectorsPath = "../testdata/vectors/wire.json"

// tlvVector is one TLV-set vector: an input and the Lean decoders'
// verdicts.
type tlvVector struct {
	Message         string `json:"message"`
	Name            string `json:"name"`
	Shape           string `json:"shape"`
	Input           string `json:"input"`
	Strict          bool   `json:"strict"`
	Lenient         bool   `json:"lenient"`
	LenientEncoding string `json:"lenientEncoding"`
}

// wholeVector is one whole commitment_signed vector.
type wholeVector struct {
	Name   string `json:"name"`
	Shape  string `json:"shape"`
	Input  string `json:"input"`
	Strict bool   `json:"strict"`
}

// wireVectors is the file.
type wireVectors struct {
	Tlvs             []tlvVector   `json:"tlvs"`
	CommitmentSigned []wholeVector `json:"commitmentSigned"`
}

// parseShape reads a shape written as a string of p (plain) and r
// (pre-signature).
func parseShape(t *testing.T, s string) Shape {
	shape := make(Shape, 0, len(s))
	for _, c := range s {
		switch c {
		case 'p':
			shape = append(shape, EntryPlain)
		case 'r':
			shape = append(shape, EntryPre)
		default:
			t.Fatalf("bad shape %q", s)
		}
	}

	return shape
}

// codec decodes a message's TLV set strictly or leniently and encodes the
// result back.
type codec func(b []byte, shape Shape, lenient bool) ([]byte, error)

// enc adapts an encoder that cannot fail.
func enc(b []byte) ([]byte, error) { return b, nil }

// codecs maps each message name in the vectors to its Go codec.
var codecs = map[string]codec{
	"open_channel": func(b []byte, _ Shape, l bool) ([]byte, error) {
		m, err := decodeOpenChannelTlvs(b, l)
		if err != nil {
			return nil, err
		}
		return enc(m.Encode())
	},
	"funding_created": func(b []byte, _ Shape, l bool) ([]byte, error) {
		m, err := decodeFundingCreatedTlvs(b, l)
		if err != nil {
			return nil, err
		}
		return enc(m.Encode())
	},
	"channel_ready": func(b []byte, _ Shape, l bool) ([]byte, error) {
		m, err := decodeChannelReadyTlvs(b, l)
		if err != nil {
			return nil, err
		}
		return enc(m.Encode())
	},
	"revoke_and_ack": func(b []byte, _ Shape, l bool) ([]byte, error) {
		m, err := decodeRevokeAndAckTlvs(b, l)
		if err != nil {
			return nil, err
		}
		return m.Encode()
	},
	"channel_reestablish": func(b []byte, _ Shape, l bool) ([]byte, error) {
		m, err := decodeChannelReestablishTlvs(b, l)
		if err != nil {
			return nil, err
		}
		return m.Encode()
	},
	"shutdown": func(b []byte, _ Shape, l bool) ([]byte, error) {
		m, err := decodeShutdownTlvs(b, l)
		if err != nil {
			return nil, err
		}
		return enc(m.Encode())
	},
	"closing_complete": func(b []byte, _ Shape, l bool) ([]byte, error) {
		m, err := decodeClosingCompleteTlvs(b, l)
		if err != nil {
			return nil, err
		}
		return enc(m.Encode())
	},
	"closing_sig": func(b []byte, _ Shape, l bool) ([]byte, error) {
		m, err := decodeClosingSigTlvs(b, l)
		if err != nil {
			return nil, err
		}
		return enc(m.Encode())
	},
	"commitment_signed": func(b []byte, s Shape, l bool) ([]byte, error) {
		m, err := decodeCommitmentSignedTlvs(b, s, l)
		if err != nil {
			return nil, err
		}
		return m.Encode(s)
	},
}

// loadWireVectors reads the vector file.
func loadWireVectors(t *testing.T) wireVectors {
	t.Helper()

	raw, err := os.ReadFile(wireVectorsPath)
	require.NoError(t, err)

	var v wireVectors
	require.NoError(t, json.Unmarshal(raw, &v))
	require.NotEmpty(t, v.Tlvs)
	require.NotEmpty(t, v.CommitmentSigned)

	return v
}

// TestWireVectors checks every TLV-set vector: the Go decoders accept
// exactly the inputs the Lean decoders accept, strict and lenient, and what
// they accept encodes back to the bytes Lean's encoder gives.
func TestWireVectors(t *testing.T) {
	v := loadWireVectors(t)

	seen := make(map[string]int)
	var lenientOnly, rejected int
	for _, vec := range v.Tlvs {
		if vec.Lenient && !vec.Strict {
			lenientOnly++
		}
		if !vec.Lenient {
			rejected++
		}
		c, ok := codecs[vec.Message]
		require.True(t, ok, "unknown message %q", vec.Message)
		seen[vec.Message]++

		input, err := hex.DecodeString(vec.Input)
		require.NoError(t, err)
		shape := parseShape(t, vec.Shape)

		got, err := c(input, shape, false)
		require.Equal(t, vec.Strict, err == nil,
			"%s %s: strict decoder: %v", vec.Message, vec.Name, err)
		if err == nil {
			require.True(t, bytes.Equal(input, got),
				"%s %s: strict re-encoding differs", vec.Message,
				vec.Name)
		}

		got, err = c(input, shape, true)
		require.Equal(t, vec.Lenient, err == nil,
			"%s %s: lenient decoder: %v", vec.Message, vec.Name, err)
		if err == nil {
			want := input
			if vec.LenientEncoding != "" {
				want, err = hex.DecodeString(vec.LenientEncoding)
				require.NoError(t, err)
			}
			require.True(t, bytes.Equal(want, got),
				"%s %s: lenient re-encoding differs", vec.Message,
				vec.Name)
		}
	}

	// Every message the Lean package covers has vectors, and the file
	// holds inputs only the lenient decoder accepts and inputs both
	// refuse.
	require.Len(t, seen, len(codecs))
	require.NotZero(t, lenientOnly)
	require.NotZero(t, rejected)
}

// TestCommitmentSignedVectors checks the whole-message vectors of
// commitment_signed.
func TestCommitmentSignedVectors(t *testing.T) {
	v := loadWireVectors(t)

	for _, vec := range v.CommitmentSigned {
		input, err := hex.DecodeString(vec.Input)
		require.NoError(t, err)
		shape := parseShape(t, vec.Shape)

		m, err := DecodeCommitmentSigned(input, shape)
		require.Equal(t, vec.Strict, err == nil, "%s: %v", vec.Name, err)
		if err != nil {
			continue
		}

		got, err := m.Encode(shape)
		require.NoError(t, err)
		require.True(t, bytes.Equal(input, got), "%s: re-encoding", vec.Name)
	}
}
