package chanfsm

import "github.com/roasbeef/pq-lightning-channels/ledger"

// This file is the seam between the state machine and real signatures. The
// ledger reduces the two halves of a commitment_signed to the digest that was
// signed and one Verified boolean, so the machine never holds a key or a
// signature. A driver signs as it sends and verifies as it receives, through
// the two interfaces below. They name only a commitment number, a digest and
// signature bytes: the leaf of the stateful pq_funding_key that signs
// commitment n is n (rule C4), so the seam needs no tree, counter or leaf
// index of its own.

// Signer makes the signature a commitment_signed carries for the peer's
// commitment.
type Signer interface {
	// SignCommitment returns the signature over the digest of the peer's
	// commitment number height, made with leaf height of the node's
	// pq_funding_key (and the ECC funding key). The machine asks for a
	// given height only with one digest (property P4), and asks again for
	// the same height and digest only to retransmit (rule C4), so an
	// implementation must return a signature it may release again for the
	// same height and digest.
	SignCommitment(height uint64, digest ledger.Digest) ([]byte, error)
}

// Verifier checks the signature of a commitment_signed received from the
// peer.
type Verifier interface {
	// VerifyCommitment reports whether sig is the peer's valid signature,
	// both halves, over the digest of this node's commitment number
	// height.
	VerifyCommitment(height uint64, digest ledger.Digest, sig []byte) bool
}

// Wire is a message as it crosses the connection. Sig is set only for a
// commitment_signed, whose Verified field is not sent: the receiver sets it
// from its own Verifier. A commitment_signed also carries the digest it
// signs, as in the ledger's model; a real one carries only the signature,
// and the receiver verifies it over the commitment it computes, which comes
// to the same check (rule C7).
type Wire struct {
	// Msg is the message.
	Msg ledger.Message

	// Sig is the signature of a commitment_signed.
	Sig []byte
}

// Seal returns the messages of a Send effect as they go on the wire, with
// each commitment_signed signed by s. A driver calls it when it carries out
// the Send, after every Persist emitted before it has been written, so the
// leaf is used only after the write of rule S2. If s fails, nothing of the
// Send may be sent.
func Seal(s Signer, send Send) ([]Wire, error) {
	wire := make([]Wire, 0, len(send.Msgs))
	for _, msg := range send.Msgs {
		cs, ok := msg.(ledger.CommitmentSigned)
		if !ok {
			wire = append(wire, Wire{Msg: msg})
			continue
		}

		sig, err := s.SignCommitment(cs.Height, cs.Digest)
		if err != nil {
			return nil, err
		}

		cs.Verified = false
		wire = append(wire, Wire{Msg: cs, Sig: sig})
	}

	return wire, nil
}

// Open returns the event for a message received from the wire. For a
// commitment_signed it sets Verified from v; whether the commitment is the
// right one is then the ledger's check.
func Open(v Verifier, w Wire) Event {
	cs, ok := w.Msg.(ledger.CommitmentSigned)
	if !ok {
		return PeerEvent(w.Msg)
	}

	cs.Verified = v.VerifyCommitment(cs.Height, cs.Digest, w.Sig)

	return PeerCommitSig{Msg: cs}
}
