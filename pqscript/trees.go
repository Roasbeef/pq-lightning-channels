package pqscript

// This file holds every output tree of the channel, one constructor for each
// merkleroot block of PqChain.Script.Trees, and the key bundles of
// PqChain.Script.Keys they are applied to. Leaf names are the blocks' branch
// names: the two blocks btclean defines (toLocal, offeredHtlc) drop
// the prefix the spec gives a leaf, so their delay_ecc is the spec's
// to_local_delay_ecc and their revoke_ecc is to_local_revoke_ecc or
// htlc_revoke_ecc.

// P521Key is a P-521 key in a script: the 66-byte x coordinate.
type P521Key = [P521KeySize]byte

// ShrincsKey is a SHRINCS public key.
type ShrincsKey = [ShrincsKeySize]byte

// FundingKeys are the keys of the funding tree (rules FO1 and FO2).
type FundingKeys struct {
	// PAgg is P_agg, the MuSig2 aggregate of the two funding_pubkeys
	// (FO1). Nothing here knows it is an aggregate.
	PAgg P521Key

	// PQ1 is pq_funding_1, the lesser of the two pq_funding_keys (FO2).
	PQ1 ShrincsKey

	// PQ2 is pq_funding_2, the greater of the two pq_funding_keys.
	PQ2 ShrincsKey
}

// Tree returns the funding output's tree (document 3, section 3, FO3 to
// FO5): funding_ecc, `sig pAgg`, and funding_hybrid, `sigByHash pAgg, sig pq1,
// sig pq2`. The hybrid leaf holds only the SHA-256 of P_agg, so that revealing
// the leaf, as a gossip announcement does, does not publish the key.
func (f FundingKeys) Tree() Tree {
	return Tree{Leaves: []Leaf{
		{Name: "funding_ecc", Kind: KindECC, Reqs: []Req{
			sig(f.PAgg[:]),
		}},
		{Name: "funding_hybrid", Kind: KindPQC, Reqs: []Req{
			sigByHash(f.PAgg[:]), sig(f.PQ1[:]), sig(f.PQ2[:]),
		}},
	}}
}

// PaymentKeys are the keys of a to_remote tree: one P-521 key and one
// SHRINCS key. The output of a PTLC-claim transaction (document 4, PT12) and
// a wallet output in the size tables have this tree too.
type PaymentKeys struct {
	// Key is the P-521 key.
	Key P521Key

	// PQKey is the SHRINCS key.
	PQKey ShrincsKey
}

// Tree returns the to_remote tree (document 3, section 4.2, CT7).
func (p PaymentKeys) Tree() Tree {
	return Tree{Leaves: []Leaf{
		{Name: "to_remote_ecc", Kind: KindECC, Reqs: []Req{
			sig(p.Key[:]),
		}},
		{Name: "to_remote_hybrid", Kind: KindPQC, Reqs: []Req{
			sig(p.Key[:]), sig(p.PQKey[:]),
		}},
	}}
}

// CommitKeys are the keys and parameters of the trees of one commitment,
// named from the side of the commitment's owner as document 3 names them:
// local is the owner and remote is the node that signs the commitment. How
// each key is derived (rules KY1 to KY11) is not here: a tree takes its keys
// as given.
type CommitKeys struct {
	// LocalDelayed is local_delayedpubkey (KY1).
	LocalDelayed P521Key

	// Revocation is revocation_pubkey (KY1).
	Revocation P521Key

	// RemotePayment is remotepubkey, the remote node's
	// payment_basepoint (KY1).
	RemotePayment P521Key

	// LocalHtlc is local_htlcpubkey (KY1).
	LocalHtlc P521Key

	// RemoteHtlc is remote_htlcpubkey (KY1).
	RemoteHtlc P521Key

	// LocalPqDelayed is the owner's pq_delayed_key (KY3).
	LocalPqDelayed ShrincsKey

	// RemotePqRevocation is the remote node's pq_revocation_key (KY6).
	RemotePqRevocation ShrincsKey

	// RemotePqPayment is the remote node's pq_payment_key (KY11).
	RemotePqPayment ShrincsKey

	// LocalPqHtlc is the owner's per-commitment pq_htlc_key (KY10).
	LocalPqHtlc ShrincsKey

	// RemotePqHtlc is the signer's per-commitment pq_htlc_key (KY8).
	RemotePqHtlc ShrincsKey

	// PerCommitmentHash is per_commitment_hash (KY6).
	PerCommitmentHash [32]byte

	// ToSelfDelay is to_self_delay.
	ToSelfDelay LockValue
}

// ToLocal returns the to_local tree (document 3, section 4.1, CT6), which is
// also the tree of a second-level output (section 5, HT5).
func (k CommitKeys) ToLocal() Tree {
	return Tree{Leaves: []Leaf{
		{Name: "delay_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.LocalDelayed[:]), older(k.ToSelfDelay),
		}},
		{Name: "revoke_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.Revocation[:]),
		}},
		{Name: "delay_hybrid", Kind: KindPQC, Reqs: []Req{
			sig(k.LocalDelayed[:]), sig(k.LocalPqDelayed[:]),
			older(k.ToSelfDelay),
		}},
		k.revokeHybrid("revoke_hybrid"),
	}}
}

// SecondLevel returns the tree of a second-level output (HT5): the to_local
// tree over the same keys.
func (k CommitKeys) SecondLevel() Tree {
	return k.ToLocal()
}

// ToRemote returns the keys of the commitment's to_remote tree (section
// 4.2): the remote node's payment key and SHRINCS payment key.
func (k CommitKeys) ToRemote() PaymentKeys {
	return PaymentKeys{Key: k.RemotePayment, PQKey: k.RemotePqPayment}
}

// revokeEcc is the revocation leaf of an ECC half: `sig revocation`.
func (k CommitKeys) revokeEcc(name string) Leaf {
	return Leaf{Name: name, Kind: KindECC, Reqs: []Req{
		sig(k.Revocation[:]),
	}}
}

// revokeHybrid is the revocation leaf of a hybrid half: `sig revocation,
// sha256Unsized revHash, sig remotePqRevocation`.
func (k CommitKeys) revokeHybrid(name string) Leaf {
	return Leaf{Name: name, Kind: KindPQC, Reqs: []Req{
		sig(k.Revocation[:]), hashUnsized(k.PerCommitmentHash),
		sig(k.RemotePqRevocation[:]),
	}}
}

// OfferedHtlc returns the offered HTLC tree (document 3, section 4.4, HT1)
// for a payment hash.
func (k CommitKeys) OfferedHtlc(paymentHash [32]byte) Tree {
	return Tree{Leaves: []Leaf{
		k.revokeEcc("revoke_ecc"),
		{Name: "timeout_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.LocalHtlc[:]), sig(k.RemoteHtlc[:]),
		}},
		{Name: "success_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.RemoteHtlc[:]), hash(paymentHash),
		}},
		k.revokeHybrid("revoke_hybrid"),
		{Name: "timeout_hybrid", Kind: KindPQC, Reqs: []Req{
			sig(k.LocalHtlc[:]), sig(k.LocalPqHtlc[:]),
			sig(k.RemoteHtlc[:]), sig(k.RemotePqHtlc[:]),
		}},
		{Name: "success_hybrid", Kind: KindPQC, Reqs: []Req{
			sig(k.RemoteHtlc[:]), sig(k.RemotePqPayment[:]),
			hash(paymentHash),
		}},
	}}
}

// ReceivedHtlc returns the received HTLC tree (document 3, section 4.5, HT2)
// for a payment hash and cltv_expiry. The timeout leaves are the remote
// node's after cltv_expiry, and the success leaves check the preimage first
// and then both HTLC keys.
func (k CommitKeys) ReceivedHtlc(paymentHash [32]byte,
	cltvExpiry LockValue) Tree {

	return Tree{Leaves: []Leaf{
		k.revokeEcc("htlc_revoke_ecc"),
		{Name: "received_timeout_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.RemoteHtlc[:]), after(cltvExpiry),
		}},
		{Name: "received_success_ecc", Kind: KindECC, Reqs: []Req{
			hash(paymentHash), sig(k.LocalHtlc[:]),
			sig(k.RemoteHtlc[:]),
		}},
		k.revokeHybrid("htlc_revoke_hybrid"),
		{Name: "received_timeout_hybrid", Kind: KindPQC, Reqs: []Req{
			sig(k.RemoteHtlc[:]), sig(k.RemotePqPayment[:]),
			after(cltvExpiry),
		}},
		{Name: "received_success_hybrid", Kind: KindPQC, Reqs: []Req{
			hash(paymentHash), sig(k.LocalHtlc[:]),
			sig(k.LocalPqHtlc[:]), sig(k.RemoteHtlc[:]),
			sig(k.RemotePqHtlc[:]),
		}},
	}}
}

// OfferedPtlc returns the offered PTLC tree (document 4, section 5.1, PT7 to
// PT9): the offered HTLC tree with claim leaves in place of the success
// leaves. To the script rule a completed adaptor signature is an ordinary
// P-521 signature (PT4), so no leaf holds the point.
func (k CommitKeys) OfferedPtlc() Tree {
	return Tree{Leaves: []Leaf{
		k.revokeEcc("htlc_revoke_ecc"),
		{Name: "offered_ptlc_timeout_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.LocalHtlc[:]), sig(k.RemoteHtlc[:]),
		}},
		{Name: "offered_ptlc_claim_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.RemoteHtlc[:]), sig(k.LocalHtlc[:]),
		}},
		k.revokeHybrid("htlc_revoke_hybrid"),
		{Name: "offered_ptlc_timeout_hybrid", Kind: KindPQC, Reqs: []Req{
			sig(k.LocalHtlc[:]), sig(k.LocalPqHtlc[:]),
			sig(k.RemoteHtlc[:]), sig(k.RemotePqHtlc[:]),
		}},
		{Name: "offered_ptlc_claim_hybrid", Kind: KindPQC, Reqs: []Req{
			sig(k.RemoteHtlc[:]), sig(k.RemotePqPayment[:]),
			sig(k.LocalHtlc[:]),
		}},
	}}
}

// ReceivedPtlc returns the received PTLC tree (document 4, section 5.2,
// PT10): the received HTLC tree with no hash check in the success leaves.
func (k CommitKeys) ReceivedPtlc(cltvExpiry LockValue) Tree {
	return Tree{Leaves: []Leaf{
		k.revokeEcc("htlc_revoke_ecc"),
		{Name: "received_ptlc_timeout_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.RemoteHtlc[:]), after(cltvExpiry),
		}},
		{Name: "received_ptlc_success_ecc", Kind: KindECC, Reqs: []Req{
			sig(k.LocalHtlc[:]), sig(k.RemoteHtlc[:]),
		}},
		k.revokeHybrid("htlc_revoke_hybrid"),
		{
			Name: "received_ptlc_timeout_hybrid", Kind: KindPQC,
			Reqs: []Req{
				sig(k.RemoteHtlc[:]),
				sig(k.RemotePqPayment[:]), after(cltvExpiry),
			},
		},
		{
			Name: "received_ptlc_success_hybrid", Kind: KindPQC,
			Reqs: []Req{
				sig(k.LocalHtlc[:]), sig(k.LocalPqHtlc[:]),
				sig(k.RemoteHtlc[:]), sig(k.RemotePqHtlc[:]),
			},
		},
	}}
}
