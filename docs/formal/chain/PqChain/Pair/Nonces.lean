import PqChain.Pair.Wired
import PqChain.Ecc.MuSig

/-!
  # The MuSig2 nonce exchange between the two nodes

  `PqChain.Ecc.MuSig` states one node's side of the nonce flow over
  libp521's session functions. This module runs both nodes' sides for one
  funding leaf of one commitment, with every value that crosses the wire
  encoded and decoded by the codecs of `PqChain.Wire`:

  1. The owner of commitment `k`, the node whose commitment is signed,
     announces its verification nonce for `k` and the leaf (rule KY13): the
     public pair of libp521's `start` with no message and the seed the
     parameter `NonceSeed` derives, sent as the one entry of
     `next_local_nonces` (in `channel_ready` for commitment 1, in
     `revoke_and_ack` for later ones, and again in `channel_reestablish`).
  2. The signer decodes it, starts a signing nonce bound to the message
     (`signingState`), makes its partial signature through `attempt` over
     the two public pairs in roster order, and sends the signature with its
     public pair as `partial_signature_with_nonce` (in `commitment_signed`).
  3. The owner decodes that, makes its own partial signature through
     `attempt` with the state of its verification nonce, over the pairs in
     the same order, and combines the two with `combine`.

  Proved: `same_pairs`, both nodes sign over the same list of public
  pairs, which is what libp521's `share` needs of two parties; and
  `exchange_verifies`, that a signature the exchange returns verifies
  under the aggregate key. The second holds by libp521's `combine`, which
  returns a signature only after checking it (`combine_verifies`); that
  the exchange returns a signature at all is shown only by the `#guard`
  of `PqChain.Pair.Tests` with libp521 keys. The announcement depends only on the owner's secret, `k`
  and the leaf, so a node announces the same nonce again after a
  reconnection (`announce_stable`, which is
  `PqChain.Ecc.verification_pair_stable` here).

  The nonce seed derivation stays the parameter `NonceSeed` of
  `PqChain.Ecc.MuSig`, and its property `NonceSeed.Separates` is used
  nowhere here: it matters for KY12 across sessions, which
  `PqChain.Ecc.MuSig.seeds_differ` and `runSign_once` state for one node.
  Nothing here says who can produce a signature under the aggregate key.
-/

namespace PqChain.Pair

open PqChain.Ecc PqChain.Wire _root_.P521 P521.Spec BtcLean BtcLean.Serialize

/-- One node's funding key: its secret key and the secret its verification
nonces are derived from. -/
structure FundingSigner where
  /-- The secret key of `funding_pubkey`. -/
  d : Nat
  /-- The secret the verification nonces' seeds are derived from. -/
  secret : List UInt8

/-- Two values in roster order, by the two nodes' positions. -/
def inOrder (i j : Nat) (a b : P521.Bytes) : List P521.Bytes := if i < j then [a, b] else [b, a]

/-- A libp521 byte string as a fixed-width wire field, if it has the width. -/
def toField? (n : Nat) (p : P521.Bytes) : Option (Bytes n) := Bytes.ofListExact? p.toList

/-- A fixed-width wire field as a libp521 byte string. -/
def ofField {n : Nat} (b : Bytes n) : P521.Bytes := b.1.toArray

theorem ofField_toField {n : Nat} {p : P521.Bytes} {b : Bytes n} (h : toField? n p = some b) :
    ofField b = p := by
  rw [toField?, Bytes.ofListExact?_eq_some_iff] at h
  simp [ofField, h.2]

/-- The setting of one signature: the parameter, the roster, the two
nodes' positions and keys, the commitment, the leaf and the funding
transaction id. -/
structure Session where
  /-- KY13's seed derivation, the parameter of `PqChain.Ecc.MuSig`. -/
  N : NonceSeed
  /-- The aggregate of the two funding keys. -/
  g : Roster
  /-- The owner's position in the roster. -/
  iO : Nat
  /-- The signer's position in the roster. -/
  iS : Nat
  /-- The owner's key. -/
  owner : FundingSigner
  /-- The signer's key. -/
  signer : FundingSigner
  /-- The commitment number. -/
  k : Nat
  /-- The funding leaf. -/
  leaf : FundingLeaf
  /-- The funding transaction id, which `next_local_nonces` names. -/
  txid : Hash32

namespace Session

variable (S : Session)

/-- The owner's verification nonce state for the commitment and leaf. -/
def ownerState : Option Secrets :=
  verificationState S.N S.g S.iO S.owner.d S.owner.secret S.k S.leaf

/-- **Step 1, the owner**: the bytes of `next_local_nonces` with its
verification pair. -/
def announce : Option (List UInt8) := do
  let st ← S.ownerState
  let n ← toField? 134 st.pair
  let l : BList FundingNonce := ⟨[⟨S.txid, n⟩], by simp⟩
  pure (WholeCodec.encode l)

/-- The verification pair the signer reads from `next_local_nonces`. -/
def readAnnounce (bs : List UInt8) : Option P521.Bytes := do
  let l ← WholeCodec.decode (α := BList FundingNonce) bs
  match l.1 with
  | [e] => if e.fundingTxid = S.txid then some (ofField e.nonce) else none
  | _ => none

/-- **Step 2, the signer**, on the owner's bytes and the message: the
bytes of `partial_signature_with_nonce`, and the pairs it signed over. -/
def answer (m fresh : P521.Bytes) (bs : List UInt8) :
    Option (List UInt8 × List P521.Bytes) := do
  let vp ← S.readAnnounce bs
  let st ← signingState S.g S.iS S.signer.d m fresh
  let pairs := inOrder S.iO S.iS vp st.pair
  let z ← (attempt shake (some st) S.signer.d m pairs).2
  let zw ← toField? 66 z
  let pw ← toField? 134 st.pair
  pure (WholeCodec.encode (α := PartialSigWithNonce) ⟨zw, pw⟩, pairs)

/-- **Step 3, the owner**, on the signer's bytes: the pairs it signs over
and the combined signature. -/
def finish (m : P521.Bytes) (bs : List UInt8) : Option (List P521.Bytes × P521.Bytes) := do
  let ps ← WholeCodec.decode (α := PartialSigWithNonce) bs
  let st ← S.ownerState
  let pairs := inOrder S.iO S.iS st.pair (ofField ps.nonce)
  let z ← (attempt shake (some st) S.owner.d m pairs).2
  let sig ← combine shake S.g m pairs (inOrder S.iO S.iS z (ofField ps.sig))
  pure (pairs, sig)

/-- **The exchange**: the three steps, with the bytes of each passed to the
other node. -/
def exchange (m fresh : P521.Bytes) : Option P521.Bytes := do
  let a ← S.announce
  let (b, _) ← S.answer m fresh a
  let (_, sig) ← S.finish m b
  pure sig

/-- The signer reads the owner's verification pair from the owner's
bytes. -/
theorem readAnnounce_announce {a : List UInt8} (h : S.announce = some a) :
    ∃ st, S.ownerState = some st ∧ S.readAnnounce a = some st.pair := by
  simp only [announce, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨st, hst, n, hn, rfl⟩ := h
  refine ⟨st, hst, ?_⟩
  simp [readAnnounce, WholeCodec.decode_encode, ofField_toField hn]

/-- **Both nodes sign over the same public pairs.** -/
theorem same_pairs {m fresh : P521.Bytes} {a b : List UInt8} {ps ps' : List P521.Bytes}
    {sig : P521.Bytes} (ha : S.announce = some a) (hb : S.answer m fresh a = some (b, ps))
    (hf : S.finish m b = some (ps', sig)) : ps' = ps := by
  obtain ⟨st, hst, hread⟩ := S.readAnnounce_announce ha
  simp only [answer, hread, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨stS, -, z, -, zw, hzw, pw, hpw, rfl, rfl⟩ := hb
  simp only [finish, WholeCodec.decode_encode, hst, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, -, -, -, rfl, -⟩ := hf
  rw [ofField_toField hpw]

/-- **A signature the owner combines verifies under the aggregate key.** -/
theorem finish_verifies {m : P521.Bytes} {b : List UInt8} {ps : List P521.Bytes}
    {sig : P521.Bytes} (h : S.finish m b = some (ps, sig)) :
    verify S.g.pk.toList m.toList sig.toList = true := by
  simp only [finish, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, -, sig', hc, -, rfl⟩ := h
  exact combine_verifies hc

/-- **The exchange's signature verifies under the aggregate key.** -/
theorem exchange_verifies {m fresh sig : P521.Bytes} (h : S.exchange m fresh = some sig) :
    verify S.g.pk.toList m.toList sig.toList = true := by
  simp only [exchange, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, -, ⟨b, ps⟩, -, ⟨ps', sig'⟩, hf, rfl⟩ := h
  exact S.finish_verifies hf

/-- **The announcement does not change**: it is a function of the owner's
secret, the commitment number and the leaf, so the owner sends the same
nonce for commitment `k` after a reconnection (rules MC8 and ME1). -/
theorem announce_stable (S' : Session) (hN : S'.N = S.N) (hg : S'.g = S.g) (hi : S'.iO = S.iO)
    (ho : S'.owner = S.owner) (hk : S'.k = S.k) (hl : S'.leaf = S.leaf) (ht : S'.txid = S.txid) :
    S'.announce = S.announce := by
  simp only [announce, ownerState, hN, hg, hi, ho, hk, hl, ht]

end Session

end PqChain.Pair
