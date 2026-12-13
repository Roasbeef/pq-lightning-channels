import PqChain.Wire.Sizes
/-!
  # Examples: one `commitment_signed`, and one rejection for each rule

  Each `#guard` below is evaluated when the module builds, so a failing
  example fails `lake build`. The first group encodes a small
  `commitment_signed` and decodes it back. The rest each feed a decoder an
  input that breaks one rule and check that it is rejected. The README
  records, for each rejection, which check it depends on and what happened
  when that check was removed.
-/

namespace PqChain.Wire.Tests

open BtcLean BtcLean.Serialize PqChain.Wire

/-- `n` copies of a byte, as `Bytes n`. -/
def fill (n : Nat) (b : UInt8) : Bytes n := ⟨List.replicate n b, List.length_replicate⟩

/-- A record of type `t` whose value is `n` zero bytes. -/
def raw (t : UInt64) (n : Nat) (h : n < 2 ^ 64) : TlvRecord :=
  ⟨t, ⟨List.replicate n 0, by rw [List.length_replicate]; exact h⟩⟩

/-- A SHRINCS signature of `n` copies of a byte, if `n` is a valid length. -/
def sig? (n : Nat) (b : UInt8) : Option ShrincsSig :=
  if h : ShrincsSig.ValidLen n then
    some ⟨List.replicate n b, by rw [List.length_replicate]; exact h⟩
  else none

/-- A 644-byte SHRINCS signature, the spec's size for an HTLC signature. -/
def htlcSig : ShrincsSig := ⟨List.replicate 644 0x5a, by
  rw [List.length_replicate]; unfold ShrincsSig.ValidLen; decide⟩

/-- An 854-byte SHRINCS signature, the spec's size for a commitment signature. -/
def commitSig : ShrincsSig := ⟨List.replicate 854 0x6b, by
  rw [List.length_replicate]; unfold ShrincsSig.ValidLen; decide⟩

/-- A commitment with two outputs: an HTLC, and a PTLC the sender offered. -/
def shape : Shape := ⟨[.plain, .pre], by decide⟩

/-- A partial signature with its nonce. -/
def psig (b : UInt8) : PartialSigWithNonce := ⟨fill 66 b, fill 134 (b + 1)⟩

/-- A pre-signature. -/
def pre (b : UInt8) : PreSig := ⟨fill 67 b, fill 66 (b + 1)⟩

/-- The P-521 HTLC signatures for `shape`: a plain signature, then a
pre-signature. -/
def htlcSigs (b : UInt8) : Sigs shape := (fill 132 b, (pre (b + 2), ()))

/-- A small `commitment_signed`: one HTLC, one PTLC the sender offered, and
that PTLC's two claim pre-signatures. -/
def example1 : CommitmentSigned shape where
  channelId := fill 32 0x11
  signature := fill 64 0
  tlvs := {
    partialSig := ⟨psig 0x20⟩
    pqCommitmentSig := ⟨commitSig⟩
    pqHtlcKey := ⟨fill 48 0x30⟩
    p521HtlcSigs := ⟨htlcSigs 0x40⟩
    pqHtlcSigs := ⟨⟨[htlcSig, htlcSig], by decide⟩⟩
    hybridPartialSig := ⟨psig 0x50⟩
    hybridP521HtlcSigs := ⟨htlcSigs 0x60⟩
    claimSigs := ⟨⟨[pre 0x70], by decide⟩⟩
    hybridClaimSigs := ⟨⟨[pre 0x80], by decide⟩⟩ }

/-- The bytes of the example. -/
def bytes1 : List UInt8 := WholeCodec.encode example1

/-! ## Encoding and decoding -/

-- The example decodes back to itself.
#guard WholeCodec.decode (α := CommitmentSigned shape) bytes1 == some example1

-- It starts with the type, 132, as a big-endian `u16`.
#guard bytes1.take 2 == [0x00, 0x84]

-- Its size is the one `csLen` gives: one 132-byte entry, one 133-byte entry,
-- one claim pre-signature in each claim list.
#guard bytes1.length == CommitmentSigned.csLen 854 644 1 1 1

-- That size, from the arithmetic: 100 bytes of fixed fields, then the
-- records of types 2, 50, 52, 54, 56, 58, 64, 70 and 72.
#guard bytes1.length ==
  100 + 202 + (1 + 3 + 854) + 50 + (1 + 3 + 265) + (1 + 3 + 2 * 646) + 202 + (1 + 3 + 265) +
    (1 + 1 + 133) + (1 + 1 + 133)

-- Without the claim lists the message is 270 bytes shorter: both records
-- are left out.
#guard (WholeCodec.encode { example1 with
    tlvs := { example1.tlvs with
      claimSigs := ⟨⟨[], by decide⟩⟩, hybridClaimSigs := ⟨⟨[], by decide⟩⟩ } }).length + 270 ==
  bytes1.length

/-! ## BigSize -/

-- The shortest forms are accepted.
#guard BigSize.decode [0xfc] == some (0xfc, [])
#guard BigSize.decode [0xfd, 0x00, 0xfd] == some (0xfd, [])
#guard BigSize.decode [0xfe, 0x00, 0x01, 0x00, 0x00] == some (0x10000, [])

-- A value that fits a shorter form is rejected in a longer one.
#guard BigSize.decode [0xfd, 0x00, 0xfc] == none
#guard BigSize.decode [0xfe, 0x00, 0x00, 0xff, 0xff] == none
#guard BigSize.decode [0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] == none

-- The same inside a stream: type 2 written as `fd 00 02` is rejected, while
-- the same record with its type in one byte is accepted.
#guard (WholeCodec.decode (α := TlvStream) [0xfd, 0x00, 0x02, 0x01, 0xaa]).isNone
#guard (WholeCodec.decode (α := TlvStream) [0x02, 0x01, 0xaa]).isSome

-- A non-minimal length is rejected too.
#guard (WholeCodec.decode (α := TlvStream) [0x02, 0xfd, 0x00, 0x01, 0xaa]).isNone

/-! ## Order of types -/

-- Types 2 then 4 are accepted; 4 then 2 are not, and neither is 2 twice.
#guard (WholeCodec.decode (α := TlvStream) [0x02, 0x00, 0x04, 0x00]).isSome
#guard (WholeCodec.decode (α := TlvStream) [0x04, 0x00, 0x02, 0x00]).isNone
#guard (WholeCodec.decode (α := TlvStream) [0x02, 0x00, 0x02, 0x00]).isNone

/-- The records of a `funding_created`. -/
def fundingCreated : FundingCreatedTlvs := ⟨⟨psig 1⟩, ⟨commitSig⟩, ⟨psig 3⟩⟩

/-- Its records, encoded one by one. -/
def fcRecords : List (List UInt8) :=
  (FundingCreatedTlvs.records fundingCreated).map Codec.encode

-- In order, the records decode as a `funding_created`.
#guard WholeCodec.decode (α := FundingCreatedTlvs) fcRecords.flatten == some fundingCreated

-- Out of order, they do not.
#guard WholeCodec.decode (α := FundingCreatedTlvs) (fcRecords.reverse.flatten) == none

/-! ## Short and wrong-length values -/

-- A record whose length runs past the end of the input is rejected.
#guard (WholeCodec.decode (α := TlvStream) [0x02, 0x03, 0xaa, 0xbb]).isNone

-- A `partial_signature_with_nonce` of 199 bytes is rejected, and so is one of
-- 201; 200 is accepted.
#guard (Codec.decode (α := PartialSignatureWithNonce)
  (Codec.encode (raw 2 199 (by decide)))).isNone
#guard (Codec.decode (α := PartialSignatureWithNonce)
  (Codec.encode (raw 2 201 (by decide)))).isNone
#guard (Codec.decode (α := PartialSignatureWithNonce)
  (Codec.encode (raw 2 200 (by decide)))).isSome

-- In a whole message: a `funding_created` whose type 2 value is one byte
-- short is rejected.
#guard WholeCodec.decode (α := FundingCreatedTlvs)
  (Codec.encode (raw 2 199 (by decide)) ++
    (fcRecords.drop 1).flatten) == none

-- A SHRINCS signature of 547, 4,620 or 5,776 bytes is rejected; 548, 4,619
-- and 5,777 are accepted.
#guard (sig? 547 0).isNone && (sig? 4620 0).isNone && (sig? 5776 0).isNone
#guard (sig? 548 0).isSome && (sig? 4619 0).isSome && (sig? 5777 0).isSome
#guard (WholeCodec.decode (α := ShrincsSig) (List.replicate 547 0)).isNone
#guard (WholeCodec.decode (α := ShrincsSig) (List.replicate 548 0)).isSome

-- In a list, a SHRINCS signature whose `u16` length is 547 is rejected.
#guard (Codec.decode (α := ShrincsSig) ([0x02, 0x23] ++ List.replicate 547 0)).isNone
#guard (Codec.decode (α := ShrincsSig) ([0x02, 0x24] ++ List.replicate 548 0)).isSome

-- The P-521 HTLC list of `shape` is 265 bytes: 264 or 266 is rejected.
#guard (WholeCodec.decode (α := Sigs shape) (List.replicate 265 0)).isSome
#guard (WholeCodec.decode (α := Sigs shape) (List.replicate 264 0)).isNone
#guard (WholeCodec.decode (α := Sigs shape) (List.replicate 266 0)).isNone

/-! ## Required, unknown and empty fields -/

-- A `funding_created` without its type 50 record is rejected.
#guard WholeCodec.decode (α := FundingCreatedTlvs)
  ((fcRecords.take 1) ++ (fcRecords.drop 2)).flatten == none

/-- The `funding_created` records with an extra record of type `t` at the
end. -/
def withExtra (t : UInt8) : List UInt8 := fcRecords.flatten ++ [t, 0x01, 0xee]

-- An unknown odd type, 59: the strict decoder rejects it, the lenient
-- decoder drops it.
#guard WholeCodec.decode (α := FundingCreatedTlvs) (withExtra 59) == none
#guard FundingCreatedTlvs.schema.decodeLenient (withExtra 59) == some fundingCreated

-- An unknown even type, 60 here: both reject it.
#guard WholeCodec.decode (α := FundingCreatedTlvs) (withExtra 60) == none
#guard FundingCreatedTlvs.schema.decodeLenient (withExtra 60) == none

-- A claim list that is present and empty is rejected: an empty list is
-- left out.
#guard WholeCodec.decode (α := CommitmentSigned shape)
  (bytes1 ++ [0x4a, 0x00]) == none

/-! ## `channel_reestablish` and `turn_unfinished` -/

/-- A `channel_reestablish` with empty nonce lists and the flag set or not. -/
def reest (flag : Bool) : ChannelReestablishTlvs :=
  ⟨⟨⟨[], by decide⟩⟩, ⟨⟨[], by decide⟩⟩, if flag then some ⟨()⟩ else none⟩

-- Both round-trip, and the flag is the two bytes `4a 00` at the end.
#guard WholeCodec.decode (α := ChannelReestablishTlvs) (WholeCodec.encode (reest true)) ==
  some (reest true)
#guard WholeCodec.decode (α := ChannelReestablishTlvs) (WholeCodec.encode (reest false)) ==
  some (reest false)
#guard WholeCodec.encode (reest true) == WholeCodec.encode (reest false) ++ [0x4a, 0x00]

-- A `turn_unfinished` with a value is rejected, as a field and in the
-- message.
#guard (Codec.decode (α := TurnUnfinished) [0x4a, 0x01, 0x00]).isNone
#guard (Codec.decode (α := TurnUnfinished) [0x4a, 0x00]).isSome
#guard WholeCodec.decode (α := ChannelReestablishTlvs)
  (WholeCodec.encode (reest false) ++ [0x4a, 0x01, 0x00]) == none

/-! ## The closing messages -/

/-- A `shutdown` with its two closee nonces. -/
def shutdown : ShutdownTlvs := ⟨⟨fill 134 0x08⟩, ⟨fill 134 0x30⟩⟩

-- It round-trips and is 2 * (1 + 1 + 134) bytes.
#guard WholeCodec.decode (α := ShutdownTlvs) (WholeCodec.encode shutdown) == some shutdown
#guard (WholeCodec.encode shutdown).length == 272

-- A `shutdown` without its hybrid nonce is rejected.
#guard WholeCodec.decode (α := ShutdownTlvs)
  (Codec.encode shutdown.shutdownNonce.toRecord) == none

/-- A `closing_complete` that signs the transaction with both outputs: the
ECC-leaf partial signature with its nonce, and the hybrid set with an 854-byte
SHRINCS signature. -/
def closingComplete : ClosingCompleteTlvs where
  closerNoClosee := none
  noCloserClosee := none
  closerAndClosee := some ⟨psig 0x07⟩
  hybridCloserNoClosee := none
  hybridNoCloserClosee := none
  hybridCloserAndClosee := some ⟨(psig 0x2f, commitSig)⟩

-- It round-trips. Its records are 202 bytes for type 7 and, for type 47, a
-- type byte, a three-byte length and 200 + 854 bytes of value.
#guard WholeCodec.decode (α := ClosingCompleteTlvs) (WholeCodec.encode closingComplete) ==
  some closingComplete
#guard (WholeCodec.encode closingComplete).length == 202 + (1 + 3 + 1054)

-- A hybrid set whose SHRINCS signature is 547 bytes is rejected.
#guard (Codec.decode (α := HybridCloserSigField 47)
  (Codec.encode (raw 47 (200 + 547) (by decide)))).isNone
#guard (Codec.decode (α := HybridCloserSigField 47)
  (Codec.encode (raw 47 (200 + 548) (by decide)))).isSome

/-- The `closing_sig` that answers it, with the closee's two next nonces. -/
def closingSig : ClosingSigTlvs where
  closerNoClosee := none
  noCloserClosee := none
  closerAndClosee := some ⟨fill 66 0x07⟩
  nextCloseeNonce := ⟨fill 134 0x16⟩
  hybridCloserNoClosee := none
  hybridNoCloserClosee := none
  hybridCloserAndClosee := some ⟨(fill 66 0x2f, commitSig)⟩
  nextCloseeHybridNonce := ⟨fill 134 0x3e⟩

-- It round-trips. Its records are 68 bytes for type 7, 136 for each nonce
-- and, for type 47, four bytes and 66 + 854 bytes of value.
#guard WholeCodec.decode (α := ClosingSigTlvs) (WholeCodec.encode closingSig) ==
  some closingSig
#guard (WholeCodec.encode closingSig).length == 68 + 136 + (1 + 3 + 920) + 136

-- A `closing_sig` without `next_closee_hybrid_nonce` is rejected.
#guard WholeCodec.decode (α := ClosingSigTlvs)
  ((WholeCodec.encode closingSig).take (68 + 136 + 924)) == none

-- Type 6 in `closing_complete` is a 200-byte value: a 66-byte one, which
-- `closing_sig` carries under the same number, is rejected there.
#guard WholeCodec.decode (α := ClosingCompleteTlvs)
  (Codec.encode (raw 6 66 (by decide))) == none
#guard (WholeCodec.decode (α := ClosingCompleteTlvs)
  (Codec.encode (raw 6 200 (by decide)))).isSome

/-! ## The fixed fields of `commitment_signed` -/

-- A `num_htlcs` other than 0 is rejected.
#guard WholeCodec.decode (α := CommitmentSigned shape)
  (bytes1.take 98 ++ [0x00, 0x01] ++ bytes1.drop 100) == none

-- A message type other than 132 is rejected.
#guard WholeCodec.decode (α := CommitmentSigned shape)
  ([0x00, 0x85] ++ bytes1.drop 2) == none

-- Any 64 bytes of `signature` are accepted and kept, since the receiver
-- ignores the field.
#guard (WholeCodec.decode (α := CommitmentSigned shape)
  (bytes1.take 34 ++ List.replicate 64 0xff ++ bytes1.drop 98)).map (·.signature) ==
  some (fill 64 0xff)

end PqChain.Wire.Tests
