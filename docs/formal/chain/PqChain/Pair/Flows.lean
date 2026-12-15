import PqChain.Pair.Wired

/-!
  # The funding flow and the closing flow on bytes

  The two flows the turn protocol sits between, each run by two nodes that
  pass each other bytes. Every message is a Lightning message: a two-byte
  type, a channel id, and the message's TLV stream, encoded with the codec
  of `PqChain.Wire` for its TLV set. Each node decodes what it receives
  and checks the type and the channel id.

  **Funding** (`docs/spec/02-funding-and-messages.md`, section 5): the
  opener sends `open_channel`, the accepter `accept_channel`, the opener
  `funding_created`, the accepter `funding_signed`, and each node
  `channel_ready`, the opener first. `fund_agrees` proves that the flow
  completes and that each node ends with exactly the TLV sets the other
  sent: the keys and nonces of `open_channel` or `accept_channel`, the
  signatures of commitment 0, and the values for commitment 1. The
  channel the flow opens is the two-node world's `World.init` (rule G1),
  in which no message is in flight.

  **Closing** (section 9): each node sends `shutdown`, then the closer
  sends `closing_complete` and the closee answers with `closing_sig`.
  How a node builds its signatures is a parameter: the closer's
  `closing_complete` from the closee's `shutdown`, the closee's
  `closing_sig` from the closer's `closing_complete`. `close_agrees`
  proves that the flow completes, that each node reads exactly what the
  other sent, and that the closer builds its `closing_complete` from the
  `shutdown` the closee sent, which holds the closee's nonce for the first
  closing transaction (rule CL1). `close_from_rest` starts it from a
  reachable world in which both nodes rest, where P2 gives the two nodes
  the same commitments to close from.

  The types are BOLT 2's (`open_channel` 32 to `channel_ready` 36,
  `shutdown` 38) and PR 1330's (`closing_complete` 40, `closing_sig` 41),
  recalled and not re-read. The channel id stands for BOLT 2's
  `temporary_channel_id` or `channel_id`; the other fixed fields (amounts,
  keys of the base protocol, scripts, the fee) are not modelled. Both flows
  run over a connection that stays up: what BOLT 2 does on a disconnection
  during funding, and the closing flow's fee bumps, are not modelled.
-/

namespace PqChain.Pair

open PqChannels.Ledger PqChain.Wire BtcLean BtcLean.Serialize

/-! ## Messages -/

/-- **A message**: the type, the channel id and the TLV stream. -/
def wireMsg {R : Type} [WholeCodec R] (t : Nat) (cid : Hash32) (r : R) : List UInt8 :=
  Material.typed t (WholeCodec.encode (α := Hash32 × R) (cid, r))

/-- Read a message of type `t` for channel `cid`. -/
def readMsg {R : Type} [WholeCodec R] (t : Nat) (cid : Hash32) (bs : List UInt8) : Option R :=
  match Codec.decode (α := U16) bs with
  | some (u, body) =>
    if u.val.toNat = t then
      (WholeCodec.decode (α := Hash32 × R) body).bind fun (c, r) =>
        if c = cid then some r else none
    else none
  | none => none

/-- **A node reads the message the other sent.** -/
theorem readMsg_wireMsg {R : Type} [WholeCodec R] {t : Nat} (ht : t < 2 ^ 16) (cid : Hash32)
    (r : R) : readMsg t cid (wireMsg t cid r) = some r := by
  have ht' : t < 65536 := ht
  simp [readMsg, wireMsg, Material.decode_typed, WholeCodec.decode_encode, U16.ofNat, ht']

/-! ## Funding -/

/-- What one node sends in the funding flow. -/
structure FundSide where
  /-- `open_channel` or `accept_channel`. -/
  openTlvs : OpenChannelTlvs
  /-- `funding_created` or `funding_signed`. -/
  created : FundingCreatedTlvs
  /-- `channel_ready`. -/
  ready : ChannelReadyTlvs

/-- **The funding flow**: the opener `O` and the accepter `A` pass each
other the bytes of six messages. The result is what each node read from
the other: the opener's, then the accepter's. -/
def fund (O A : FundSide) (tmp cid : Hash32) : Option (FundSide × FundSide) := do
  -- The opener sends `open_channel`.
  let m1 := wireMsg 32 tmp O.openTlvs
  -- The accepter reads it and sends `accept_channel`.
  let o ← readMsg (R := OpenChannelTlvs) 32 tmp m1
  let m2 := wireMsg 33 tmp A.openTlvs
  -- The opener reads it and sends `funding_created`.
  let a ← readMsg (R := OpenChannelTlvs) 33 tmp m2
  let m3 := wireMsg 34 tmp O.created
  -- The accepter reads it and sends `funding_signed`.
  let c ← readMsg (R := FundingCreatedTlvs) 34 tmp m3
  let m4 := wireMsg 35 cid A.created
  -- The opener reads it and sends `channel_ready`.
  let s ← readMsg (R := FundingCreatedTlvs) 35 cid m4
  let m5 := wireMsg 36 cid O.ready
  -- The accepter reads it and sends its own `channel_ready`.
  let r ← readMsg (R := ChannelReadyTlvs) 36 cid m5
  let m6 := wireMsg 36 cid A.ready
  -- The opener reads it.
  let r' ← readMsg (R := ChannelReadyTlvs) 36 cid m6
  pure (⟨a, s, r'⟩, ⟨o, c, r⟩)

/-- **The funding flow completes, and each node reads exactly what the
other sent.** -/
theorem fund_agrees (O A : FundSide) (tmp cid : Hash32) : fund O A tmp cid = some (A, O) := by
  simp [fund, readMsg_wireMsg]

/-- The channel the funding flow opens: the two-node world's new channel,
with the node with the lesser node id as `x` (rule G1). -/
theorem fund_opens : Reach World.init ∧ World.init.toX = [] ∧ World.init.toY = [] :=
  ⟨Reach.init, rfl, rfl⟩

/-! ## Closing -/

/-- What the two nodes send in the closing flow, and how each builds its
signatures from what it read. -/
structure CloseSides where
  /-- The closer's `shutdown`. -/
  closerShutdown : ShutdownTlvs
  /-- The closee's `shutdown`. -/
  closeeShutdown : ShutdownTlvs
  /-- The closer's `closing_complete`, built from the closee's `shutdown`,
  which carries the closee's nonces for the first closing transaction. -/
  complete : ShutdownTlvs → ClosingCompleteTlvs
  /-- The closee's `closing_sig`, built from the closer's
  `closing_complete`. -/
  answer : ClosingCompleteTlvs → ClosingSigTlvs

/-- What each node read in the closing flow. -/
structure CloseViews where
  /-- The closer read the closee's `shutdown`. -/
  closerRead : ShutdownTlvs
  /-- The closee read the closer's `shutdown`. -/
  closeeRead : ShutdownTlvs
  /-- The closee read the closer's `closing_complete`. -/
  complete : ClosingCompleteTlvs
  /-- The closer read the closee's `closing_sig`. -/
  sig : ClosingSigTlvs

/-- **The closing flow**: four messages of bytes. -/
def close (S : CloseSides) (cid : Hash32) : Option CloseViews := do
  -- The closer sends `shutdown`.
  let m1 := wireMsg 38 cid S.closerShutdown
  -- The closee reads it and sends its own.
  let s1 ← readMsg (R := ShutdownTlvs) 38 cid m1
  let m2 := wireMsg 38 cid S.closeeShutdown
  -- The closer reads it and sends `closing_complete` built from it.
  let s2 ← readMsg (R := ShutdownTlvs) 38 cid m2
  let m3 := wireMsg 40 cid (S.complete s2)
  -- The closee reads it and answers with `closing_sig`.
  let cc ← readMsg (R := ClosingCompleteTlvs) 40 cid m3
  let m4 := wireMsg 41 cid (S.answer cc)
  -- The closer reads it.
  let cs ← readMsg (R := ClosingSigTlvs) 41 cid m4
  pure ⟨s2, s1, cc, cs⟩

/-- **The closing flow completes, each node reads exactly what the other
sent, and the closer builds `closing_complete` from the closee's own
`shutdown`.** -/
theorem close_agrees (S : CloseSides) (cid : Hash32) :
    close S cid = some ⟨S.closeeShutdown, S.closerShutdown, S.complete S.closeeShutdown,
      S.answer (S.complete S.closeeShutdown)⟩ := by
  simp [close, readMsg_wireMsg]

/-- **Closing from rest**: in a reachable world in which both nodes rest,
the two nodes hold the same commitments (P2) and the closing flow
completes as `close_agrees` says. -/
theorem close_from_rest {w : World} (h : Reach w) (hx : w.x.turn.rests) (hy : w.y.turn.rests)
    (S : CloseSides) (cid : Hash32) :
    (w.y.loc = w.x.loc.flip ∧ w.x.rem = w.y.loc.flip ∧ w.y.rem = w.x.loc.flip) ∧
      close S cid = some ⟨S.closeeShutdown, S.closerShutdown, S.complete S.closeeShutdown,
        S.answer (S.complete S.closeeShutdown)⟩ :=
  ⟨agreement h hx hy, close_agrees S cid⟩

end PqChain.Pair
