import PqChain.Pair.Flows
import PqChain.Pair.Nonces
import PqChain.Ecc.Tests
import PqChain.Wire.Tests

/-!
  # Runs of the two-node world

  Each `#guard` below is evaluated when the module builds, so a failing run
  fails `lake build`. The runs are examples, not theorems.

  * **A turn.** From a new channel, `x` adds an HTLC and a PTLC, signs, and
    the two nodes exchange the rest of the turn; at the end `y` holds the
    turn and the two nodes agree on both commitments.
  * **The same turn on bytes**, with a test `Material`: every message is
    encoded by its sender and decoded by its receiver, and the byte-level
    run ends in the encoding of the message-level run.
  * **A reconnection mid-turn.** The connection is cut after `x` signs;
    the nodes reconnect through their `channel_reestablish` bytes, `x`
    replays its turn (rule E4), and the turn completes.
  * **The funding and closing flows**, with fixed TLV values.
  * **The MuSig2 exchange**, with the fixed keys of `PqChain.Ecc.Tests`: the
    signature the owner combines verifies under the aggregate key.

  The test `Material` writes a signature's flag into the first of the 64
  bytes of BOLT 2's `signature` field, so that the receiver can read it
  back, and takes the height from the digest it expects. It is a fixture for the runs and not a proposal: in the protocol
  that field is zero and ignored (rule MC1).
-/

namespace PqChain.Pair.Tests

open PqChannels.Ledger PqChain.Pair PqChain.Wire PqChain.Wire.Tests BtcLean BtcLean.Serialize

/-! ## Steps that compute -/

/-- A step of `x` that its ledger accepts, computed. -/
def xstep? (w : World) : Kind → Option World
  | .cmd c => match w.x.exec c.op with
    | .ok (l, s) => some { w with x := l, toY := w.toY ++ s.send }
    | .error _ => none
  | .recv => match w.toX with
    | m :: rest => match w.x.exec (.receive m) with
      | .ok (l, s) => some { w with x := l, toX := rest, toY := w.toY ++ s.send }
      | .error _ => none
    | [] => none
  | .cut => some { w with up := false, toX := [], toY := [] }
  | .link => match w.x.exec (.reconnect (reest w.y)), w.y.exec (.reconnect (reest w.x)) with
    | .ok (lx, sx), .ok (ly, sy) => some ⟨lx, ly, sy.send, sx.send, true, false⟩
    | _, _ => none

/-- A step of either node, computed. -/
def step? (w : World) : Side × Kind → Option World
  | (.x, k) => xstep? w k
  | (.y, k) => (xstep? w.swap k).map World.swap

/-- A run of steps. -/
def run (w : World) : List (Side × Kind) → Option World
  | [] => some w
  | a :: as => (step? w a).bind (run · as)

/-- One turn of `x` with two updates. -/
def turn : List (Side × Kind) :=
  [(.x, .cmd (.add .hash)), (.x, .cmd (.add .point)), (.x, .cmd .sign),
   (.y, .recv), (.y, .recv), (.y, .recv), (.x, .recv), (.x, .recv), (.y, .recv)]

/-- The world after the turn. -/
def afterTurn : Option World := run World.init turn

-- The turn completes: `y` holds the turn, `x` waits, nothing is in flight.
#guard (afterTurn.map fun w => (w.x.turn, w.y.turn, w.toX, w.toY)) ==
  some (.waitIdle false, .holdIdle, [], [])

-- The two nodes agree on both commitments (P2), at height 1.
#guard (afterTurn.map fun w =>
  decide (w.y.loc = w.x.loc.flip ∧ w.x.rem = w.y.loc.flip ∧ w.y.rem = w.x.loc.flip) &&
    w.x.loc.height == 1) == some true

-- `y` asks for the turn back, and `x`, idle, yields it when `y` has one
-- of its own: here `y` holds, so `x`'s request is answered with `yield`.
#guard (run World.init (turn ++ [(.x, .cmd .requestTurn), (.y, .recv), (.x, .recv)])).map
  (fun w => (w.x.turn, w.y.turn)) == some (.holdIdle, .waitIdle false)

/-! ## A reconnection mid-turn -/

/-- The turn, cut after `x` signs, reconnected, and completed. -/
def cutTurn : List (Side × Kind) :=
  [(.x, .cmd (.add .hash)), (.x, .cmd .sign), (.y, .recv), (.x, .cut), (.x, .link),
   (.y, .recv), (.y, .recv), (.x, .recv), (.x, .recv), (.y, .recv)]

-- After the reconnection `x` replays its update and its signature (E4).
#guard ((run World.init (cutTurn.take 5)).map fun w => w.toY.length) == some 2

-- The turn then completes as without the cut.
#guard ((run World.init cutTurn).map fun w => (w.x.turn, w.y.turn, w.x.loc.height)) ==
  some (.waitIdle false, .holdIdle, 1)

/-! ## The same turn on bytes -/

/-- 64 bytes that carry a flag, for the test material. -/
def sigBytes (v : Bool) : Bytes 64 :=
  ⟨(if v then 1 else 0) :: List.replicate 63 0, by simp⟩

/-- The empty shape: a commitment with no HTLC output. -/
def noShape : Shape := ⟨[], by decide⟩

/-- The TLVs of the test `commitment_signed`. -/
def tlvs0 : CommitmentSignedTlvs noShape where
  partialSig := ⟨psig 0x20⟩
  pqCommitmentSig := ⟨commitSig⟩
  pqHtlcKey := ⟨fill 48 0x30⟩
  p521HtlcSigs := ⟨()⟩
  pqHtlcSigs := ⟨⟨[], by decide⟩⟩
  hybridPartialSig := ⟨psig 0x50⟩
  hybridP521HtlcSigs := ⟨()⟩
  claimSigs := ⟨⟨[], by decide⟩⟩
  hybridClaimSigs := ⟨⟨[], by decide⟩⟩

/-- The test material. -/
def testMaterial : Material where
  channelId := fill 32 0x11
  point _ := fill 67 0x22
  secret h := fill 32 (UInt8.ofNat h)
  revTlvs _ := ⟨⟨⟨[], by decide⟩⟩, ⟨fill 32 0x33⟩, ⟨fill 48 0x34⟩, ⟨fill 67 0x35⟩, ⟨⟨[], by decide⟩⟩⟩
  nonces _ := (⟨⟨[], by decide⟩⟩, ⟨⟨[], by decide⟩⟩)
  shapeOf _ := noShape
  sealSig c := ⟨fill 32 0x11, sigBytes c.verified, tlvs0⟩
  readSig d m := some ⟨d.height, d, m.signature.1.head? == some 1⟩

/-- **The test material satisfies the law of the material**, so the
hypothesis `Material.Opens` of the byte-level theorems is satisfiable. -/
theorem testMaterial_opens : testMaterial.Opens := by
  intro ⟨h, d, v⟩ hh
  simp only at hh
  subst hh
  cases v <;> rfl

/-- A byte-level world. -/
abbrev WW := WWorld

/-- A step of `x` on bytes, computed: the receiver decodes before its
ledger sees the message. -/
def wxstep? (M : Material) (w : WWorld) : Kind → Option WWorld
  | .cmd c => match w.x.exec c.op with
    | .ok (l, s) => some { w with x := l, toY := w.toY ++ s.send.map M.enc }
    | .error _ => none
  | .recv => match w.toX with
    | bs :: rest => (M.dec w.x bs).bind fun m => match w.x.exec (.receive m) with
      | .ok (l, s) => some { w with x := l, toX := rest, toY := w.toY ++ s.send.map M.enc }
      | .error _ => none
    | [] => none
  | .cut => some { w with up := false, toX := [], toY := [] }
  | .link => match M.decReest (M.encReest (reest w.y)), M.decReest (M.encReest (reest w.x)) with
    | some rx, some ry => match w.x.exec (.reconnect rx), w.y.exec (.reconnect ry) with
      | .ok (lx, sx), .ok (ly, sy) => some ⟨lx, ly, sy.send.map M.enc, sx.send.map M.enc, true, false⟩
      | _, _ => none
    | _, _ => none

/-- A step of either node on bytes, computed. -/
def wstep? (M : Material) (w : WWorld) : Side × Kind → Option WWorld
  | (.x, k) => wxstep? M w k
  | (.y, k) => (wxstep? M w.swap k).map WWorld.swap

/-- A run on bytes. -/
def wrun (M : Material) (w : WWorld) : List (Side × Kind) → Option WWorld
  | [] => some w
  | a :: as => (wstep? M w a).bind (wrun M · as)

/-- What a byte-level world is, to compare: ledgers and bytes. -/
def wview (w : WWorld) :
    Ledger × Ledger × List (List UInt8) × List (List UInt8) × Bool × Bool :=
  (w.x, w.y, w.toX, w.toY, w.up, w.failed)

-- The turn on bytes ends in the encoding of the turn on messages.
#guard ((wrun testMaterial (embed testMaterial World.init) turn).map wview) ==
  (afterTurn.map fun w => wview (embed testMaterial w))

-- So does the turn with a reconnection, through `channel_reestablish` bytes.
#guard ((wrun testMaterial (embed testMaterial World.init) cutTurn).map wview) ==
  ((run World.init cutTurn).map fun w => wview (embed testMaterial w))

-- The message at the front of `y`'s queue decodes at `y` to itself. The
-- later ones are read against `y`'s ledger when they reach the front: a
-- `commitment_signed` is parsed against the commitment its receiver
-- expects, which depends on the updates it has taken.
#guard ((run World.init (turn.take 3)).bind fun w =>
  w.toY.head?.map fun m => testMaterial.dec w.y (testMaterial.enc m) == some m) == some true

-- The first byte pair of each frame is its type: 128 for an add, 132 for
-- `commitment_signed`.
#guard ((run World.init (turn.take 3)).map fun w =>
  w.toY.map fun m => (testMaterial.enc m).take 2) == some [[0, 128], [0, 128], [0, 132]]

-- An `update_noop` decodes to itself, and the same frame with another
-- channel id is not decoded.
#guard testMaterial.dec World.init.y (testMaterial.enc .noop) == some .noop
#guard testMaterial.dec World.init.y
  ({ testMaterial with channelId := fill 32 0x12 }.enc .noop) == none

/-! ## Funding and closing -/

/-- Fixed values for one node's side of the funding flow. -/
def side (b : UInt8) : FundSide where
  openTlvs := ⟨⟨fill 134 b⟩, ⟨⟨fill 67 b, fill 67 b, fill 67 b, fill 67 b, fill 67 b, fill 67 b⟩⟩,
    ⟨⟨fill 48 b, fill 48 b, fill 48 b, fill 48 b, 10⟩⟩, ⟨fill 32 b⟩, ⟨fill 134 b⟩⟩
  created := ⟨⟨psig b⟩, ⟨commitSig⟩, ⟨psig (b + 1)⟩⟩
  ready := ⟨⟨fill 134 b⟩, ⟨fill 32 b⟩, ⟨fill 48 b⟩, ⟨fill 67 b⟩, ⟨fill 134 b⟩⟩

-- Each node reads the other's values.
#guard (fund (side 1) (side 2) (fill 32 0) (fill 32 9)).map
  (fun (o, a) => decide (o.openTlvs = (side 2).openTlvs ∧ a.ready = (side 1).ready)) == some true

/-! ## MuSig2 -/

open PqChain.Ecc.Tests in
/-- The session of `PqChain.Ecc.Tests`'s two funding keys, for commitment
1 and the leaf `funding_ecc`, with node B the owner. -/
def session? : Option Session := do
  let g ← PqChain.Ecc.aggregate (P521.Spec.compressed fundA) (P521.Spec.compressed fundB)
  let iA ← g.keys.findIdx? (· == P521.Spec.compressed fundA)
  let iB ← g.keys.findIdx? (· == P521.Spec.compressed fundB)
  pure ⟨testSeed, g, iB, iA, ⟨fundB, List.replicate 32 0x22⟩, ⟨fundA, seedA⟩, 1, .ecc, fill 32 7⟩

/-- The message signed. -/
def msg : P521.Bytes := (List.replicate 32 9).toArray

-- The exchange gives a signature, and it verifies under the aggregate key.
#guard match session? with
  | some S => match S.exchange msg (Sha256.sha256 [0x77]).toArray with
    | some sig => PqChain.Ecc.verify S.g.pk.toList msg.toList sig.toList
    | none => false
  | none => false

end PqChain.Pair.Tests
