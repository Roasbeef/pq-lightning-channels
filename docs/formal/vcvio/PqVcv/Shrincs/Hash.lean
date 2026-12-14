import VCVio.Algorithms.Sha2
import VCVio.CryptoFoundations.TweakableHash

/-!
# The SHRINCS tweakable hash on its stateful path

SHRINCS hashes every node with one tweakable hash: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS ‖ M)`, with a 22-byte address `ADRS`. The
stateful path also uses a grinding hash, which hashes only the first ten
bytes of its address, and a message hash. This module states those
functions over VCVio's SHA-256 (`VCVio.Algorithms.Sha2.sha256`) so that the
security theorems are about the functions SHRINCS computes and not about
an abstract family.

Why the functions are restated here and not imported: they are transcribed
in btclean (`BtcLean/Crypto/Shrincs`) from the reference `shrincs.py`, but
btclean builds with Lean 4.34.1 and VCVio with Lean 4.36.0, so neither can
import the other. This module restates the byte layout of the stateful
path's four address types and its three hashes, each next to the btclean
definition it follows. `PqVcv.Shrincs.Vectors` checks the result against
signatures from the reference's test vectors: the verifier built from these
functions accepts the reference's stateful signatures and rejects altered
copies. That is a check on sampled inputs, not a proof that the two
transcriptions agree.

The address and input types are structured (an inductive type each), and
the hash serializes them. The reductions are stated over these types. That
the serialization is injective on the addresses the scheme uses is a fact
about the byte layout, proved in btclean as `Address.toBytes_injective`;
the reductions here do not need it.
-/

namespace PqVcv.Shrincs

open VCVio.Algorithms.Sha2 (sha256)

/-- A 16-byte node, the output of every SHRINCS tweakable hash. -/
abbrev Node := Vector UInt8 16

/-- The big-endian encoding of `n` in `width` bytes, keeping the low bytes.
btclean: `toBytesBE`. -/
def be (width n : ℕ) : List UInt8 :=
  (List.range width).reverse.map fun i => UInt8.ofNat (n / 256 ^ i)

/-- A list of bytes as a `ByteArray`. -/
def toBA (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- The bytes of a `ByteArray`. -/
def ofBA (b : ByteArray) : List UInt8 := b.data.toList

/-- The first 16 bytes of a byte string, zero-filled past its end. -/
def take16 (l : List UInt8) : Node := Vector.ofFn fun i => l.getD i 0

/-- The addresses of the stateful path. btclean: the four `sf` constructors of
`Address`, with address types 16, 17, 18 and 22. -/
inductive Adrs where
  /-- `WotsCHash`: step `step` of chain `chain` of the leaf at `(height, index)`. -/
  | wotsCHash (height index chain step : ℕ)
  /-- `WotsCPk`: the compression of a leaf's chain tops. -/
  | wotsCPk (height index : ℕ)
  /-- `FxmssTree`: an inner node of the FXMSS tree. -/
  | fxmssTree (height index : ℕ)
  /-- `WotsCGrind`: the grinding hash of a leaf. -/
  | wotsCGrind (height index : ℕ)
  deriving DecidableEq

/-- `Address.pack` of the reference: a one-byte height, an eight-byte index, a
one-byte type and three four-byte words. -/
def pack (height index type w1 w2 w3 : ℕ) : List UInt8 :=
  be 1 height ++ be 8 index ++ be 1 type ++ be 4 w1 ++ be 4 w2 ++ be 4 w3

/-- The 22-byte encoding of an address. btclean: `Address.toBytes`. -/
def Adrs.toBytes : Adrs → List UInt8
  | .wotsCHash h i c j => pack h i 16 0 c j
  | .wotsCPk h i => pack h i 17 0 0 0
  | .fxmssTree h i => pack h i 18 0 0 0
  | .wotsCGrind h i => pack h i 22 0 0 0

/-- The three input shapes of the tweakable hash on the stateful path: one
node (a chain step), two nodes (a tree node) and the 32 chain tops (a leaf). -/
inductive Input where
  /-- One node. -/
  | one (x : Node)
  /-- An ordered pair of children. -/
  | two (l r : Node)
  /-- The 32 chain tops of a leaf. -/
  | many (xs : Vector Node 32)
  deriving DecidableEq

/-- The bytes an input contributes to the hash. -/
def Input.toBytes : Input → List UInt8
  | .one x => x.toList
  | .two l r => l.toList ++ r.toList
  | .many xs => xs.toList.flatMap Vector.toList

/-- The tweakable hash on raw bytes: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ adrs ‖ m)`. btclean: `hashF`, `hashH`, `tSf`, which
are the same function. -/
def tweakBytes (pkSeed : Node) (adrs m : List UInt8) : Node :=
  take16 (ofBA (sha256 (toBA (pkSeed.toList ++ List.replicate 48 0 ++ adrs ++ m))))

/-- The SHRINCS tweakable hash as a VCVio tweakable hash family: the public
seed is drawn uniformly, the tweak is an address and the input one of the
three shapes. -/
def thf : TweakableHash Node Adrs Input Node where
  seedGen := $ᵗ Node
  eval pkSeed adrs x := tweakBytes pkSeed adrs.toBytes x.toBytes

/-- The leaf bytes `leaf_height ‖ leaf_index` that the stateful message hash
binds, in one and eight bytes. -/
def leafBytes (height index : ℕ) : List UInt8 := be 1 height ++ be 8 index

/-- `H_msg_sf(R, pk_seed, sf_root, leaf_height, leaf_index, M)`: with
`leaf = leaf_height ‖ leaf_index`,
`sha256(R ‖ pk_seed ‖ sha256(R ‖ pk_seed ‖ sf_root ‖ leaf ‖ M) ‖ leaf)`.
btclean: `hMsgSf`. -/
def hMsgSf (r pkSeed sfRoot : Node) (height index : ℕ) (m : List UInt8) : List UInt8 :=
  let leaf := leafBytes height index
  let inner := ofBA (sha256 (toBA (r.toList ++ pkSeed.toList ++ sfRoot.toList ++ leaf ++ m)))
  ofBA (sha256 (toBA (r.toList ++ pkSeed.toList ++ inner ++ leaf)))

/-- `H_grind(pk_seed, ADRS, digest, counter)`: the first 16 bytes of
`sha256(pk_seed ‖ 0^48 ‖ ADRS[:10] ‖ digest ‖ 0^8 ‖ counter)`, with the
grinding address of the leaf and the counter in two bytes. btclean: `hGrind`. -/
def hGrind (pkSeed : Node) (height index : ℕ) (digest : List UInt8) (counter : ℕ) : Node :=
  take16 (ofBA (sha256 (toBA (pkSeed.toList ++ List.replicate 48 0 ++
    ((Adrs.wotsCGrind height index).toBytes.take 10) ++ digest ++ List.replicate 8 0 ++
    be 2 counter))))

/-- The domain prefix `0x00 ‖ len(ctx) ‖ ctx` of a message with a context.
btclean: `contextPrefix`. -/
def contextPrefix (ctx : List UInt8) : List UInt8 := [0, UInt8.ofNat ctx.length] ++ ctx

end PqVcv.Shrincs
