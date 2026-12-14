import PqVcv.Shrincs.Stateful

/-!
# Reference vectors for the stateful path

The reductions in `PqVcv.Shrincs.Stateful` are about `scheme d K`, a GXMSS
instance assembled here, not about btclean's transcription of SHRINCS. This
module ties the two together on the reference implementation's own vectors:
it decodes stateful signatures from btclean's fixture
`Tests/fixtures/shrincs-reference_extra.csv` (rows named below), runs
`GXMSS.verify` of `scheme d K` on them, and checks that each verifies and that
changing one bit of the message, the context, the randomizer `R`, a chain
value or the last path node makes it fail. The checks are `#guard`s, so
the build fails if one does not hold.

A passing vector shows that the instance computes what the reference
computes on these inputs: the same addresses, the same chain positions, the
same leaf compression, the same Merkle climb, the same message hash and the
same grinding. It is a test, not a proof of agreement on every input.
-/

namespace PqVcv.Shrincs.Vectors

open PqVcv.Shrincs

/-- Decode a string of hex digits into bytes. Malformed input decodes to
garbage, which the guards would then reject. -/
def hex (s : String) : List UInt8 :=
  let digit (c : Char) : ℕ :=
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * digit a + digit b) :: go rest
    | _ => []
  go s.toList

/-- Read a big-endian unsigned integer. -/
def ofBE (bs : List UInt8) : ℕ := bs.foldl (fun acc b => 256 * acc + b.toNat) 0

/-- Sixteen bytes at `offset`, zero-padded past the end. -/
def node (bs : List UInt8) (offset : ℕ) : Node :=
  Vector.ofFn fun i : Fin 16 => bs.getD (offset + i.val) 0

/-- The width in bytes of the leaf index in a stateful signature at depth
`d`: `ceil(min(d, 64) / 8)`. btclean: `leafIndexSize`. -/
def indexSize (d : ℕ) : ℕ := (min d 64 + 7) / 8

/-- Verify a stateful SHRINCS signature with the GXMSS verifier of a balanced
tree of depth `d`. The bytes are
`leaf_height ‖ R ‖ leaf_index ‖ counter ‖ 32 chain values ‖ d path nodes`,
and the public key is `pk_seed ‖ sl_root ‖ sf_root`. Any length or range
mismatch rejects. The retry budget `K` plays no part in verification. -/
def verifyStateful (d : ℕ) (pk msg ctx sig : List UInt8) : Bool :=
  let w := indexSize d
  if pk.length ≠ 48 ∨ sig.length ≠ 1 + 16 + w + 2 + 16 * chains + 16 * d ∨
      (sig.getD 0 0).toNat ≠ leafHeight d then false
  else
    let pkSeed := node pk 0
    let slRoot := node pk 16
    let sfRoot := node pk 32
    let idx := ofBE (sig.extract 17 (17 + w))
    if hidx : idx < 2 ^ d then
      let o := 17 + w + 2
      let sg : GXMSS.Signature Rand Node d chains :=
        { randomizer := (node sig 1,
            ⟨ofBE (sig.extract (17 + w) o) % 2 ^ 16, Nat.mod_lt _ (by norm_num)⟩)
          ots := fun i => node sig (o + 16 * i.val)
          path := fun z => node sig (o + 16 * chains + 16 * z.val) }
      GXMSS.verify (hashInstance d) (encoding d) { root := sfRoot, seed := pkSeed } ⟨idx, hidx⟩
        (sfRoot, contextPrefix ctx ++ slRoot.toList ++ msg) sg
    else false

/-- Flip the low bit of the byte at `i`, if there is one. -/
def mutateAt (i : ℕ) (bs : List UInt8) : List UInt8 := bs.modify i (· ^^^ 1)

/-- Flip the low bit of the first byte, or append a byte to an empty list. -/
def mutate : List UInt8 → List UInt8
  | [] => [0]
  | b :: rest => (b ^^^ 1) :: rest

/-- Fixture row `b8 first`: balanced depth 8, signature counter 0. -/
def b8First : List UInt8 × List UInt8 × List UInt8 × List UInt8 :=
  (hex "8c71061eed868b2f6ac8b73a822de03b7e435bcadcc2b2d96aad3d26aa25d409333ce6803c83d780db7da342c08b9212",
   hex "616263",
   hex "626974636f696e2d7478",
   hex "f700146413be3009e99b6b73bbbbf799ef000035befde06d92149b130264a0bbe041ac9c81bc35665a49b1e15140ba96e318f7acc2e0748cd59c744f4b9de9e067b4e18ee796d10036eed3031bbddfff8581d8000de5a461afe150f8739f0081684056772cc528964d2dced4bacd2a1b66f3c127c67012e7ae3e4f8ebd26132fb62de5786f1793b843fe907528abcc3ced42040db2dd36be6df4d3cc24d74daed4e866cce46d31f1d31b0cfa2939c292a8b6608f07bbc3f3364eaee4cd0f35b331f1fcf78554e874812759fef795b4427c1c7938b18d52bded18ce7e2d89a4dbf1ab7529a880c6aa97bcbf63339c2587bd51fc8f1432c313568a427cf6aaec42da60cb7e17e45f3606068ba42b136b6ebc10583c3aeedc12128518e38a2b47e71c501d1701f73401e773c3a04d5368348b59251677832980dbbb8e9aeaa14a71110b0ef64e34ff2325984b33e583088e0ca8ba0c55df244cf673d3cc345dff9d24ea695c596a019eb129cd6eb0c04dee70fb5b00a4eedb5ac7ead9654ed1123abad46a2069b86d79e699ead28c972f02c7acbb294d2996cd214ed2b2e0b70ab44c3bbb385a61c111b333df3ae8e486c02d7e5cb0ea93fc3fb069360b269c89cff58c053b03905b99233f3ed7d4a43e024a29a750655b6b0a59f9d4258f1f5d73705a9ac45d08d8f3346a56e93fc205135c742fa64e8e06e5124c4a1770a7ad1a141240df817443d6af4431d0a402a3b814fe1ac07541ea44ce0ba4b079b6d26cc5ba84729fcde7a874918c6b817b91be903b1a154dcbea790ab143006031ac34dd67243a165861ffa2b744d66f7e3dd873192bb19460008d6543ce7b7fd7364ffdac4d2cc4643c6712147dea82d832d8c05e7b433fe6d7298e7adc15c51b2ad97d3c4cd3322723760ee5611e2e3cbdae4972cb7f")

#guard let (pk, m, c, s) := b8First; verifyStateful 8 pk m c s
#guard let (pk, m, c, s) := b8First; !verifyStateful 8 pk (mutate m) c s
#guard let (pk, m, c, s) := b8First; !verifyStateful 8 pk m (mutate c) s
#guard let (pk, m, c, s) := b8First; !verifyStateful 8 pk m c (mutateAt 1 s)
#guard let (pk, m, c, s) := b8First; !verifyStateful 8 pk m c (mutateAt 100 s)
#guard let (pk, m, c, s) := b8First; !verifyStateful 8 pk m c (mutateAt (s.length - 1) s)

/-- Fixture row `b8 last`: balanced depth 8, signature counter 255. -/
def b8Last : List UInt8 × List UInt8 × List UInt8 × List UInt8 :=
  (hex "8c71061eed868b2f6ac8b73a822de03b7e435bcadcc2b2d96aad3d26aa25d409333ce6803c83d780db7da342c08b9212",
   hex "616263",
   hex "626974636f696e2d7478",
   hex "f7abc108759c73a5e4e5ee76c2327fec40ff000bc64f9cbaf6059880038568006c39534cb1dc033b196559eae6a21f1e818ed54e1d15c5ebfa7e8a8d74da360fb3dd719de57e7bad2e565d8e88e4409b3c26548b9079579d730080a4e5d46294870009409bd535fb5c4c226b68e5b581a3664c3214f3f939ae6a40c90b24d6d6ba11e88fb5183c9b66ea0620f67b061ccae08f63b3ae2d27e90defa31bde71940f88d9136052c2c77216bf2df5fafea82a4de9ea6a08d8246fcbc4056acf46e43926a9723aa355cbecbb5b3c46a85569c8edf8f1604be94cff4301ea060fed0bb27d34050434623d575658df01bd48a50b809e0b18f6dba945f2785ac6d38c782c652ef13e8330af837be0ccc74747f9e6e999dad7b81ad2ac09cf1063b21920cc75df82467addd0ac33b3ac92bc08f17c937aea700a64e184eeca005a03f81224f9f9e9b1888a04d13b62a4c7b45e6c44034247f16fc3ae88d69a7cd0c61df675279a5ab335d1ca97b595dfadd1359a00168609957f97845417c3452c9e7b245a6cadb718c4e498562f148284f1d67e8b8ec1dd63a2a0ce266bea7a5bad865ecca81a1cd28367f72e2e57e972bd780124e6e04ee2a4173bb1df39764a9b8afabfb616cb249ba9661e894da77947a6dd57df1bd89462c75fe2f11ed3756877af441f36af3f5b0dc1db295833769fc8839dc2c7395bf2ddc7d59774221bcc4a85271eef17dd8c90a681e6859c5d482bace0bc4b31f5c078b0db81c1d0cb1a2e63f82ad97fbc672a1058e0eb8024242508d0bf9b43eceb9d7dacf24553579c5e06b068be77db2904ceb8230edfebe7ed507648d3a3be69b95d1e93ba106a596ac2609f912f0536beb77ac9f7955035edbf47a20f972c04d16d6460e755025449333dab126305a8178d0d3dd22afbc8b6b8a9ac0c1a")

#guard let (pk, m, c, s) := b8Last; verifyStateful 8 pk m c s
#guard let (pk, m, c, s) := b8Last; !verifyStateful 8 pk (mutate m) c s
#guard let (pk, m, c, s) := b8Last; !verifyStateful 8 pk m (mutate c) s
#guard let (pk, m, c, s) := b8Last; !verifyStateful 8 pk m c (mutateAt 1 s)
#guard let (pk, m, c, s) := b8Last; !verifyStateful 8 pk m c (mutateAt 100 s)
#guard let (pk, m, c, s) := b8Last; !verifyStateful 8 pk m c (mutateAt (s.length - 1) s)

/-- Fixture row `b8 ctr 200`: balanced depth 8, signature counter 200. -/
def b8Ctr200 : List UInt8 × List UInt8 × List UInt8 × List UInt8 :=
  (hex "8c71061eed868b2f6ac8b73a822de03b7e435bcadcc2b2d96aad3d26aa25d409333ce6803c83d780db7da342c08b9212",
   hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff",
   hex "",
   hex "f716feae3890c783bf70183340d9364521c800088ad72b7d44d9653176ab6459a9ccd373d5e4dd04bdc6cb237d13c0e81a853551140c1515a596ea14941c1da5b002189d4f0d5cc4c111a38d34d221d02ca99939d4aab719612915a934e677ee9e3561315b4d388ae3533b96d35d3553d8585042ace682248d376546ee954afbc0c9000db45999fe6fb7242cadd55ffa4c3bae0a714ef3cc534699cf62451095da9f5c4bfbbd2893866d768d37b198d6ac902e390d277cd8443e5b0b37bebf8b45370f3882b590094963f69fa908456b5300817f3ed6511d218806a3d6e9ca4db19e3fba16b53f2e68334223036feee99875d712392c7cb3fa4c433b7f9cbe4cf0dbff0ffa9c630aa904385207fe1176822650b645f5a512e2d73acbee5bc483099d00c9a4b7f213bae431cdd30afc4a4a73362da0a602e813931431d5188e4e969cb559c51328e9a9d71bbb649b105e25d81197404d9464e57c20726256e46765935ef56d16e3d76b43206235a35548da74560637841e36c2c67ef03f616d026186ff6e6ef754d6301c9427edfdeac9aa9b2a387ea6844feb9bdec94ebd95ca5a9393b511f7da557edb45ac8362428129aa4fce4c26710b16a6c3dbdc1b953c2a15c53ed0ca498800082e37266a1783de4ee5bdaa36244ffe9f6ac84443c3fda18c022bd28eacfc8fe1193ec126fba89a188313666c6505192ad485bf137c3b9b43213f74f3d32b28d173974a046c5262f6b8c01dd89dff2382da5bb111a7766f311b697547be7303f088d58ab254f6255e39bf8bbdf68a8bd2fd81db76a29f91621c99fce97c0b094af1d9457bf191199f57b411123978e0c83526943b4d63251e27f547cd43285963cda058793cd067ce20252c04d16d6460e755025449333dab126305a8178d0d3dd22afbc8b6b8a9ac0c1a")

#guard let (pk, m, c, s) := b8Ctr200; verifyStateful 8 pk m c s
#guard let (pk, m, c, s) := b8Ctr200; !verifyStateful 8 pk (mutate m) c s
#guard let (pk, m, c, s) := b8Ctr200; !verifyStateful 8 pk m (mutate c) s
#guard let (pk, m, c, s) := b8Ctr200; !verifyStateful 8 pk m c (mutateAt 1 s)
#guard let (pk, m, c, s) := b8Ctr200; !verifyStateful 8 pk m c (mutateAt 100 s)
#guard let (pk, m, c, s) := b8Ctr200; !verifyStateful 8 pk m c (mutateAt (s.length - 1) s)

/-- Fixture row `b1 ctr 1`: balanced depth 1, signature counter 1. -/
def b1Ctr1 : List UInt8 × List UInt8 × List UInt8 × List UInt8 :=
  (hex "ee935e9483c3822cec8dd3783b4702dc7af35384a09d993f4d9e91b3e6ed5e08e045809f45c2519aec93a6e4ef7c8364",
   hex "616263",
   hex "",
   hex "fee4a475a401e925a0f466177bd314bc7601000b4aa604840dd4896bc67ab321599fab249601ba4d310c14e6df3acd81d4f2ba15337fd0481af574d000c6a394d479e625966ccbf27237d16eb29fbf9cddca2f74683283a6ceb7410d1d5bf224860310b5aa4fe33278aeaf419d5fac728af9cb49f1242d8f5429b556931c43b814c925c0ea2348ce85de0877087dd5a261a7cf2728290a43be0f06fbb155c99eab55ed01b8f6170b1a202cc17b57eb15c49c09810877cf5d5604fd9445dad7abd7d4421ea57871fe32dd3df8727b4db406621c0df14ab31da90e6cff22e187620c8bc8e632334842cae6e0e70537a678d31bcab3a2987514e83f7791196c86f383a44f2051045c28d6034df893ac37de7704e2e4a704d6e239f4b9db9cbd3d3199ce8bc9a52b52a56fbcc2cc3bebf5edfa502604e663f3bd7d97f08bebc3c63adabd5ea077bb686ab4fb2a5b1ec47c9724285473f039e3021450604357ae218bafa6ba0c1d657ed7ade171f38ba0250630419b32c6246b3d4ef263216666d1effa9f10f771d8057ab6ad79761535adcc00cc0a4f6ed374b6f77a6eb2a4f2e080ff1593d7d0aa5c13bba4aa0fd2964aeee5e15a60a2d2bfed07ff94e0578dc73a302112165b12170ebaf34305cc2cf9faeee8f765918c8445aa3dff97469dbe3c11ce386c894cad7cf5d767e6d5da32ee789b23be0dc9ed0a0e0922134b1bbe6a4b64478cc001592052e652253855a5ed68265e9004f1e3a6190062babdaa5827702afda8")

#guard let (pk, m, c, s) := b1Ctr1; verifyStateful 1 pk m c s
#guard let (pk, m, c, s) := b1Ctr1; !verifyStateful 1 pk (mutate m) c s
#guard let (pk, m, c, s) := b1Ctr1; !verifyStateful 1 pk m (mutate c) s
#guard let (pk, m, c, s) := b1Ctr1; !verifyStateful 1 pk m c (mutateAt 1 s)
#guard let (pk, m, c, s) := b1Ctr1; !verifyStateful 1 pk m c (mutateAt 100 s)
#guard let (pk, m, c, s) := b1Ctr1; !verifyStateful 1 pk m c (mutateAt (s.length - 1) s)

end PqVcv.Shrincs.Vectors
