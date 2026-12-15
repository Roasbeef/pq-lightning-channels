# Reductions for the channel's signatures, in VCVio

This workspace states the channel's unforgeability results as reductions in
[VCVio](https://github.com/Verified-zkEVM/VCVio), a Lean framework for
cryptographic proofs over oracle computations. Each result names its
reduction, its bound and its model (random oracle or standard). None says
that anything is secure: each says that an adversary who wins one game
yields, through a named program, an adversary who wins another, and by how
much.

The workspace pins its own toolchain (Lean 4.36.0) and VCVio at commit
`a67dc14a18c8fb0327b8d23d7207652d5f318c29`, the commit that libp521's
`lean-vcv` workspace uses. libp521 is a dependency, at commit
`b14f9b7194f038236ec570092e85e9f7ea1f81bc`, and its EUF-CMA reduction for
P-521 Schnorr is imported, not copied.

## The modules

| Module | What it proves or checks | Model |
|---|---|---|
| [`PqVcv/P521.lean`](PqVcv/P521.lean) | libp521's EUF-CMA reduction stated at the channel's signing count `qS = updates * perUpdate + extra` (`channel_euf_cma`), and that the term `qS (qS + qH) 2 / n` is at most `2^130 / 2^520` when `qS` and `qH` are at most `2^64` (`loss_le`) | Random oracle for the challenge hash. Reduction to discrete logarithm on P-521 |
| [`PqVcv/Shrincs/Hash.lean`](PqVcv/Shrincs/Hash.lean) | SHRINCS's SHA-256 tweakable hash, ADRS layouts and message hashes, as btclean defines them, as a VCVio `TweakableHash` | None (definitions) |
| [`PqVcv/Shrincs/Stateful.lean`](PqVcv/Shrincs/Stateful.lean) | The stateful path, WOTS+C one-time signatures under a balanced FXMSS tree of depth `d`, as an instance of VCVio's GXMSS. `fxmss_bound`: strong unforgeability in the synchronized game is at most the sum of six named reductions' advantages (Merkle target collision, encoding target collision, two chain target collisions, chain undetectability, chain preimage). `wotsC_bound` is the depth 0 case, one WOTS+C key | Standard model, from properties of the tweakable hash |
| [`PqVcv/Shrincs/Vectors.lean`](PqVcv/Shrincs/Vectors.lean) | The stateful verifier above accepts four signatures from btclean's SHRINCS reference fixtures and rejects 20 mutations of them | `#guard` on vectors |
| [`PqVcv/Shrincs/Ledger.lean`](PqVcv/Shrincs/Ledger.lean) | The synchronized game's history under the ledger's no-leaf-reuse property: each leaf's first recorded message is the one the log holds (`history_of_noReuse`), and the property is needed (`replay_reuse`) | None (combinatorial) |
| [`PqVcv/Shrincs/Stateless.lean`](PqVcv/Shrincs/Stateless.lean) | The stateless path, SLH-DSA with SHRINCS's parameters (n = 16, h = 45, d = 5, h' = 9, a = 13, k = 10, w = 16). `stateless_bound`: strong unforgeability is at most VCVio's `securityBound` at `qh` hash and `qs` signing queries. 22 `#guard`s check two evaluations of the bound and four reference signatures with mutations | Random oracle: the tweakable hash, `H_msg` and `PRF_msg` are three independent oracles |
| [`PqVcv/Shrincs/Binding.lean`](PqVcv/Shrincs/Binding.lean) | The combined verifier dispatches on the first byte, and each path signs a message that contains the other path's root, injectively. A forgery on one path under a public key whose other root differs is a fresh message for that path (`stateless_fresh_of_root_ne`, `stateful_fresh_of_root_ne`). Six `#guard`s on vectors | None (combinatorial) |
| [`PqVcv/Channel/TapTree.lean`](PqVcv/Channel/TapTree.lean) | BIP 341 tagged hashes over SHA-256, the tree of an output and its paths. `extract` returns a pair of distinct SHA-256 inputs with one digest whenever a climb reaches the root from a leaf that is not in the tree (`mem_leaves_or_collision`). 34 `#guard`s check the BIP 341 test vectors | None (combinatorial, about SHA-256 itself) |
| [`PqVcv/Channel/Game.lean`](PqVcv/Channel/Game.lean) | The channel game for a holder's key from any scheme `X`, and `channel_reduction`: the channel advantage is at most the EUF-CMA advantage of `reduction r adv` plus the probability that `collisionFinder r adv` outputs a SHA-256 collision | Whatever runtime the scheme's oracles have |
| [`PqVcv/Channel/Instances.lean`](PqVcv/Channel/Instances.lean) | `channel_ecc` with the holder's P-521 key, composed with libp521's reduction to discrete logarithm. `channel_pq` with ECC leaves disabled and the holder's SHRINCS key on its stateless path: the bound is the SHRINCS bound plus the collision term, with no P-521 term | Random oracle |
| [`PqVcv/Channel/Commute.lean`](PqVcv/Channel/Commute.lean) | An ordinary signing oracle (with a log) and VCVio's synchronized signing oracle (with a history per epoch) commute: running either outside the other gives the same result, log and history (`run_comm`) | None (program equivalence) |
| [`PqVcv/Channel/TwoPath.lean`](PqVcv/Channel/TwoPath.lean) | The channel game for a holder with two schemes, an ordinary one `X` and a synchronized one `Y`, both checked by the rule. `channel_reduction_two`: the advantage is at most the EUF-CMA advantage of the named forger `reductionX` against `X`, plus the synchronized EUF advantage of the named forger `reductionY` against `Y`, plus the collision finder's probability, given the hypothesis `KeygenCouple` that the runtime gives the same distribution whichever path's key is drawn first, each path's key generation taking the other's public key (`ky`, `kx`) so that the two may share material. `keygenCouple_of_swap`: independent key generations satisfy it when the runtime does not distinguish their order (`KeygenSwap`) | Whatever runtime the schemes' oracles have |
| [`PqVcv/Channel/RomSync.lean`](PqVcv/Channel/RomSync.lean) | A synchronized scheme over uniform sampling, played in the random oracle model, against `adv`, wins exactly as often as in the standard model against `romSim adv`, which answers the hash queries itself by lazy sampling (`strongUnforgeableAdvantage_romSim`); `romSim adv` makes as many signing queries as `adv` (`signingQueryBound_romSim`) | Random oracle to standard model |
| [`PqVcv/Channel/Budget.lean`](PqVcv/Channel/Budget.lean) | The channel adversary's query budgets carry to the two forgers of `TwoPath` | None (query counting) |
| [`PqVcv/Channel/Shrincs.lean`](PqVcv/Channel/Shrincs.lean) | `channel_shrincs`: the two-path game with SHRINCS's stateless path as `X` and its stateful path as `Y`, so a rule whose SHRINCS check accepts either path. The synchronized oracle answers only the first request at each leaf, which is rule LF1. The two paths share one `pk_seed`, as in SHRINCS: the stateful keys are drawn from the stateless key's seed (`kyShared`), and `keygenCouple_shared` proves `KeygenCouple` for this pair | Random oracle for the stateless path; standard model for the stateful path |
| [`PqVcv/Channel/Keys.lean`](PqVcv/Channel/Keys.lean) | The product `power X N` of `N` independent keys of a scheme, which signs `(i, m)` under the `i`-th key. `unforgeableAdvantage_power_le`: an adversary against it forges with probability at most the sum over `i` of the EUF-CMA advantages of the named forgers `embed X i adv`. Its step from the product to each forger is `Resample`, which `resample_rom` proves for every scheme in the random oracle model, from two facts about the lazily sampled oracle: independent draws commute (`rom_swap`) and a discarded draw can be dropped (`rom_drop`). `channel_power` composes this with `channel_reduction` and has no hypothesis on the scheme | Random oracle |
| [`PqVcv/Channel/Derived.lean`](PqVcv/Channel/Derived.lean) | Keys derived from a basepoint by an additive public tweak (KY1). `TweakLaws`: the laws of the tweak `(pk, sk) ↦ (pk + t • G, sk + t)` for a Schnorr Σ-protocol, proved for libp521's (`tweakLaws_normalized`, `tweakLaws_p521`). `advantage_untweak`: the EUF-CMA advantage against the derived-key scheme equals that of the named forger `untweak adv` against the basepoint; the forger makes at most `qH + qS + 1` hash queries (`signHashQueryBound_untweak`). `channel_derived` puts this in the channel game and composes it with libp521's reduction to discrete logarithm; `channel_power_derived` covers several independent basepoints. `resample_ecc` and `resample_pq` are `resample_rom` for P-521 and SHRINCS's stateless path | Random oracle. Reduction to discrete logarithm on P-521 |
| [`PqVcv/Channel/Revocation.lean`](PqVcv/Channel/Revocation.lean) | Keys that are an affine tweak `u • B + t • G` of a basepoint `B`, with `u` a unit: BOLT 3's `revocationpubkey`, `u = h1` and `t = p * h2`. `AffineLaws`: the laws of the tweak for a Schnorr Σ-protocol, proved for libp521's (`affineLaws_normalized`, `affineLaws_p521`). `advantage_unaffine`: the EUF-CMA advantage against the tweaked-key scheme equals that of the named forger `unaffine adv` against the basepoint, which answers the adversary's challenge queries with its own divided by `u` (VCVio's `RandomOracleAnswerRelabel`); the forger makes at most `qH + qS + 1` hash queries (`signHashQueryBound_unaffine`). `channel_revocation` puts this in the channel game and composes it with libp521's reduction to discrete logarithm | Random oracle. Reduction to discrete logarithm on P-521 |
| [`PqVcv/Security.lean`](PqVcv/Security.lean) | The axiom audit: 87 theorems are checked to use only `propext`, `Classical.choice` and `Quot.sound` | None |

## The bounds

`channel_ecc`, random oracle model. For a channel adversary `adv` that makes
at most `qS = updates * perUpdate + extra` signing queries and `qH` hash
queries for every public key:

```text
channelAdvantage r adv ≤ Adv^EUF-CMA_P521(reduction r adv) + Pr[collisionFinder r adv finds a SHA-256 collision]
```

and with `ε = Adv^EUF-CMA_P521(reduction r adv) - qS (qS + qH) 2 / n`, the
named reduction `FiatShamir.cmaReduction ... (reduction r adv) qH` solves
discrete logarithm on P-521 with probability at least
`ε (ε / (qH + 1) - 1 / n)`. With `qS` and `qH` at most `2^64`, the subtracted
term is at most `2^130 / 2^520` (`loss_le`).

`channel_pq`, random oracle model, ECC leaves disabled. For a channel
adversary with at most `qh` hash and `qs` signing queries for every public
key:

```text
channelAdvantage r adv ≤ securityBound(SHRINCS stateless parameters, 256^16, 2, 1, qh, qs) + Pr[collisionFinder r adv finds a SHA-256 collision]
```

There is no discrete-logarithm term. VCVio's `securityBoundEval` computes the
first term as an exact rational, and two `#guard`s check it: at most
`1 / 2^62` at `qh = 2^64` and `qs = 2^40`, and at most `1 / 2^46` at
`qh = 2^80` and `qs = 2^40`. These are evaluations, not theorems.

`fxmss_bound`, standard model. For the stateful path at depth `d` and an
adversary that makes at most `qs` signing queries in VCVio's synchronized
game, strong unforgeability is at most

```text
Merkle + Encoding + FirstChain + SecondChain
  + 2^d * 32 * (2^4 - 1) * ChainPreimage + 2^d * 32 * (2^4 - 1)^2 * ChainUndetectability
```

each term the advantage of a reduction that VCVio names and the theorem's
statement spells out. At `d = 0` the two coefficients are 480 and 7200
(`wotsC_coefficients`, by `decide`).

`channel_shrincs`, the stateless path in the random oracle model and the
stateful path in the standard model. For a channel adversary against both
SHRINCS paths at depth `d` and retry budget `K`, with at most `qh` hash
queries, `qs` stateless signing queries and `qf` stateful signing queries for
every pair of public keys, with both paths' keys built from one `pk_seed`:

```text
channelAdvantage X Y r adv ≤ securityBound(SHRINCS stateless parameters, 256^16, 2, 1, qh, qs)
  + fxmssTerm d K qf (romSim (reductionY X r adv kx))
  + Pr[collisionFinder X Y r adv finds a SHA-256 collision]
```

`fxmssTerm d K qf` is the right-hand side of `fxmss_bound` at `qf` signing
requests: `reductionBound d 4 32` of the six advantages above, built from
the stateful forger with its random oracles simulated. The first term is
`stateless_bound` applied to the stateless forger `reductionX`. The shared
seed adds no term to the bound: drawing the stateless key and then the
stateful keys from its seed has the distribution of the reverse order
(`keygenCouple_shared`), so the two forgers each draw the other path's keys
from the seed of the key they are given. The game still treats the stateful
path's SHA-256 tweakable hash and the stateless path's random oracles as
unrelated functions, so an attack across the two paths through the one
SHA-256 is not covered.

`channel_power`, random oracle model. For a rule over `N` independent keys of
any scheme `X` in the random oracle model, with no hypothesis on `X`:

```text
channelAdvantage r adv ≤ Σ_{i < N} Adv^EUF-CMA_X(embed X i (reduction r adv)) + Pr[collisionFinder r adv finds a SHA-256 collision]
```

The sum has `N` terms. Each is the advantage of a different forger, which
also draws `N` key pairs and signs at the other indices, so reading it as a
loss of a factor of `N` bounds each term by the best advantage of a forger
with that extra work.

`channel_derived`, random oracle model, the holder's derived P-521 keys. The
key for message `m` is the basepoint `P` plus `tw P m • G`, with the tweak
`tw` a parameter (open point 3). For a channel adversary with at most
`qS = updates * perUpdate + extra` signing queries and `qH` hash queries for
every basepoint:

```text
channelAdvantage r adv ≤ Adv^EUF-CMA_P521(untweak keyGen generator tw (reduction r adv)) + Pr[collisionFinder r adv finds a SHA-256 collision]
```

and with `qH' = qH + qS + 1` and
`ε = Adv^EUF-CMA_P521(untweak keyGen generator tw (reduction r adv)) - qS (qS + qH') 2 / n`,
the named reduction `FiatShamir.cmaReduction ... (untweak ...) qH'` solves
discrete logarithm on P-521 with probability at least
`ε (ε / (qH' + 1) - 1 / n)`. The step from derived keys to the basepoint
loses nothing: `advantage_untweak` is an equality. It costs one hash query
per signing query and one for the forgery, which is where `qH'` comes from.

`channel_revocation`, random oracle model, the holder's revocation keys on
P-521. The key for message `m` is `mu B m • B + tw B m • G` for the
revocation basepoint `B`, with `mu` a unit and both tweaks parameters; for
BOLT 3, `mu B m = h1` and `tw B m = p * h2` for the per-commitment point and
secret the message is signed for. For a channel adversary with at most
`qS = updates * perUpdate + extra` signing queries and `qH` hash queries for
every basepoint:

```text
channelAdvantage r adv ≤ Adv^EUF-CMA_P521(unaffine keyGen generator mu tw (reduction r adv)) + Pr[collisionFinder r adv finds a SHA-256 collision]
```

and with `qH' = qH + qS + 1` and `ε` that advantage less
`qS (qS + qH') 2 / n`, libp521's reduction solves discrete logarithm on
P-521 with probability at least `ε (ε / (qH' + 1) - 1 / n)`. The step from
the revocation keys to the basepoint is an equality (`advantage_unaffine`).

`channel_power_derived`, random oracle model. For a rule over `N`
independent basepoints, each with its derived keys:

```text
channelAdvantage r adv ≤ Σ_{i < N} Adv^EUF-CMA_P521(untweak keyGen generator tw (embed (EccDerived tw) i (reduction r adv))) + Pr[collisionFinder r adv finds a SHA-256 collision]
```

The collision term replaces the chain package's hypothesis
`Output.Binding`. That hypothesis says no tagged-hash input of a tree has a
second preimage, which is false of SHA-256 as a function. Here the game
states instead what an adversary must output to spend a leaf outside the
tree, and `collisionFinder` outputs it: two distinct SHA-256 inputs with one
digest, which are BIP 341 tagged-hash inputs or, in two cases, the two tag
strings themselves.

## What is not covered

| Not covered | What that means |
|---|---|
| One SHA-256 for all oracles | The stateless bound treats the tweakable hash, `H_msg` and `PRF_msg` as three independent random oracles. SHRINCS builds all three, and the tagged hashes of the tree, from one SHA-256: `H_msg` with MGF1 and `PRF_msg` with HMAC, each of which makes several SHA-256 calls. VCVio replaces typed random oracles by one random oracle when each typed query is a single query of that oracle at an injective encoding, truncated, and the encodings of different typed oracles are disjoint (`RandomOracleEncoding` in `RandomOracle/Encoded.lean`, `RandomOracleRouting.evalDist_route_sum` in `RandomOracle/Routing.lean`). Using it here assumes that each of the three oracles is one SHA-256 query at an encoding that no other oracle and no tagged hash of the tree uses. `H_msg` and `PRF_msg` are not single queries, so that step also needs MGF1 and HMAC over a random oracle to behave as random oracles, which is not proved here. The collision term is about SHA-256 itself. The hypothesis this leaves, named precisely: (a) the SHA-256 inputs of the five kinds are disjoint: the tweakable hash and the grinding hash (`pk_seed ‖ 0^48 ‖ ...`, `Hash.lean`), the inner and outer calls of `H_msg` (`R ‖ pk_seed ‖ ...`, FIPS 205's MGF1 form), HMAC's inner and outer calls (`(SK.prf ‖ 0^48) ⊕ ipad ‖ ...` and the same with `opad`), and BIP 341's tagged hashes (`SHA256(tag) ‖ SHA256(tag) ‖ ...`). FIPS 205's key-generation PRF uses the tweakable hash's layout and falls in its kind; the separation between calls of one kind rests on address types and is not proved; (b) `H_msg`, an outer SHA-256 call over an inner digest, is a random oracle up to the probability of an inner collision; (c) `PRF_msg`, HMAC-SHA-256 under the secret `SK.prf`, is a random oracle to an adversary who never learns `SK.prf`. For (a), bytes 16 to 31 of the input are zero for the tweakable and grinding hashes, `pk_seed` for both `H_msg` calls, `0x36` repeated for HMAC's inner call, `0x5c` repeated for its outer call, and a fixed half of the tag's digest for a tagged hash, so the kinds are disjoint unless `pk_seed` equals one of those fixed 16-byte strings; that is read from the byte layouts and not proved here, and the separation of the two `H_msg` calls from each other and between the two paths rests on input lengths, which is not checked. (b) and (c) are standard properties of nested hashing and HMAC in the random oracle model, and stating them as VCVio reductions is open |
| The stateful path in the channel game | `channel_shrincs` puts both paths in one game, with both paths' trees built from one `pk_seed` as in SHRINCS. The stateful path's tweakable hash is a concrete function that the six reductions are about, and the stateless path's hashes are random oracles; in SHRINCS both are SHA-256 under different address types, and the game treats them as unrelated. `channel_pq` remains the statement for a rule that accepts only the stateless path |
| P-521's hash | `channel_ecc` uses libp521's typed message and typed challenge oracle, not the byte-level SHA-256 the base layer uses. libp521 also has a byte-level game, `wire_euf_cma` in `lean-vcv/SchnorrEnd.lean`, whose nonces, masks and challenges come from one table separated by labels; that table models libp521's SHAKE256, not SHA-256, and `channel_ecc` is not stated over it. libp521's README lists the bridges it has from the byte verifier to the typed game and the ones it lacks |
| Released signatures | The game counts a spend only on a signature hash the holder never signed. Replaying a signature the holder released, such as broadcasting a revoked commitment, is outside it, and so is a collision between two signature hashes. Those are the turn protocol's and the transaction digest's concerns, not a signature forgery |
| The tie to the ledger | `Ledger.lean` restates `NoReuse` from the ledger model and does not import it. That the restatement matches `ledger_no_leaf_reuse` in [`../lean`](../lean/README.md) is checked by reading both |
| Signer randomness | GXMSS samples each chain's start and the randomizer uniformly, with fresh retries. SHRINCS derives them with a PRF and scans a counter. The stateful bound is for GXMSS's sampling |
| Other tree shapes | Only the balanced FXMSS tree of depth `d` is an instance. SHRINCS's unbalanced tree and other leaf heights are not, and neither is the closing layout `Join(Balanced(d), Unbalanced(c - 1))`, so closing leaves are outside the stateful bound. VCVio's GXMSS, and its `Interval` form, whose fillers are uniform, cover complete trees only. The closing layout's leaves sit at depths 2 to `c` (btclean's `Layout.leafAt`), so an instance needs either a GXMSS over trees of mixed leaf heights, or a decomposition into one complete tree per depth with one shared seed and a reduction for the hashes above the subtrees. The first is a change to VCVio's Merkle reduction; the second needs a multi-component synchronized hybrid and, for the upper hashes, either collision resistance of the 16-byte truncated hash, which a birthday attack breaks in about `2^64` queries, or a new target-collision reduction for those nodes. Neither was attempted here |
| Definitions restated from btclean | The hash, the layouts and the verifiers are restated here. The vectors check them against btclean's fixtures on 8 signatures and BIP 341's on 4 trees, which is evidence and not proof that they agree |
| The revocation key | `channel_revocation` covers BOLT 3's `revocationpubkey`, `B * h1 + P * h2`, as an affine tweak of the revocation basepoint `B`, under these assumptions. `h1` is a unit, which the type of `mu` imposes; that a SHA-256 output read as a scalar is never zero is a property of the hash to a scalar (open point 3), not proved. The forger computes the additive tweak `p * h2`, which needs the per-commitment secret `p`, and the theorem holds for every tweak, but the bound means something only when the tweaks can be computed efficiently, which for `p * h2` is after the counterparty revealed `p`; before that, computing it is a discrete logarithm and the bound is vacuous for those spends, which the game does not exclude. This reading is argued, not proved. And, as for the derived keys, the signed message determines the tweaks, which stands for the signature hash committing to the script that holds the key and is argued, not proved. x-only normalization is not modeled, as for the derived keys |
| Where the tweak comes from | The derived-key scheme reads the tweak from the basepoint and the signed message. That stands for the fact that the signed data fixes the derived key: libp521's byte-level challenge hashes the public key, and a BIP 341 signature hash commits to the script that holds it. The typed game hashes the message only, so the message must carry the tweak; that the wire format makes this so is argued, not proved. The forger computes `tw`, and VCVio does not count running time, so the bound means something only when the tweak can be computed efficiently from the basepoint and the message; in the channel the per-commitment point is public, which is argued, not modeled. The hash from the per-commitment point to the tweak (open point 3) is the parameter `tw`, and the reduction uses no other property of it. The derived key is the full point `P + t • G`; x-only normalization, which negates the key for about half of the tweaks, is not modeled |
| The tie to `PqChain.Know` | The chain package states "only the holder can spend" under the hypotheses `NoForgeryP521` and `NoForgeryShrincs`, and the games here bound the probability that an adversary produces a counterexample to them. The tie is by reading, and it cannot be one Lean statement. The chain package is built with Lean 4.34.1 on btclean and libp521's `lean` package, and this one with Lean 4.36.0 on VCVio, which needs that toolchain. A Lean package imports only modules built by its own toolchain, so neither package can import the other, and no statement can mention both btclean's `Rule` and VCVio's `SignatureAlg`. The chain package does build `../lean` under its own toolchain, and the same could be done for a file that both compile, but such a file could hold only definitions that use neither library, such as the shape `∀ msg sig, verify key msg sig = true → signed msg`. Each package would instantiate it with a different verifier, btclean's byte-level P-521 and SHRINCS verifiers there and the typed verifiers of the games here, and relating those verifiers is the part done by hand. A shared file would add a dependency without removing that step, so there is none. The two hypotheses are also deterministic: read literally they are false of any real scheme, since forgeries exist; what the games bound is the probability that an adversary finds one |
| MuSig2 | No game bounds a forgery under the aggregate key `P_agg` by an adversary who holds the counterparty's key and has a partial-signing oracle for the holder's. libp521 has no unforgeability reduction for MuSig2: its `lean-vcv` bounds aggregate extraction for bounded reads of its byte table (`MuSigRawLive.lean`) and lists unforgeability against malicious cosigners as open (libp521 issue 3). The known proofs reduce to the one-more discrete logarithm problem with rewinding through a forking lemma, which is a project of its own, larger than any reduction here. The hypothesis the channel needs is MuSig2's EUF-CMA for two signers, one honest: an adversary that chooses the other key, opens any number of two-round signing sessions with the honest signer and outputs a signature under the aggregate key on a message no session signed wins with probability at most `ε_MuSig2`. With it, the funding leaves would enter the channel game as `channel_ecc`'s P-521 leaves do, with that term in place of the P-521 one; that composition is not stated |
| Key derivation, the base layer | As in [`../README.md`](../README.md#what-is-not-covered). The game's rule is abstract: a real rule that checks more than the game checks only accepts fewer spends, and that step is argued in prose, not proved against btclean's rule |

## Building it

```sh
export PATH="$HOME/.elan/bin:$PATH"
make vcvio
```

from the repository root, or `lake build` in this directory. The first
build fetches VCVio, libp521 and mathlib and builds VCVio's HashSig library,
which takes a long time; the run made for this page used an existing
`.lake` and built 8284 jobs. `make vcvio` fails if a proof uses `sorry`, and
the axiom audit fails the build if an audited theorem's axioms change.
