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
| [`PqVcv/Channel/TwoPath.lean`](PqVcv/Channel/TwoPath.lean) | The channel game for a holder with two schemes, an ordinary one `X` and a synchronized one `Y`, both checked by the rule. `channel_reduction_two`: the advantage is at most the EUF-CMA advantage of the named forger `reductionX` against `X`, plus the synchronized EUF advantage of the named forger `reductionY` against `Y`, plus the collision finder's probability, given the hypothesis `KeygenSwap` that the runtime does not distinguish the order of the two key generations | Whatever runtime the schemes' oracles have |
| [`PqVcv/Channel/RomSync.lean`](PqVcv/Channel/RomSync.lean) | A synchronized scheme over uniform sampling, played in the random oracle model, against `adv`, wins exactly as often as in the standard model against `romSim adv`, which answers the hash queries itself by lazy sampling (`strongUnforgeableAdvantage_romSim`); `romSim adv` makes as many signing queries as `adv` (`signingQueryBound_romSim`) | Random oracle to standard model |
| [`PqVcv/Channel/Budget.lean`](PqVcv/Channel/Budget.lean) | The channel adversary's query budgets carry to the two forgers of `TwoPath` | None (query counting) |
| [`PqVcv/Channel/Shrincs.lean`](PqVcv/Channel/Shrincs.lean) | `channel_shrincs`: the two-path game with SHRINCS's stateless path as `X` and its stateful path as `Y`, so a rule whose SHRINCS check accepts either path. The synchronized oracle answers only the first request at each leaf, which is rule LF1. `KeygenSwap` is proved for this instance (`keygenSwap_rom`) | Random oracle for the stateless path; standard model for the stateful path |
| [`PqVcv/Channel/Keys.lean`](PqVcv/Channel/Keys.lean) | The product `power X N` of `N` independent keys of a scheme, which signs `(i, m)` under the `i`-th key. `unforgeableAdvantage_power_le`: an adversary against it forges with probability at most the sum over `i` of the EUF-CMA advantages of the named forgers `embed X i adv`, given the hypothesis `Resample`. `channel_power` composes this with `channel_reduction` | Random oracle |
| [`PqVcv/Security.lean`](PqVcv/Security.lean) | The axiom audit: 52 theorems are checked to use only `propext`, `Classical.choice` and `Quot.sound` | None |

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
every pair of public keys:

```text
channelAdvantage X Y r adv ≤ securityBound(SHRINCS stateless parameters, 256^16, 2, 1, qh, qs)
  + fxmssTerm d K qf (romSim (reductionY X r adv))
  + Pr[collisionFinder X Y r adv finds a SHA-256 collision]
```

`fxmssTerm d K qf` is the right-hand side of `fxmss_bound` at `qf` signing
requests: `reductionBound d 4 32` of the six advantages above, built from
the stateful forger with its random oracles simulated. The first term is
`stateless_bound` applied to the stateless forger `reductionX`.

`channel_power`, random oracle model. For a rule over `N` independent keys of
a scheme `X`, given `Resample`:

```text
channelAdvantage r adv ≤ Σ_{i < N} Adv^EUF-CMA_X(embed X i (reduction r adv)) + Pr[collisionFinder r adv finds a SHA-256 collision]
```

The sum has `N` terms. Each is the advantage of a different forger, which
also draws `N` key pairs and signs at the other indices, so reading it as a
loss of a factor of `N` bounds each term by the best advantage of a forger
with that extra work.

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
| One SHA-256 for all oracles | The stateless bound treats the tweakable hash, `H_msg` and `PRF_msg` as three independent random oracles. SHRINCS builds all three, and the tagged hashes of the tree, from one SHA-256: `H_msg` with MGF1 and `PRF_msg` with HMAC, each of which makes several SHA-256 calls. VCVio replaces typed random oracles by one random oracle when each typed query is a single query of that oracle at an injective encoding, truncated, and the encodings of different typed oracles are disjoint (`RandomOracleEncoding` in `RandomOracle/Encoded.lean`, `RandomOracleRouting.evalDist_route_sum` in `RandomOracle/Routing.lean`). Using it here assumes that each of the three oracles is one SHA-256 query at an encoding that no other oracle and no tagged hash of the tree uses. `H_msg` and `PRF_msg` are not single queries, so that step also needs MGF1 and HMAC over a random oracle to behave as random oracles, which is not proved here. The collision term is about SHA-256 itself |
| The stateful path in the channel game | `channel_shrincs` puts both paths in one game. The two paths' keys are drawn independently there, while SHRINCS derives both trees from one `pk_seed`, so an attack through the shared seed is not covered. The stateful path's tweakable hash is a concrete function that the six reductions are about, and the stateless path's hashes are random oracles; in SHRINCS both are SHA-256 under different address types, and the game treats them as unrelated. `channel_pq` remains the statement for a rule that accepts only the stateless path |
| P-521's hash | `channel_ecc` uses libp521's typed message and typed challenge oracle, not the byte-level SHA-256 the base layer uses. libp521 also has a byte-level game, `wire_euf_cma` in `lean-vcv/SchnorrEnd.lean`, whose nonces, masks and challenges come from one table separated by labels; that table models libp521's SHAKE256, not SHA-256, and `channel_ecc` is not stated over it. libp521's README lists the bridges it has from the byte verifier to the typed game and the ones it lacks |
| Released signatures | The game counts a spend only on a signature hash the holder never signed. Replaying a signature the holder released, such as broadcasting a revoked commitment, is outside it, and so is a collision between two signature hashes. Those are the turn protocol's and the transaction digest's concerns, not a signature forgery |
| The tie to the ledger | `Ledger.lean` restates `NoReuse` from the ledger model and does not import it. That the restatement matches `ledger_no_leaf_reuse` in [`../lean`](../lean/README.md) is checked by reading both |
| Signer randomness | GXMSS samples each chain's start and the randomizer uniformly, with fresh retries. SHRINCS derives them with a PRF and scans a counter. The stateful bound is for GXMSS's sampling |
| Other tree shapes | Only the balanced FXMSS tree of depth `d` is an instance. SHRINCS's unbalanced tree and other leaf heights are not |
| Definitions restated from btclean | The hash, the layouts and the verifiers are restated here. The vectors check them against btclean's fixtures on 8 signatures and BIP 341's on 4 trees, which is evidence and not proof that they agree |
| Several keys per game | `channel_power` covers keys drawn independently, with the hypothesis `Resample`: the `i`-th key is distributed as a key drawn first, independent of the others. `Resample` is not proved for any scheme here. The channel's P-521 keys other than the funding key are derived per commitment from basepoints and per-commitment points (KY1, KY2) by public tweaks: they are not independent, and no game here covers them. A reduction from a derived key to its basepoint would need laws of the tweak for libp521's Schnorr signatures, which are not stated. The hash from the per-commitment point to the 521-bit tweak (open point 3) is argued, not proved, not to need a random oracle for that step, since the reduction would see the public tweak; no such reduction is written |
| Key derivation, MuSig2, the base layer | As in [`../README.md`](../README.md#what-is-not-covered). The game's rule is abstract: a real rule that checks more than the game checks only accepts fewer spends, and that step is argued in prose, not proved against btclean's rule |

## Building it

```sh
export PATH="$HOME/.elan/bin:$PATH"
make vcvio
```

from the repository root, or `lake build` in this directory. The first
build fetches VCVio, libp521 and mathlib and builds VCVio's HashSig library,
which takes a long time; the run made for this page used an existing
`.lake` and built 8274 jobs. `make vcvio` fails if a proof uses `sorry`, and
the axiom audit fails the build if an audited theorem's axioms change.
