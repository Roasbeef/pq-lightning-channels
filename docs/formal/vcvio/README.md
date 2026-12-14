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
| [`PqVcv/Security.lean`](PqVcv/Security.lean) | The axiom audit: 38 theorems are checked to use only `propext`, `Classical.choice` and `Quot.sound` | None |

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
| One SHA-256 for all oracles | The stateless bound treats the tweakable hash, `H_msg` and `PRF_msg` as three independent random oracles. SHRINCS builds all three, and the tagged hashes of the tree, from one SHA-256. The collision term is about SHA-256 itself |
| The stateful path in the channel game | `fxmss_bound` is in VCVio's synchronized game, which has a history per epoch. The channel game takes a scheme with an ordinary signing oracle, so `channel_pq` uses the stateless path only: it stands for a rule whose SHRINCS check accepts only stateless signatures. SHRINCS's verifier accepts either path, so a forged stateful signature is a spend the real rule accepts and `channel_pq` does not count. A forgery on the stateful path is bounded by `fxmss_bound` alone, in its own game, not by a channel theorem |
| P-521's hash | `channel_ecc` uses libp521's typed message and typed challenge oracle, not the byte-level SHA-256 the base layer uses. libp521's README lists the bridges it has from the byte verifier to this game and the ones it lacks |
| Released signatures | The game counts a spend only on a signature hash the holder never signed. Replaying a signature the holder released, such as broadcasting a revoked commitment, is outside it, and so is a collision between two signature hashes. Those are the turn protocol's and the transaction digest's concerns, not a signature forgery |
| The tie to the ledger | `Ledger.lean` restates `NoReuse` from the ledger model and does not import it. That the restatement matches `ledger_no_leaf_reuse` in [`../lean`](../lean/README.md) is checked by reading both |
| Signer randomness | GXMSS samples each chain's start and the randomizer uniformly, with fresh retries. SHRINCS derives them with a PRF and scans a counter. The stateful bound is for GXMSS's sampling |
| Other tree shapes | Only the balanced FXMSS tree of depth `d` is an instance. SHRINCS's unbalanced tree and other leaf heights are not |
| Definitions restated from btclean | The hash, the layouts and the verifiers are restated here. The vectors check them against btclean's fixtures on 8 signatures and BIP 341's on 4 trees, which is evidence and not proof that they agree |
| Several keys per game | Each game embeds one holder key. A channel has several keys per party; for independent keys a game with many keys loses a factor of their number in the usual way, which is not proved here, and the channel's keys are derived from basepoints with public tweaks, which no game here covers |
| Key derivation, MuSig2, the base layer | As in [`../README.md`](../README.md#what-is-not-covered). The game's rule is abstract: a real rule that checks more than the game checks only accepts fewer spends, and that step is argued in prose, not proved against btclean's rule |

## Building it

```sh
export PATH="$HOME/.elan/bin:$PATH"
make vcvio
```

from the repository root, or `lake build` in this directory. The first
build fetches VCVio, libp521 and mathlib and builds VCVio's HashSig library,
which takes a long time; the run made for this page used an existing
`.lake` and built 8262 jobs. `make vcvio` fails if a proof uses `sorry`, and
the axiom audit fails the build if an audited theorem's axioms change.
