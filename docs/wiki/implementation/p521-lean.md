---
title: P-521 in the Lean package, from libp521
type: implementation
updated: 2026-12-14
sources: [docs/formal/chain/README.md, docs/formal/chain/lakefile.toml, docs/formal/chain/PqChain/Ecc/Verify.lean, docs/formal/chain/PqChain/Ecc/Adaptor.lean, docs/formal/chain/PqChain/Ecc/Ptlc.lean, docs/formal/chain/PqChain/Ecc/Derive.lean, docs/formal/chain/PqChain/Ecc/MuSig.lean, docs/formal/chain/PqChain/Ecc/Tests.lean, docs/spec/02-funding-and-messages.md]
---

# P-521 in the Lean package, from libp521

`PqChain.Ecc` is the layer of the [Lean package on
btclean](../../formal/chain/README.md#p-521-from-libp521-verification-adaptor-signatures-musig2-and-keys)
that takes P-521 from libp521's Lean package. Before it, the base-layer
rule's P-521 verifier was a parameter with no implementation, the adaptor
scheme of [PTLCs](../concepts/ptlcs.md) was an interface whose laws were
hypotheses, the [funding key](../concepts/funding-tree.md) was one P-521 key,
and none of the [key derivation](../concepts/keys-per-state.md) was modelled.
Nothing in it says the channel is secure: libp521's constructions are drafts
with no security proof, P-521 is not post-quantum, and SHRINCS is still a
parameter.

libp521 is a Lake dependency pinned to a commit of its `main` branch. It
uses the same Lean toolchain and mathlib as the package, so it is built
unchanged, and the pin moves only to a commit where that still holds.

| Part | What it holds | How it is known |
|---|---|---|
| Verification | `Ecc.verify`, libp521's verifier on byte lists, as the rule's `verifyP521` | the layers above are stated for any rule, so their theorems hold for this one |
| Adaptor signatures | libp521's scheme as an instance of the adaptor interface, with its three laws proved, and the PTLC claim and success theorems for it | Lean theorems |
| MuSig2 | the funding key as libp521's aggregate of the two funding keys (FO1, FO2), and the nonce flow of KY12 and KY13 over libp521's session functions, for one node | Lean theorems; not model checked |
| Key derivation | KY1 to KY3 and BOLT 3's shachain, with the hash to a 521-bit scalar as a parameter; the revocation private key from both secrets; when two keys of a tree differ | Lean theorems, and BOLT 3's five shachain vectors as checks |
| One channel | derived keys and real P-521 signatures: MuSig2 funding spends, a revocation spend, a PTLC claim whose scalar is extracted, and refusals of changed witnesses | Lean `#guard` checks |

The hash to a scalar and the nonce seed derivation are open point 3 of
[appendix B](../../spec/appendix-open.md#2-open-points). They are
parameters, so every theorem holds whatever is chosen; the checks fix test
instances built from SHA-256 only to run.

What the layer leaves out is listed in the package README under "What this
layer does not do": SHRINCS and its keys (KY4 to KY11, which since
2026-12-14 are in `PqChain.Shrincs.Keys`; `commitKeysOf` feeds the generated
HTLC keys to this layer's `commitKeys`), the unforgeability that the PTLC theorems take as a hypothesis, and
composing libp521's reductions with this package. The exchange of nonces
between the two nodes, over the wire codecs, is in `PqChain.Pair.Nonces`
([Two nodes](../../formal/chain/README.md#two-nodes)), since 2026-12-14. The MuSig2 questions that
are still open for the Go code are on the [open
questions](../open-questions.md) page.
