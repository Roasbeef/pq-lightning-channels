---
title: "Spec appendix A: sizes"
type: spec
updated: 2026-12-21
sources: [docs/spec/channel.md, docs/design.md, docs/formal/chain/README.md]
---

# Appendix A. Sizes

Every size table of the specification, with its method. No transaction has
been built. The witness and transaction tables are hand arithmetic on
[document 3](03-transactions-and-scripts.md), done by a script that is not in
the repository; the `commitment_signed` sizes are computed by the [Lean
package on btclean](../formal/chain/README.md) from codecs of the fields.
Sizes are in bytes unless a column says vB.

## 1. Method and assumptions

The witness tables were computed on 2026-12-11 (the PTLC rows on 2026-12-12)
and recomputed on 2026-12-12 with the SHRINCS sizes below. The script was
first run with the earlier sizes, where it gave every figure of the earlier
tables, and then with these. The hybrid funding rows, and every transaction
size that contains one, were replaced on 2026-12-21, when `funding_hybrid`
began to hold `SHA256(P_agg)`: the script is 31 bytes shorter and the witness
carries `P_agg` and its length, 67 bytes, so the witness is 36 bytes longer.
Those figures are the output of the Lean functions named below. The same tables are in the design draft's section
"Witness sizes for each spend". The witness total is the signatures, any other
stack items, the script and the proof, with their length prefixes and the item
count. The vB column is the witness total divided by four, rounded up, so it
leaves out the 41 bytes of the input that are not witness.

A P-521 signature is 132 bytes with no sighash byte counted, and a P-521 key is
66 bytes. A SHRINCS key is 48 bytes. A stateful SHRINCS signature of a
balanced tree of depth *d* is 531 + ceil(*d*/8) + 16*d* bytes, the formula of
the [README](README.md#encodings), which says how it is known. A funding
signature is 854 (depth 20). Each per-commitment HTLC signature on a
second-level transaction, the remote node's and the owner's, is 644 (depth 7).
A fixed key that signs rarely is taken at 548, the smallest stateful signature
(depth 1). A stateless signature is 5,777. `to_self_delay` is a two-byte
number and `cltv_expiry` a three-byte one.

Both HTLC keys are taken at depth 7, a tree of 128 leaves. The signer's key
has one leaf for each HTLC output of the commitment (rule KY8), and the
owner's is sized in advance for the most HTLC outputs its commitment can hold
(rule KY10). Depth 7 serves a commitment of up to 128 HTLC outputs, which
covers the 70 that fit one `commitment_signed` (section 4). With
`max_accepted_htlcs` at its limit of 114 in each direction a commitment can
hold 228, and both keys are then depth 8 and each signature 660 bytes, 16
more. The tables do not use that, because the limit on HTLCs is not decided
(open point 6). Until 2026-12-12 the tables took the owner's signature as 565,
a figure kept from an earlier edition that no rule gives, and the other sizes
as 853 and 645 ([appendix B, resolutions 4 and
5](appendix-open.md#4-resolutions-of-2026-12-12)).

**What Lean computes.** The [Lean package on btclean](../formal/chain/README.md)
restates this method as a function and reproduces every row of sections 2, 3
and 5 from the sizes assumed here (`PqChain.Script.Spec`, `PqChain.Tx.Spec`),
so the arithmetic of the tables is checked. It also computes the sizes of the
transactions its builders return under the base-layer model
(`PqChain.Script.Model`), and those are larger than the tables in two ways,
which the tables do not yet count. A SHRINCS item carries one sighash byte in
the model, as rule BL6 now assumes, so each SHRINCS signature is one byte
longer. A P-521 signature with a sighash flag other than the default is 133
bytes, and rules HT6 and PT13 require such a flag for the remote node's
second-level signature and the owner's PTLC-claim signature. No ECC-leaf
transaction size changes. The largest differences are 3 bytes of witness
(the hybrid second-level spends, 1,896 against 1,899) and 2 vB (open then
force close, stateful: 2,234 against 2,236). The package's README has both
columns for every row. Whether the tables should move to the model's figures
is open, since it depends on the base layer's sighash encoding (open point
1).

## 2. Witness sizes

Funding output. The hybrid rows also carry the 66-byte `P_agg`, which is in the
total and not in the signature column:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| ECC leaf (MuSig2) | 132 | 68 | 33 | 237 | 60 |
| Hybrid leaf, stateful | 1,840 | 137 | 33 | 2,087 | 522 |
| Hybrid leaf, one node stateless | 6,763 | 137 | 33 | 7,010 | 1,753 |
| Hybrid leaf, both stateless | 11,686 | 137 | 33 | 11,933 | 2,984 |

Balance outputs:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| `to_local` after the delay, ECC | 132 | 72 | 65 | 273 | 69 |
| `to_local` after the delay, hybrid | 680 | 122 | 65 | 874 | 219 |
| `to_remote`, ECC | 132 | 68 | 33 | 237 | 60 |
| `to_remote`, hybrid | 680 | 118 | 33 | 838 | 210 |

HTLC spends. The success rows also carry the 32-byte preimage, which is in the
total and not in the signature column:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| Offered, timeout through the HTLC-timeout transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Offered, timeout through the HTLC-timeout transaction, hybrid | 1,552 | 236 | 97 | 1,896 | 474 |
| Offered, success by the remote, ECC | 132 | 107 | 97 | 373 | 94 |
| Offered, success by the remote, hybrid | 680 | 157 | 97 | 974 | 244 |
| Received, success through the HTLC-success transaction, ECC | 264 | 175 | 97 | 574 | 144 |
| Received, success through the HTLC-success transaction, hybrid | 1,552 | 275 | 97 | 1,970 | 493 |
| Received, timeout by the remote, ECC | 132 | 73 | 97 | 306 | 77 |
| Received, timeout by the remote, hybrid | 680 | 123 | 97 | 907 | 227 |
| Second-level output after the delay, ECC | 132 | 72 | 65 | 273 | 69 |
| Second-level output after the delay, hybrid | 680 | 122 | 65 | 874 | 219 |

Revocation spends. The hybrid rows also carry the 32-byte per-commitment
secret:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| `to_local`, ECC | 132 | 68 | 65 | 269 | 68 |
| `to_local`, hybrid | 680 | 153 | 65 | 938 | 235 |
| HTLC output, ECC | 132 | 68 | 65 | 269 | 68 |
| HTLC output, hybrid | 680 | 153 | 65 | 938 | 235 |
| Second-level output, ECC | 132 | 68 | 65 | 269 | 68 |
| Second-level output, hybrid | 680 | 153 | 65 | 938 | 235 |

Spends by a node that has lost a fixed key's counter. The SHRINCS signature is
stateless, 5,777 bytes, so each row is one 132-byte P-521 signature and one
stateless signature. The revocation and success rows also carry their 32-byte
secret or preimage:

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| `to_local` after the delay, hybrid, stateless | 5,909 | 122 | 65 | 6,103 | 1,526 |
| `to_local` revocation, hybrid, stateless | 5,909 | 153 | 65 | 6,167 | 1,542 |
| `to_remote`, hybrid, stateless | 5,909 | 118 | 33 | 6,067 | 1,517 |
| Offered, success by the remote, hybrid, stateless | 5,909 | 157 | 97 | 6,203 | 1,551 |
| Received, timeout by the remote, hybrid, stateless | 5,909 | 123 | 97 | 6,136 | 1,534 |
| Second-level output after the delay, hybrid, stateless | 5,909 | 122 | 65 | 6,103 | 1,526 |

Each of these inputs is over 1,000 virtual bytes on its own. A node restored
from a backup sweeps `to_remote` this way after its peer force closes, so while
only hybrid leaves work it cannot use `to_remote` as the child that pays for
the version 3 commitment. This is the constraint of open point 14 (rule FC4) in
a second place.

## 3. Transaction sizes

These add up whole transactions, in virtual bytes, from the witness sizes of
section 2. They are arithmetic, computed on 2026-12-11, and are in the
specification only. They were recomputed on 2026-12-12 with the witness sizes,
and the rows with a hybrid funding spend again on 2026-12-21.

Every output of the new type is 43 bytes (a value, a length and a 34-byte
script under rule BL1), every input is 41 bytes plus its witness, the anchor
output is 13 bytes, and a transaction has 10 bytes of version, counts and
locktime and 2 witness bytes of marker and flag. A wallet input is taken to
have the same tree as `to_remote`, one P-521 leaf and one hybrid leaf, which
the base-layer proposal does not fix. The funding transaction has two wallet
inputs and two outputs, the funding output and change. The commitment has no
HTLC outputs. Each sweep is its own transaction with one input and one output.
The three columns are: every spend through an ECC leaf, every spend through a
hybrid leaf with stateful SHRINCS signatures (854 bytes for the funding key,
548 for any other), and every spend through a hybrid leaf with stateless ones.

| Transaction | Inputs and outputs | ECC leaves | Hybrid, stateful | Hybrid, stateless |
|---|---|---:|---:|---:|
| Funding | 2 wallet inputs, funding output and change | 297 | 598 | 3,212 |
| Cooperative close | funding input, 2 outputs | 197 | 660 | 3,121 |
| Commitment, no HTLCs | funding input, `to_local`, `to_remote`, anchor | 210 | 673 | 3,134 |
| Fee-paying child | anchor and 1 wallet input, 1 output | 195 | 346 | 1,653 |
| `to_local` sweep after the delay | 1 input, 1 output | 163 | 313 | 1,621 |
| `to_remote` sweep | 1 input, 1 output | 154 | 304 | 1,612 |

Over the life of a channel:

| Path | ECC leaves | Hybrid, stateful | Hybrid, stateless |
|---|---:|---:|---:|
| Open, then cooperative close | 494 | 1,258 | 6,333 |
| Open, then force close | 1,019 | 2,234 | 11,232 |
| Force close alone: commitment, child and both sweeps | 722 | 1,636 | 8,020 |

The stateless column is a worst case, a node that has lost every counter, and
not an expected path. A cooperative close in which one node signs statelessly
and the other statefully is 1,890. The stateless fee-paying child, at 1,653,
is over the 1,000 virtual byte limit on the child of a version 3 transaction
(open point 14).

## 4. The size of `commitment_signed`

The fields are those of [document 2, section
6](02-funding-and-messages.md#6-commitment_signed), and what each signature
covers is in [document 3, section
7](03-transactions-and-scripts.md#7-what-is-signed-on-each-update). These
sizes are computed by the Lean package from codecs of the fields, with an
854-byte commitment signature and 644-byte HTLC signatures, and are theorems in
[`Sizes.lean`](../formal/chain/PqChain/Wire/Sizes.lean) about those
encodings.

| Figure | Lean |
|---|---|
| Each HTLC adds 910 bytes (two P-521 signatures, a two-byte length and a 644-byte SHRINCS signature), and a message with *n* HTLCs is 1,424 + 910*n* bytes for *n* from 2 to 101. | `csLen_htlcs`, `htlc_step` |
| A message with no HTLC is 1,418 bytes and with one is 2,330, because a TLV length takes one byte below 253 and three from 253 on. | `csLen_zero`, `csLen_one` |
| 70 HTLCs take 65,124 bytes and 71 take 66,034, so a 65,535-byte message holds 70. | `htlc_capacity` |
| For any size of commitment signature and of HTLC signature the message has the same form, so a funding key of another depth changes the constant and not the method. | `csLen_htlcs_general` |
| With stateless HTLC signatures each HTLC adds 6,043 bytes and the message holds 10. | `csLen_stateless`, `stateless_capacity` |

The earlier design, with one P-521 signature for each HTLC, gave roughly 80 and
11. The size of any message from its fields is `CommitmentSigned.encode_length`
in [`CommitmentSigned.lean`](../formal/chain/PqChain/Wire/CommitmentSigned.lean).
The figures count the message's two-byte type, as the 65,535-byte transport
limit does.

## 5. PTLCs

Witness sizes for the PTLC spends of [document 4](04-ptlcs.md#54-witnesses),
by the method of section 1. They are arithmetic, computed on 2026-12-12 by a
script that is not in the repository, and recomputed with the sizes of section
1. The script reproduces the 502, 1,896 and 574 of section 2 for the matching
HTLC rows. A completed pre-signature is a
132-byte signature. No witness carries a preimage.

| Spend | Signatures | Script | Proof | Witness total | vB |
|---|---:|---:|---:|---:|---:|
| Offered, timeout through the PTLC-timeout transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Offered, timeout through the PTLC-timeout transaction, hybrid | 1,552 | 236 | 97 | 1,896 | 474 |
| Offered, claim through the PTLC-claim transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Offered, claim through the PTLC-claim transaction, hybrid | 812 | 186 | 97 | 1,103 | 276 |
| Offered, claim, hybrid, remote node stateless | 6,041 | 186 | 97 | 6,332 | 1,583 |
| Received, success through the PTLC-success transaction, ECC | 264 | 136 | 97 | 502 | 126 |
| Received, success through the PTLC-success transaction, hybrid | 1,552 | 236 | 97 | 1,896 | 474 |
| Received, timeout by the remote, ECC | 132 | 73 | 97 | 306 | 77 |
| Received, timeout by the remote, hybrid | 680 | 123 | 97 | 907 | 227 |

Against the HTLC rows of section 2: the remote node's claim of an offered PTLC
costs more than its success spend of an offered HTLC (502 against 373 through
the ECC leaf, 1,103 against 974 through the hybrid leaf), because it carries a
second signature in place of a preimage. The owner's success spend of a
received PTLC costs less (502 against 574, and 1,896 against 1,970), because
the script has no hash check and the witness no preimage.

In `commitment_signed`, a PTLC that the receiver of the message offered adds
910 bytes, as an HTLC does. A PTLC the sender offered adds 912, since its two
P-521 entries are pre-signatures, and 266 more for its two claim
pre-signatures, 1,178 in all. The two claim fields add 8 bytes of type and
length when they are present, so a message with *b* PTLCs the sender offered
is 1,432 + 1,178*b* bytes for *b* from 2 to 101: 54 take 65,044 bytes and 55
take 66,222. A 65,535-byte message holds 70 PTLCs that the receiver offered,
or 54 that the sender offered. These are computed by the Lean package
(`sender_ptlc_step`, `claim_step`, `csLen_sender_ptlcs`), where the count of
54 is the theorem `sender_ptlc_capacity`; a PTLC the receiver offered has
entries of the same kind as an HTLC, so the theorems of section 4 cover it.
