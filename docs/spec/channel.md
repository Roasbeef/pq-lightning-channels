# The channel: keys, outputs, transactions and messages (moved)

This document was split on 2026-12-12 into the documents listed in the
[README](README.md), with every rule identifier unchanged. This page is kept so
that links to the old path still resolve. Open point 17.*n* is now open point
*n* of [appendix B](appendix-open.md#2-open-points).

| Old section | New place |
|---|---|
| Preamble, 1 Sources | [README](README.md#sources) |
| 2 Design overview | [document 3, section 1](03-transactions-and-scripts.md#1-overview) |
| 3 Feature bits and channel type (FB) | [document 2, section 1](02-funding-and-messages.md#1-feature-bits-and-channel-type) |
| 4.1 to 4.3 The base layer (BL) | [document 3, section 2](03-transactions-and-scripts.md#2-the-base-layer) |
| 4.4 Signature schemes and encodings | [README, encodings](README.md#encodings) |
| 4.5 Nonces | [README, nonces](README.md#nonces) |
| 5 Keys (KY) | [document 2, section 2](02-funding-and-messages.md#2-keys) |
| 6 The funding output (FO) | [document 3, section 3](03-transactions-and-scripts.md#3-the-funding-output) |
| 7 Commitment transaction (CT, HT1 to HT3) | [document 3, section 4](03-transactions-and-scripts.md#4-the-commitment-transaction) |
| 8 Second-level HTLC transactions (HT4 to HT7) | [document 3, section 5](03-transactions-and-scripts.md#5-second-level-htlc-transactions) |
| 9.1 to 9.3 Witnesses | [document 3, section 6](03-transactions-and-scripts.md#6-witnesses) |
| 9.4, 9.5 Sizes | [appendix A, sections 1 to 3](appendix-sizes.md) |
| 10.1 TLV types | [document 2, section 4](02-funding-and-messages.md#4-tlv-types) |
| 10.2 to 10.5 Funding flow (MO, MF, MR) | [document 2, section 5](02-funding-and-messages.md#5-channel-establishment) |
| 10.6 `commitment_signed` (MC) | [document 2, section 6](02-funding-and-messages.md#6-commitment_signed) |
| 10.7 `revoke_and_ack` (MV) | [document 2, section 7](02-funding-and-messages.md#7-revoke_and_ack) |
| 10.8 `channel_reestablish` (ME) | [document 2, section 8](02-funding-and-messages.md#8-channel_reestablish) |
| 11 What is signed on each update (SG) | [document 3, section 7](03-transactions-and-scripts.md#7-what-is-signed-on-each-update); the sizes in [appendix A, section 4](appendix-sizes.md#4-the-size-of-commitment_signed) |
| 12 The commitment number as the leaf index (LF) | [document 2, section 3](02-funding-and-messages.md#3-the-commitment-number-as-the-leaf-index) |
| 13 Cooperative close (CL) | [document 2, section 9](02-funding-and-messages.md#9-cooperative-close) |
| 14 Force close and fee bumping (FC) | [document 3, section 8](03-transactions-and-scripts.md#8-force-close-and-fee-bumping) |
| 15 ECC leaves enabled and disabled (MD) | [document 3, section 9](03-transactions-and-scripts.md#9-ecc-leaves-enabled-and-disabled) |
| 16 Provisional choices | [appendix B, section 1](appendix-open.md#1-provisional-choices) |
| 17 Open points | [appendix B, section 2](appendix-open.md#2-open-points) |
| 18 Rule map | the rule map at the end of documents 2, 3 and 4 |
| 19 PTLCs (PT) | [document 4](04-ptlcs.md); 19.6 and 19.7's sizes in [appendix A, section 5](appendix-sizes.md#5-ptlcs) |
