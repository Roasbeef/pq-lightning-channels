# Delving Bitcoin topic 3338, the base-layer proposal

Pointer, not a copy.

- Source: https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338,
  a design for a new output type that commits to the root of a Merkle tree
  of scripts, with no key path and two leaf versions (PQC and ECC).
- Read: all seven posts as of 2026-12-08 00:47 UTC (docs/design.md, as
  written; the date is a day after the design draft's own date of
  2026-12-07, and the repository does not explain the difference, most
  likely a UTC against local time).
- Not read: anything posted later. There is no BIP text for the proposal, so
  every script and leaf hash in this repository is an assumption about it.
- Where it is used: docs/design.md, "What the base layer gives us", and the
  open questions on what the new script offers and on MuSig2 for P-521.
