# Handoff for the whole stack

Baseline: 2026-12-07. This page covers all four repositories of the
post-quantum Lightning work, because the next steps cross them. Each
repository's own `docs/next.md` has the detail for that repository; for
this one it is [next.md](next.md). The repositories sit side by side
under one directory, and the commands below assume that.

> Update of 2026-12-07, after step C2 below began: the channels row and the
> C2 step are out of date. The channels repository now also has a state
> machine, SHRINCS and commitment signature packages and a P model, and the
> simulation test and the replay bridge are merged on branch `c2`. [next.md](next.md)
> is the current handoff for it; the rest of this page is as written.

## Where the trees are

| Repo | Visibility | HEAD on origin/main | Gates rerun before the push |
| --- | --- | --- | --- |
| pq-sphinx | public | 4c390a4 | `make check`, `make lean` pass (P-521 DHKEM merged as PR 2) |
| pq-bolt-noise | private | fe3be1b | `make check` exit 0, 99.7% coverage; `make proverif` 8 of 8 as expected |
| pq-lightning-gossip | private | 3052ce0 | `make check` exit 0 (docs only) |
| pq-lightning-channels | private | 2c5fe16, plus the commit that adds this page | `make check` exit 0, 96.7% ledger coverage; `tla/check.sh` exit 0 |

All four working trees were clean after the last push. CI not checked
(none of the siblings has any). Each sibling has its own docs/next.md
with detail; read it before working there.

What exists: pq-bolt-noise has the pqXK four-act Machine, vectors, fuzz
targets and a ProVerif model. pq-lightning-channels has the turn-protocol
spec, a PlusCal model with six mutants, and the `ledger` value model; no
scripts, transactions or signatures. pq-lightning-gossip has a
message-level spec, two ADRs and a size script; no code.

None of the three sibling stages has had an independent review. Nothing
about any of them is proven.

## Owner rulings (do not relitigate)

1. Repo names as above. The siblings stay private and nothing is posted
   to GitHub issues, Delving or the BOLTs repo; the owner writes those.
2. Channels start from BOLTs PR 1330 (zero-fee v3 taproot) with turn
   taking from PR 867. No commitment_signed out of turn, no update_fee.
3. No identity leaf. The funding keys sign the channel announcement over
   the revealed leaves, as PR 1371 does with `merkle_root_hash`.
4. The funding tree has three leaves: P-521 MuSig2, SHRINCS two-of-two,
   and a combined leaf. (Replaced on 2026-12-11 by a two-leaf tree, the
   MuSig2 leaf and a hybrid leaf, with no leaf spent by SHRINCS alone; see
   pq-lightning-channels' docs/next.md.)
5. The commitment number is the stateful leaf index of the funding key.
   No separate counter. A tree still covers a fixed number of commitments
   (about a million at depth 20), then splice or sign statelessly.
6. Noise learns peer keys from gossip. The existing network bootstraps,
   also in the P-521 phase. Only the never-announced node reached by URI
   is uncovered.
7. Gossip may ship P-521 only first, with the PQ signatures layered on
   later. The spec stays signature-agile.
8. The channel state machine builds on lnd PR 11229's protofsm API. Only
   the core channel state machine is wanted, as a reference. Verification
   uses P and PlusCal.

Rulings 3, 4 and 5 were not applied to any repo when this page was
written. pq-lightning-channels and pq-lightning-gossip have since applied
them (steps C1b and G2 below), in commits not pushed when this was
revised; each one's docs/next.md lists them as rulings.

## What to do next, in order

1. **C1b, channels rework** (pq-lightning-channels). Three-leaf funding
   tree and no identity leaf in docs/design.md; remove the separate leaf
   counter from docs/spec/01-turn-protocol.md (rule S2, section 11),
   tla/TurnProtocol.tla and ledger/, restating NoLeafReuse over
   commitment numbers; rewrite design.md's stateful-signing text. That
   repo's docs/next.md listed this as step 0. Done when `make check` and
   `tla/check.sh` exit 0 and the mutants are still refuted. Applied on
   2026-12-07.
2. **G2, gossip rework** (pq-lightning-gossip). Remove the identity leaf
   from docs/spec/pq-gossip.md, scripts/sizes.py, docs/signatures.md and
   docs/next.md; supersede ADR-001 with a new ADR; drop the stated
   requirement on pq-bolt-noise (ruling 6). Done when `make check` exits
   0 and `grep -ri "identity leaf\|identity_salt" docs/spec` finds
   nothing.
3. **C2, channels stage 2.** protofsm state machine over `ledger`, a
   transition-table test, a deterministic simulation test, P models with
   one counterexample profile per TLA+ mutant and a replay bridge. Write
   the brief from the ledger's real API after C1b lands. The lnd
   templates are local branches chanfsm-ledger, chanfsm-actor,
   chanfsm-dst, chanfsm-pmodel (read-only).
4. **One independent review per sibling repo**, report only, then
   disposition. Then update each repo's docs/next.md.

C1b and G2 touch different repos and can run at the same time. C2 waits
for C1b.

## Deliberately open (owner decisions)

- Mandatory KEM suite and max_hops; one static KEM key or two; node URI
  format.
- `max_accepted_htlcs` for the PQ channel type against batching
  commitment_signed (one message fits about 80 HTLCs stateful, 11
  stateless).
- Whether `init` alone may ride in the responder's act four flight, which
  the ProVerif model shows is not forward secret against an attacker who
  impersonated the initiator.
- Fee bumping in PQ-only mode: a stateless SHRINCS input is about 1,444
  vB against the 1,000 vB v3 child limit. The owner is to raise it on
  Delving.
- Whether an idle turn holder should yield unasked (interim: no; latency
  not measured).
- The gossip node key has no commitment number to act as its stateful
  counter, so the durable-counter concern still stands there.

## Known gaps in what was verified

- Channels liveness is checked only at one HTLC id per node; the model
  has no malicious peer; forwarding (P9) and data-loss recovery are not
  in the ledger.
- The noise paper was read from the authors' copy, not the eprint PDF.
- The base-layer proposal has no BIP text; every script and leaf-hash
  detail in channels and gossip is an assumption.

## Gates and hazards

| Repo | Gates |
| --- | --- |
| pq-sphinx | `make check`, `make lean`, `make sizes` |
| pq-bolt-noise | `make check`, `make proverif` |
| pq-lightning-channels | `make check` (about 100 s under `-race`), `tla/check.sh` (about 3.5 minutes, needs a JDK newer than 1.8) |
| pq-lightning-gossip | `make check` |

Two hazards cost time in this body of work. When work in two repositories
runs at the same time, each needs its own scratch directory: a mutation
script from the channels work was once run by the noise work and left one
mutation in `ledger/ledger.go`, which a failing test caught. And `go`,
`git push` and `gh` can fail with TLS errors inside a sandbox; rerun the
one command outside it.
