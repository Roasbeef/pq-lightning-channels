---
title: The ledger package
type: implementation
updated: 2026-12-15
sources: [ledger/doc.go, ledger/amounts.go, docs/formal/chain/PqGoose/Ledger/Offer.lean, docs/formal/chain/PqGoose/Ledger/Rel.lean, ledger/ledger.go, ledger/restore.go, ledger/harness_test.go, docs/next.md, docs/formal/lean/README.md, docs/formal/lean/PqChannels/Ledger/Bounds.lean]
---

# The ledger package

`ledger` is a value model of one node's state in the turn protocol: the
update log, the two commitments and whose turn it is. An HTLC is an id with a
status, a lock kind and an amount in millisatoshis, a commitment is a height
and a table of them, and a signature is the digest of what it signed plus one
boolean that says whether the ECC half and the PQC half both verified. It
holds no scripts, keys or signatures. The leaf of
`pq_funding_key` that signs a commitment is that
commitment's height ([why](../concepts/commitment-number-is-leaf.md)), so the
ledger keeps no leaf index.

Every method returns a new ledger and a `Step` and leaves its receiver
unchanged; there is no I/O, goroutine or clock. A `Step` says, as plain values,
what must be persisted and then what must be sent. A command the protocol does
not allow returns a `*Refusal` and the unchanged ledger, and a peer message it
does not allow returns a `*Violation`, after which the channel must fail.
Impossible states are made unrepresentable with sealed sums: seven phases
(HoldIdle, Building, Signed, Revoked, WaitIdle, Following, Answered), four
persisted records, and a sealed `SyncPlan` from `Restored.Reestablish`
([reconnection](../concepts/reconnection.md)).

Tests: unit tests, a property harness over random workloads with cuts, crashes
and corrupted signatures that checks the spec's properties after every step
under the same names as the model, and a determinism test. The numbers
(coverage, the harness's run counts, the hand mutation pass) are in
[next.md](../../next.md), which says which were rerun. A hand-written Lean model of the package has invariants proved for every state one node can reach, and was checked against 2137 recorded calls of this code; the scope and limits are in the [Lean README](../../../docs/formal/lean/README.md). The
[state machine](chanfsm.md) is a thin shell around it. P9, forwarding, is not
in it.

**Lock kinds.** Since 2026-12-12 an add carries a `LockKind`, `HashLock` or
`PointLock`, the table keeps it for each entry (`Table.Lock`), and the
canonical string, and so the digest, writes each entry as
`offerer/id=status:lock`. `HashLock` is the zero value, so an add with no
kind set is an HTLC. A value past `PointLock` is not rejected by the ledger:
both nodes would still compute the same digest, and a wire decoder is where
it would be refused. No transition depends on the kind. The tests
`TestLockKindInDigest`, `TestLockKindMixedTable` and
`TestLockKindRestoreAndReplay` pin this. The [PTLCs](../concepts/ptlcs.md)
page says what the point lock is for.

**Amounts.** Since 2026-12-14 an add carries an amount in millisatoshis
(`Update.Amount`), the table keeps it for each entry through its removal
(`Table.Amount`), and the digest writes each entry as
`offerer/id=status:lock:amount`. A ledger holds the channel's opening
balances (`Funding`) and the limits on what each party offers (`Limits`,
with the Lean model's fields `Reserve`, `Minimum`, `MaxAccepted` and
`MaxInFlight`, each per party), from its own point of view; `New` takes both
and the persisted state carries them. `offerOK` in `ledger/amounts.go` is the
Lean model's `offerOk`: an add passes when its amount is positive and at
least the sender's minimum, the sender keeps its reserve, and the sender's
live HTLCs stay within the count and the value in flight, over the node's
own commitment with the turn's updates so far. It runs after the protocol's
own checks, as `execA` runs it after the ledger's step; a local add that
fails it is refused and a received one is a violation, both with
`ErrCannotAfford`. The fee is 0 and no value is chosen: the spec leaves
amounts out. `TestOfferBound` has one case per test of the bound, each
failing when its test is removed (checked by removing each in turn on
2026-12-14), and the two-node harness checks after every step that no
balance is negative and the total is conserved, over random small channels
in `TestHarnessAmounts`. The recorded calls tie this code to `execA` in the
[Lean README](../../formal/lean/README.md#amounts).

Since 2026-12-14 one function of the package is also proved: Goose
translates the package, and `wpOfferOK` in
[the Goose proofs](../../formal/chain/README.md#the-go-code) shows that
`offerOK` returns the Lean model's `offerOk`, through Go triples for
`Table.apply`, `set`, `with`, the sums over a table, `Funding.Balance` and
`covers`. The proof
assumes, for an add, that the sender's balance before it is in [0, 2^64)
and that what it has locked and its live count fit in a uint64. Until
2026-12-15 it assumed instead that the sums `paid` and `out` did not wrap,
which fails once a channel has settled 2^64 millisatoshis, since a table
keeps its fulfilled entries. `offerOK` now reads the sender's balance
through `Funding.Balance`, which is exact modulo 2^64, so the sums may wrap;
`TestOfferBoundWrappedSums` checks an add after `paid` has wrapped and
`out` has not, and fails against the old test. From a table whose balance
is negative, which the Lean model proves unreachable, `Balance` wraps and
`offerOK` would accept an add the model refuses.

Since 2026-12-15 the steps of the whole ledger are proved against the
model too. `LedgerRel` relates the Go `Ledger` struct to the Lean
`Ledger`: both commitments, the turn and its updates, the limits and the
opening balances. `wpNew` shows it holds of a new ledger, and `wpAdd`,
`wpFulfill`, `wpFail`, `wpReceiveUpdate` and `wpReceiveRevocation` show
that each of those methods returns what the model's `execA` returns, the
reason of a refusal or violation included, and keeps the relation. They
take the model's `WF`, the amount bounds and the error variables'
values as hypotheses, so they do not chain over a run of the Go ledger
without carrying the model's invariants across, which is not done. An
add refused and retried at another amount for the same id, and a received
add that replays a held id at another amount, are outside them, since the
model's amounts are one function for the run. `Sign` and `receiveSig` are
not proved: they compute the digest with `fmt.Sprintf` over sorted keys,
and the Go string is not proved to encode the model's digest. `Receive`,
`RequestTurn`, `receiveNoop`, `receiveYield` and `Reestablish` are not
proved either.
