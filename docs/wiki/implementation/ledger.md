---
title: The ledger package
type: implementation
updated: 2026-12-14
sources: [ledger/doc.go, ledger/ledger.go, ledger/restore.go, ledger/harness_test.go, docs/next.md, docs/formal/lean/README.md, docs/formal/lean/PqChannels/Ledger/Bounds.lean]
---

# The ledger package

`ledger` is a value model of one node's state in the turn protocol: the
update log, the two commitments and whose turn it is. An HTLC is an id with a
status, a commitment is a height and a table of statuses, and a signature is
the digest of what it signed plus one boolean that says whether the ECC half
and the PQC half both verified. It holds no amounts, scripts, keys or
signatures, and it applies no bound on what a node offers; the Lean model
adds amounts and BOLT 2's bound as a layer over its steps, outside the Go
code ([Lean README](../../formal/lean/README.md#amounts)). The leaf of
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
[next.md](../../next.md), which says which were rerun. A hand-written Lean model of the package has invariants proved for every state one node can reach, and was checked against 1738 recorded calls of this code; the scope and limits are in the [Lean README](../../../docs/formal/lean/README.md). The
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
