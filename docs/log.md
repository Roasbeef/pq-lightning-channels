# Log

Append-only. Newest entries at the bottom. Entry headings follow
`## [YYYY-MM-DD] kind | Title`, with kind one of `ingest`, `query`, `lint`
or `change`. `grep "^## \[" docs/log.md | tail -5` shows the last five.

## [2026-12-07] ingest | BOLTs PR 867, option_simplified_update

Read the full diff with `gh pr diff 867 -R lightning/bolts` and the review
thread (one comment, from the author, asking for a revival). Read BOLT 2's
`channel_reestablish` counters for the reconnection rules, and the lnd
`chanfsm` ledger on branch `chanfsm-ledger` (`ledger.go`, `restore.go`,
`reestablish.go`, `ledger_test.go`) and the package README on
`chanfsm-actor` for the shape of the code. Found that PR 867's reconnection
test, read with BOLT 2's definitions, is true for both nodes at rest, and
that BOLT 2's counters cannot tell the other node that a turn is
unfinished when the holder's `commitment_signed` was never received.

## [2026-12-07] change | Stage one: turn protocol spec, TLA+ model, ledger

Added `docs/spec/turn-protocol.md` (rules G, U, C, R, N, S, E; properties
P1 to P9; nine open points settled; a rule map), `tla/` (the PlusCal model,
three good configurations, six mutants, one witness, `check.sh`) and the Go
package `ledger/` with unit tests, a rapid property harness and a
determinism test. Added `go.mod`, `Makefile`, `LICENSE`, `AGENTS.md` and
`docs/next.md`.

Changed `docs/design.md` in four places: the out-of-turn rule now says an
out-of-turn node sends only `update_noop` (it first allowed updates before
`yield`); a paragraph records the third change to PR 867, the
`turn_unfinished` field of `channel_reestablish`; the verification section
names the settled state list and what stage one built; and the open
question on idle-turn handback records the interim ruling. The numbers
from TLC and from the Go tools are in `tla/README.md` and `docs/next.md`.

## [2026-12-07] change | Record three owner rulings as not yet applied

Added a section to `docs/next.md` for three rulings made after stage one
was written: a three-leaf funding tree with no identity leaf, the
commitment number as the stateful leaf index with no separate counter,
and the matching rewrite of the stateful-signing text in `docs/design.md`.
None is applied to the spec, the model or the ledger yet.

## [2026-12-07] change | Add the handoff for the whole stack

Added `docs/stack-handoff.md`: where each of the four repositories is,
the owner rulings, the order of the next steps across repositories, the
open owner decisions and the gates. Linked from `docs/next.md`.
