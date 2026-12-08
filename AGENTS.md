# Agent guide for pq-lightning-channels

pq-lightning-channels is a Lightning channel type for a base layer with
hash-based signatures: every output is a script tree with an ECC half and a
SHRINCS half, both signed on every update, and updates take turns as in
`option_simplified_update`. This file is the schema for the documentation
and the rules for the code. Read it before changing either.

## Start here

`docs/next.md` is the handoff: where the tree is, the rulings already made,
what is deliberately open, and what to do next. Read it before planning.
Rewrite it when you finish a body of work.

`docs/design.md` is the design draft for the channel type. The spec in
`docs/spec/` is the normative text for what has been specified so far.

## Layout

```text
README.md          Short entry point for humans.
AGENTS.md          This file.
ledger/            Package ledger: the value model of one node's protocol state.
tla/               The PlusCal/TLA+ model of the turn protocol, its TLC
                   configurations and tla/check.sh.
docs/
  design.md        The design draft.
  next.md          The handoff.
  log.md           Append-only record of changes, queries and lints.
  spec/            The normative protocol text.
  adr/             Decision records, append-only numbering.
```

The Go code and the TLA+ model are ground truth for what is implemented.
The spec is ground truth for what is intended. The three implement the same
rules: a change to a rule changes the spec, the model and the ledger
together, and the rule map at the end of `docs/spec/turn-protocol.md` says
where each rule lives in each.

## Documents

Numbers are copied from tool output or from a source, never retyped from
memory. Each claim says how it is known: stated in a source, tested,
measured, model checked, or argued in prose. If something was not run, say
so. Nothing about this channel type's security is proven; no page may
suggest otherwise. A TLC run checks a bounded instance; say which bounds.

Prose is plain and direct. No em dashes. Paragraphs over bullet lists, and
tables for anything with more than two columns of facts.

Log entries in `docs/log.md` use this heading so they can be grepped:

```text
## [YYYY-MM-DD] change | Title
```

with `ingest`, `query`, `lint` or `change` as the kind.

## Code rules

Comments are complete sentences ending with a period. Every exported
identifier has a doc comment, and every file's package or type comments
explain why the boundary exists.

The ledger is a pure value model: every method returns a new value and an
error, nothing mutates, and there is no I/O, no goroutine and no clock.
Impossible states are made unrepresentable with sealed sums rather than
checked at run time. The ledger knows nothing about signatures beyond the
digest and one boolean per `commitment_signed`; the leaf of
`pq_funding_key` that signs a commitment is its commitment number.

A check that rejects input has a test that fails when the check is removed.
The same holds for a TLA+ rule: a rule that matters has a mutant
configuration in `tla/` that removes it and that TLC must refute.

`make check` passes before anything is called done. `make tla` passes
before any change to the protocol's rules is called done.

When a change alters a fact a document states (a state count, a coverage
figure, what is or is not implemented), update the affected pages and the
log in the same change.

No AI tool names or attribution in commits, pull requests or documents.
