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

`docs/index.md` catalogs every document, and `docs/wiki/overview.md` is the
place to start reading. `docs/design.md` is the design draft for the channel
type. The spec in `docs/spec/` is the normative text for what has been
specified so far; `docs/spec/README.md` says how its documents fit together.

## Layout

```text
README.md          Short entry point for humans.
AGENTS.md          This file.
Makefile           The gates: check, tla, pmodel, lean and chain.
scripts/           doc_check.sh, the documentation check that make check runs.
ledger/            Package ledger: the value model of one node's protocol state.
chanfsm/           Package chanfsm: the state machine over the ledger.
pqsig/             Package pqsig: the SHRINCS half of commitment_signed.
chansig/           Package chansig: the funding-output signatures of
                   commitment_signed, on P-521 MuSig2 and SHRINCS.
pqwire/            Package pqwire: the TLV codecs of the nine messages.
pqscript/          Package pqscript: the output trees, scripts, proofs and roots.
pqtx/              Package pqtx: the channel's transactions and signature hash.
testdata/vectors/  The vectors pqwire, pqscript and pqtx are tested against,
                   computed by docs/formal/chain/Vectors. make vectors.
tla/               The PlusCal/TLA+ model of the turn protocol, its TLC
                   configurations and tla/check.sh.
pmodel/            The P model of the turn protocol, its check.sh and traces.
docs/formal/README.md  The entry page for everything machine checked: the
                   layers, how each is tied to its neighbours, the headline
                   results, what is not covered and how to check it.
docs/formal/lean/  The Lean models of the leaf-reuse rule and of the ledger,
                   and the check of the ledger model against Go. make lean.
docs/formal/chain/ The Lean package on btclean: message codecs and sizes,
                   output trees, transactions, witness-content properties and
                   the channel's state machine. make chain. Its PqGoose
                   library proves Go triples about Goose's translation of
                   pqwire and pqscript. make goose.
docs/
  next.md          The handoff.
  stack-handoff.md The handoff for the whole stack of four repositories.
  design.md        The design draft.
  log.md           Append-only record of ingests, queries, lints and changes.
  index.md         Catalog of every document in docs/. Read this first.
  spec/            The normative protocol text: README.md, four documents
                   (01 turn protocol, 02 funding and messages, 03
                   transactions and scripts, 04 PTLCs) and two appendices.
                   channel.md and turn-protocol.md are stubs that map old
                   sections to new ones.
  raw/             Sources, as pointers. Read them, never edit them.
  wiki/            Pages maintained by the agent.
    overview.md
    open-questions.md
    concepts/        One page per idea or mechanism.
    implementation/  One page per code package, model or script.
    sources/         One summary page per file in docs/raw/.
```

The Go code and the TLA+ model are ground truth for what is implemented.
The spec is ground truth for what is intended. The three implement the same
rules: a change to a rule changes the spec, the model and the ledger
together, and the rule map at the end of `docs/spec/01-turn-protocol.md`
says where each rule lives in each. The state machine, the P model and the
signature packages implement the same rules again and are checked against
the spec's rule identifiers.

## The wiki

The docs follow the "LLM wiki" pattern: raw sources that never change, a
wiki of pages the agent that maintains it keeps current, and this schema.
The older documents (the design draft, the spec, the handoffs and the log)
stay where they are and are the wiki's own sources.

Every wiki page starts with YAML frontmatter:

```yaml
---
title: Short title
type: overview | concept | implementation | source | questions
updated: YYYY-MM-DD
sources: [paths relative to the repo root]
---
```

The documents in `docs/spec/` carry the same frontmatter with `type: spec`.

Pages link to each other with relative markdown links, so they render on
GitHub and in Obsidian alike. Every page has at least one inbound link, and
`docs/index.md` lists all of them. Keep a page to one subject.

A wiki page distils what the repository already says. It adds no claim that
the code, the spec or the model does not make. Where two documents
disagree, the page does not pick a winner: it records the disagreement in
`docs/wiki/open-questions.md`.

**Ingest.** A new external source lands in `docs/raw/` under a dated name, as
a pointer: the URL or citation, the revision or date read, and what was read
and what was not. Do not copy copyrighted text. Write a summary page in
`docs/wiki/sources/`, update every concept and implementation page it
touches, flag any claim it contradicts, update `docs/index.md`, and append
to `docs/log.md`.

**Query.** Read `docs/index.md`, then the pages it points to, then the code,
the spec and the raw sources where a page is not enough. If the answer is
something a future reader would want, file it as a page or a section and
log it.

**Lint.** Check for contradictions between pages, claims the code has made
stale, pages with no inbound link, concepts mentioned without a page, and
broken links. Run `make check`, which runs `scripts/doc_check.sh`: it fails
on a broken relative link, on a wiki page with no frontmatter, and on a wiki
page that `docs/index.md` does not list. Run `make tla` and `make pmodel`
when a page quotes their output. Log the pass.

## Documents

Numbers are copied from tool output or from a source, never retyped from
memory. Each claim says how it is known: stated in a source, tested,
measured, model checked, or argued in prose. If something was not run, say
so. Nothing about this channel type's security is proven; no page may
suggest otherwise. A TLC run checks a bounded instance; say which bounds.
A measurement says what it was run on and how many times.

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
before any change to the protocol's rules is called done, and so does
`make pmodel` once the rule is in the P model. A change to package `ledger`
runs `make lean`, which fails if the recorded calls in the Lean model are
stale; `make lean-vectors` rewrites them and is run on purpose, never to make
`make lean` pass. In the same way `make chain` fails if `testdata/vectors`
is stale (`make vectors-check`), and `make vectors`, which rewrites it from
the Lean package on btclean, is run on purpose, never to make a test pass. A change to `pqwire`,
`pqscript` or `pqtx` makes `make goose` fail until `make goose-snapshot`
rewrites the Goose snapshot and the proofs it breaks are repaired. The Lean theorems are about models of one node and prove
nothing about the channel type's security.

When a change alters a fact a document states (a state count, a coverage
figure, what is or is not implemented), update the affected pages and the
log in the same change.

No AI tool names or attribution in commits, pull requests or documents.
