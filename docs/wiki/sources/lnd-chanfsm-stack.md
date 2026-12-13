---
title: "Source: the lnd chanfsm stack"
type: source
updated: 2026-12-12
sources: [docs/raw/2026-12-07-lnd-chanfsm-stack.md, docs/design.md, chanfsm/README.md]
---

# Source: the lnd chanfsm stack

lnd pull requests 11269 to 11274 build, for today's channel protocol, a pure
ledger of protocol state, a state machine over it, a deterministic simulation
test, Lean proofs and P models. The protofsm API they sit on is pull request
11229, which the Go module here pins at commit `8bbd1ddb`.

It is the template, not the rulebook: this repository follows its layers (a
[ledger](../implementation/ledger.md), a
[state machine with a transition table](../implementation/chanfsm.md), a
simulation test, [P models](../implementation/pmodel.md) with one profile per
mutant) and its technique of one check per property. The protocol differs, so
every rule comes from the [turn protocol](../../spec/01-turn-protocol.md). The
[verification layers page](../concepts/verification-layers.md) lays out what
each layer checks and what is not built yet.
