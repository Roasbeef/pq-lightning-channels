---
title: The P model
type: implementation
updated: 2026-12-07
sources: [pmodel/README.md, pmodel/check.sh, Makefile]
---

# The P model

`pmodel/` is the turn protocol in [P](https://p-org.github.io/P/): two node
machines, a world that drives them and delivers, cuts and crashes, and one
monitor per property P1 to P8. It complements the [TLA+ model](tla.md) by
sampling many random schedules of a larger instance, with a crash between a
write and its send as a separate event and reconnection as an exchange of
messages with faults possible in between. It was modelled on lnd's P models
([source](../sources/lnd-chanfsm-stack.md)).

There is one honest case without faults, one with faults and one with a
corrupted signature, and six mutant cases that each switch on one flag
breaking the node as the same-named TLA+ mutant does; each must be caught by
the monitor named for it. `make pmodel` (`pmodel/check.sh`) compiles the
project, runs everything and records seeded honest traces twice, requiring the
two recordings equal. It needs P 3.0.4. The README quotes one run: it exited
0 and took 9 minutes 30 seconds, with the schedule and depth at which each
mutant was caught.

The recorded traces, in a line format described in the README, are what the
replay bridge into the [Go state machine](chanfsm.md) will read. That bridge,
and the deterministic simulation test, are in progress on other branches (see
[verification layers](../concepts/verification-layers.md)). A passing honest
case says only that these schedules found nothing. The README is
[here](../../../pmodel/README.md).
