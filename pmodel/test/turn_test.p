// Test drivers and test cases. Each driver draws a step budget and hands
// World a fault budget and a node profile. The honest cases run the
// production node and attach every monitor. Each mutant case switches on
// one profile flag, which breaks the node the way the TLA+ mutant of the
// same name does, uses the fault budget of that mutant's .cfg file in
// tla/, and attaches only the monitor that must catch it, as the .cfg
// file checks only the property that must fail.

fun Cfg(faults: int, corrupt: int, p: tProfile): tWorldCfg {
  return (steps = 100 + choose(200), maxAdds = 6, faults = faults,
    corrupt = corrupt, wants = 3, profile = p);
}

machine HonestDriver {
  start state Init {
    entry {
      new World(Cfg(0, 0, Production()));
    }
  }
}

machine FaultsDriver {
  start state Init {
    entry {
      new World(Cfg(4, 0, Production()));
    }
  }
}

machine CorruptDriver {
  start state Init {
    entry {
      new World(Cfg(3, 1, Production()));
    }
  }
}

machine MutOutOfTurnSigDriver {
  start state Init {
    entry {
      var p: tProfile;
      p = Production();
      p.outOfTurnSig = true;
      new World(Cfg(0, 0, p));
    }
  }
}

machine MutSignBeforePersistDriver {
  start state Init {
    entry {
      var p: tProfile;
      p = Production();
      p.signBeforePersist = true;
      new World(Cfg(1, 0, p));
    }
  }
}

machine MutReplayNewUpdatesDriver {
  start state Init {
    entry {
      var p: tProfile;
      p = Production();
      p.replayNewUpdates = true;
      new World(Cfg(1, 0, p));
    }
  }
}

machine MutNoTurnBitDriver {
  start state Init {
    entry {
      var p: tProfile;
      p = Production();
      p.noTurnBit = true;
      new World(Cfg(1, 0, p));
    }
  }
}

machine MutRevokeBeforeVerifyDriver {
  start state Init {
    entry {
      var p: tProfile;
      p = Production();
      p.revokeBeforeVerify = true;
      new World(Cfg(0, 1, p));
    }
  }
}

machine MutNoYieldDriver {
  start state Init {
    entry {
      var p: tProfile;
      p = Production();
      p.noYield = true;
      new World(Cfg(1, 0, p));
    }
  }
}

// The production node with no faults: every property.
test tcHonest [main = HonestDriver]:
  assert OneInFlight, Agreement, BothHalves, NoLeafReuse, ExactReplay,
    TurnExclusive, TurnLiveness, HonestNeverFails in
  { HonestDriver, World, Node };

// The production node across cuts, crashes and crashes between a write
// and the send it guards: every property.
test tcFaults [main = FaultsDriver]:
  assert OneInFlight, Agreement, BothHalves, NoLeafReuse, ExactReplay,
    TurnExclusive, TurnLiveness, HonestNeverFails in
  { FaultsDriver, World, Node };

// The production node with faults and one corrupted commitment_signed,
// after which the channel may fail: every property.
test tcCorrupt [main = CorruptDriver]:
  assert OneInFlight, Agreement, BothHalves, NoLeafReuse, ExactReplay,
    TurnExclusive, TurnLiveness, HonestNeverFails in
  { CorruptDriver, World, Node };

// The mutants. Each must be caught by the monitor it attaches.
test tcMutOutOfTurnSig [main = MutOutOfTurnSigDriver]:
  assert OneInFlight in { MutOutOfTurnSigDriver, World, Node };

test tcMutSignBeforePersist [main = MutSignBeforePersistDriver]:
  assert NoLeafReuse in { MutSignBeforePersistDriver, World, Node };

test tcMutReplayNewUpdates [main = MutReplayNewUpdatesDriver]:
  assert ExactReplay in { MutReplayNewUpdatesDriver, World, Node };

test tcMutNoTurnBit [main = MutNoTurnBitDriver]:
  assert TurnExclusive in { MutNoTurnBitDriver, World, Node };

test tcMutRevokeBeforeVerify [main = MutRevokeBeforeVerifyDriver]:
  assert BothHalves in { MutRevokeBeforeVerifyDriver, World, Node };

test tcMutNoYield [main = MutNoYieldDriver]:
  assert TurnLiveness in { MutNoYieldDriver, World, Node };
