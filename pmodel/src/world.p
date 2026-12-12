// world.p is the environment of the two nodes: the owners who issue local
// commands, the two in-order links, and the faults. World owns every
// nondeterministic choice. It hands one event at a time to one node and
// waits for that node's acknowledgement before it acts again, as the Go
// state machine handles one event at a time; the asynchrony that matters is
// the messages in flight on the links, which World delivers in whatever
// order between the two directions it chooses, and in order within each.
//
// Faults:
//
//   cut: the connection drops. Everything in flight is lost, and both nodes
//     continue from disk and exchange channel_reestablish (rule E1).
//   crash: one node loses its memory. The connection drops with it, so the
//     effect on the links and on the peer is that of a cut.
//   crash between persist and send: a node that has written the first half
//     of a transition and not yet released its messages crashes. World
//     offers it whenever a node is Pending.
//   corrupt: one commitment_signed in flight gets a half that does not
//     verify. Only this fault may make an honest node fail the channel.
//
// After its step budget World drains: it finishes pending transitions,
// delivers everything, has a holder with updates sign, and has a node that
// wants the turn ask for it, until nothing is left to do. The liveness
// monitor judges the run at that point.

type tWorldCfg = (
  steps: int,
  maxAdds: int,
  faults: int,
  corrupt: int,
  wants: int,
  profile: tProfile
);

event eStep;

// Announcements World makes for the monitors.
event eAnWant: (node: int);
event eAnCorrupt: (node: int);

// Actions World can choose.
enum Act {
  A_CMD0, A_CMD1, A_DELIVER0, A_DELIVER1, A_FINISH0, A_FINISH1, A_WANT0,
  A_WANT1, A_CUT, A_CRASH0, A_CRASH1, A_CORRUPT
}

machine World {
  var cfg: tWorldCfg;
  var nodes: seq[machine];
  var st: seq[tStatus];

  // inbox[i] holds the messages in flight to node i, in order.
  var inbox: seq[seq[tMsg]];

  var wants: seq[bool];
  var adds: seq[int];
  var faults: int;
  var corrupts: int;
  var wantsUsed: int;
  var steps: int;
  var drainSteps: int;

  // restarting counts the nodes still to reconnect after a fault, and
  // crashed is the node that crashed, or -1 for a cut.
  var restarting: int;
  var crashed: int;

  start state Init {
    entry (c: tWorldCfg) {
      var i: int;

      cfg = c;
      while (i < 2) {
        nodes += (i, new Node((world = this, me = i,
          profile = cfg.profile)));
        if (i == 0) {
          st += (i, (phase = HOLD_IDLE, req = false, failed = false,
            pending = false));
        } else {
          st += (i, (phase = WAIT_IDLE, req = false, failed = false,
            pending = false));
        }
        inbox += (i, default(seq[tMsg]));
        wants += (i, false);
        adds += (i, 0);
        i = i + 1;
      }
      crashed = -1;
      send this, eStep;
      goto Run;
    }
  }

  state Run {
    on eStep do {
      Step();
    }
  }

  // Waiting collects a node's outbox until it acknowledges the event.
  state Waiting {
    defer eStep;

    on eSend do (p: (from: int, msg: tMsg)) {
      inbox[1 - p.from] += (sizeof(inbox[1 - p.from]), p.msg);
    }

    on eAck do (p: (from: int, st: tStatus)) {
      st[p.from] = p.st;
      if (IsHolder(p.st.phase)) {
        wants[p.from] = false;
      }
      send this, eStep;
      goto Run;
    }
  }

  state Stopped {
    ignore eStep, eSend, eAck;
  }

  fun Step() {
    var acts: seq[Act];
    var a: Act;
    var i: int;

    // A failed channel is final.
    if (st[0].failed || st[1].failed) {
      goto Stopped;
      return;
    }

    // After a fault both nodes reconnect, one at a time.
    if (restarting > 0) {
      i = 2 - restarting;
      restarting = restarting - 1;
      ToNode(i, eReconnect, crashed == i);
      return;
    }

    steps = steps + 1;
    if (steps > cfg.steps) {
      Drain();
      return;
    }

    i = 0;
    while (i < 2) {
      if (st[i].pending) {
        // A node between the halves of a transition can only finish it
        // or crash.
        acts += (sizeof(acts), Finish(i));
        acts += (sizeof(acts), Finish(i));
        if (faults < cfg.faults) {
          acts += (sizeof(acts), Crash(i));
        }
      } else {
        acts += (sizeof(acts), CmdAct(i));
        acts += (sizeof(acts), CmdAct(i));
        if (sizeof(inbox[i]) > 0) {
          acts += (sizeof(acts), Deliver(i));
          acts += (sizeof(acts), Deliver(i));
          acts += (sizeof(acts), Deliver(i));
        }
      }
      if (!wants[i] && !IsHolder(st[i].phase) && wantsUsed < cfg.wants) {
        acts += (sizeof(acts), Want(i));
      }
      i = i + 1;
    }
    // Faults are rarer than everything else, so that runs reach deep
    // histories between them.
    if (faults < cfg.faults && !st[0].pending && !st[1].pending &&
        choose(6) == 0) {
      acts += (sizeof(acts), A_CUT);
      acts += (sizeof(acts), A_CRASH0);
      acts += (sizeof(acts), A_CRASH1);
    }
    if (corrupts < cfg.corrupt && CorruptSpots() > 0) {
      acts += (sizeof(acts), A_CORRUPT);
    }

    a = acts[choose(sizeof(acts))];
    if (a == A_CMD0 || a == A_CMD1) {
      Command(Index(a, A_CMD0));
    } else if (a == A_DELIVER0 || a == A_DELIVER1) {
      DeliverNext(Index(a, A_DELIVER0));
    } else if (a == A_FINISH0 || a == A_FINISH1) {
      ToNode(Index(a, A_FINISH0), eFinish, null);
    } else if (a == A_WANT0 || a == A_WANT1) {
      i = Index(a, A_WANT0);
      wants[i] = true;
      wantsUsed = wantsUsed + 1;
      announce eAnWant, (node = i,);
      send this, eStep;
    } else if (a == A_CUT) {
      Fault(-1);
    } else if (a == A_CRASH0 || a == A_CRASH1) {
      Fault(Index(a, A_CRASH0));
    } else {
      Corrupt();
    }
  }

  // Command has node i's owner issue a command. Three times in four it is
  // one the node's phase allows, so that turns complete; otherwise it is
  // any command, and the node may refuse it, which the trace records.
  fun Command(i: int) {
    var c: int;
    var p: Phase;

    p = st[i].phase;
    c = choose(8);
    if (choose(4) != 0) {
      if (p == WAIT_IDLE) {
        c = 6;
      } else if (p == HOLD_IDLE && c >= 4) {
        c = choose(4);
      } else if (p == BUILDING && c >= 6) {
        c = 4;
      }
    }
    if (c <= 1 && adds[i] < cfg.maxAdds) {
      adds[i] = adds[i] + 1;
      // An add draws its lock kind, so tables mix HTLCs and PTLCs.
      ToNode(i, eCmd, (cmd = C_ADD, id = 0, lk = choose(2)));
    } else if (c == 2) {
      ToNode(i, eCmd, (cmd = C_FUL, id = choose(cfg.maxAdds),
        lk = L_HASH()));
    } else if (c == 3) {
      ToNode(i, eCmd, (cmd = C_FAIL, id = choose(cfg.maxAdds),
        lk = L_HASH()));
    } else if (c <= 5) {
      ToNode(i, eCmd, (cmd = C_SIGN, id = 0, lk = L_HASH()));
    } else {
      ToNode(i, eCmd, (cmd = C_REQUEST, id = 0, lk = L_HASH()));
    }
  }

  // DeliverNext hands node i the next message in flight to it.
  fun DeliverNext(i: int) {
    var m: tMsg;

    m = inbox[i][0];
    inbox[i] -= (0);
    ToNode(i, eMsg, m);
  }

  // Fault drops the connection, losing everything in flight, and starts
  // the reconnection of both nodes. c is the node that crashed, or -1 for
  // a cut.
  fun Fault(c: int) {
    faults = faults + 1;
    crashed = c;
    inbox[0] = default(seq[tMsg]);
    inbox[1] = default(seq[tMsg]);
    restarting = 2;
    send this, eStep;
  }

  fun CorruptSpots(): int {
    var i: int;
    var j: int;
    var n: int;

    while (i < 2) {
      j = 0;
      while (j < sizeof(inbox[i])) {
        if (inbox[i][j].kind == M_CS && inbox[i][j].ok) {
          n = n + 1;
        }
        j = j + 1;
      }
      i = i + 1;
    }
    return n;
  }

  // Corrupt clears the ok bit of one commitment_signed in flight.
  fun Corrupt() {
    var pick: int;
    var i: int;
    var j: int;
    var m: tMsg;

    pick = choose(CorruptSpots());
    while (i < 2) {
      j = 0;
      while (j < sizeof(inbox[i])) {
        if (inbox[i][j].kind == M_CS && inbox[i][j].ok) {
          if (pick == 0) {
            m = inbox[i][j];
            m.ok = false;
            inbox[i][j] = m;
            corrupts = corrupts + 1;
            announce eAnCorrupt, (node = i,);
            send this, eStep;
            return;
          }
          pick = pick - 1;
        }
        j = j + 1;
      }
      i = i + 1;
    }
  }

  // Drain runs the protocol with no faults until nothing is left to do.
  fun Drain() {
    var i: int;

    drainSteps = drainSteps + 1;
    assert drainSteps < 1000, "the channel did not settle";
    while (i < 2) {
      if (st[i].pending) {
        ToNode(i, eFinish, null);
        return;
      }
      i = i + 1;
    }
    i = 0;
    while (i < 2) {
      if (sizeof(inbox[i]) > 0) {
        DeliverNext(i);
        return;
      }
      i = i + 1;
    }
    i = 0;
    while (i < 2) {
      if (st[i].phase == BUILDING) {
        ToNode(i, eCmd, (cmd = C_SIGN, id = 0, lk = L_HASH()));
        return;
      }
      i = i + 1;
    }
    i = 0;
    while (i < 2) {
      if (wants[i] && st[i].phase == WAIT_IDLE && !st[i].req) {
        ToNode(i, eCmd, (cmd = C_REQUEST, id = 0, lk = L_HASH()));
        return;
      }
      i = i + 1;
    }
    goto Stopped;
  }

  fun ToNode(i: int, e: event, payload: any) {
    if (e == eFinish) {
      send nodes[i], eFinish;
    } else {
      send nodes[i], e, payload;
    }
    goto Waiting;
  }
}

fun CmdAct(i: int): Act {
  if (i == 0) {
    return A_CMD0;
  }
  return A_CMD1;
}

fun Deliver(i: int): Act {
  if (i == 0) {
    return A_DELIVER0;
  }
  return A_DELIVER1;
}

fun Finish(i: int): Act {
  if (i == 0) {
    return A_FINISH0;
  }
  return A_FINISH1;
}

fun Want(i: int): Act {
  if (i == 0) {
    return A_WANT0;
  }
  return A_WANT1;
}

fun Crash(i: int): Act {
  if (i == 0) {
    return A_CRASH0;
  }
  return A_CRASH1;
}

// Index returns 0 for the first of a pair of node actions and 1 for the
// second.
fun Index(a: Act, first: Act): int {
  if (a == first) {
    return 0;
  }
  return 1;
}

fun Production(): tProfile {
  return (outOfTurnSig = false, signBeforePersist = false,
    replayNewUpdates = false, noTurnBit = false, revokeBeforeVerify = false,
    noYield = false);
}
