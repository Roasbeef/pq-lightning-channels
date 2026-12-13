// spec.p holds one monitor per property of docs/spec/01-turn-protocol.md,
// section 10, named as the TLA+ definitions in tla/TurnProtocol.tla and the
// checks in ledger/harness_test.go name them. Each monitor keeps its own
// bookkeeping from what the nodes and World announce, and none reads a
// node's variables.
//
// | No. | Monitor          | Observes                       |
// |-----|------------------|--------------------------------|
// | P1  | OneInFlight      | eAnSig, eAnRevoke              |
// | P2  | Agreement        | eAnState                       |
// | P3  | BothHalves       | eAnAccept, eAnRevoke           |
// | P4  | NoLeafReuse      | eAnSig                         |
// | P5  | ExactReplay      | eAnSig                         |
// | P6  | TurnExclusive    | eAnState                       |
// | P7  | TurnLiveness     | eAnWant, eAnState, eAnFailed   |
// | P8  | HonestNeverFails | eAnCorrupt, eAnFailed          |
//
// Every assertion message starts with the monitor's name, which check.sh
// matches.

// InitialDigest is the digest leaf 0 of the other node signed for owner's
// commitment 0 during funding.
fun InitialDigest(owner: int): tDigest {
  return (owner = owner, h = 0, t = default(tTable));
}

// P1. For each node, the commitments signed for it and not revoked number
// at most two, and over the channel at most three. A commitment is counted
// once per distinct digest, as the TLA+ model counts signature records.
spec OneInFlight observes eAnSig, eAnRevoke {
  var signed: map[int, set[tDigest]];
  var revokedBelow: map[int, int];

  start state Watch {
    entry {
      var n: int;

      while (n < 2) {
        signed[n] = default(set[tDigest]);
        signed[n] += (InitialDigest(n));
        revokedBelow[n] = 0;
        n = n + 1;
      }
    }

    on eAnSig do (p: (signer: int, owner: int, h: int, d: tDigest,
      upd: seq[tUpd])) {

      signed[p.owner] += (p.d);
      Check();
    }

    on eAnRevoke do (p: (node: int, h: int)) {
      if (p.h + 1 > revokedBelow[p.node]) {
        revokedBelow[p.node] = p.h + 1;
      }
      Check();
    }
  }

  fun Unrevoked(n: int): int {
    var d: tDigest;
    var c: int;

    foreach (d in signed[n]) {
      if (d.h >= revokedBelow[n]) {
        c = c + 1;
      }
    }
    return c;
  }

  fun Check() {
    var a: int;
    var b: int;

    a = Unrevoked(0);
    b = Unrevoked(1);
    assert a <= 2 && b <= 2 && a + b <= 3, format(
      "OneInFlight: unrevoked commitments A {0}, B {1}", a, b);
  }
}

// P2. When both nodes are in a resting phase, both current commitments are
// the same and each node's view of the peer's commitment is the peer's.
spec Agreement observes eAnState {
  var last: map[int, (phase: Phase, lc: tCommit, rc: tCommit)];

  start state Watch {
    entry {
      last[0] = (phase = HOLD_IDLE, lc = default(tCommit),
        rc = default(tCommit));
      last[1] = (phase = WAIT_IDLE, lc = default(tCommit),
        rc = default(tCommit));
    }

    on eAnState do (p: (node: int, phase: Phase, lc: tCommit,
      rc: tCommit)) {

      last[p.node] = (phase = p.phase, lc = p.lc, rc = p.rc);
      if (IsResting(last[0].phase) && IsResting(last[1].phase)) {
        if (last[0].lc != last[1].lc || last[0].rc != last[1].lc ||
            last[1].rc != last[0].lc) {

          print format("MONITOR Agreement: A local ({0}) remote ({1})",
            CommitStr(last[0].lc), CommitStr(last[0].rc));
          print format("MONITOR Agreement: B local ({0}) remote ({1})",
            CommitStr(last[1].lc), CommitStr(last[1].rc));
        }
        assert last[0].lc == last[1].lc,
          "Agreement: A's and B's current commitments differ at rest";
        assert last[0].rc == last[1].lc,
          "Agreement: A's view of B's commitment is not B's";
        assert last[1].rc == last[0].lc,
          "Agreement: B's view of A's commitment is not A's";
      }
    }
  }
}

// P3. A node revokes height k only after accepting a commitment_signed for
// height k + 1 whose halves both verified.
spec BothHalves observes eAnAccept, eAnRevoke {
  var accepted: map[int, set[int]];

  start state Watch {
    entry {
      accepted[0] = default(set[int]);
      accepted[0] += (0);
      accepted[1] = default(set[int]);
      accepted[1] += (0);
    }

    on eAnAccept do (p: (node: int, h: int, ok: bool)) {
      if (p.ok) {
        accepted[p.node] += (p.h);
      }
    }

    on eAnRevoke do (p: (node: int, h: int)) {
      assert (p.h + 1) in accepted[p.node], format(
        "BothHalves: {0} revoked {1} without accepting {2} with both halves valid",
        NodeName(p.node), p.h, p.h + 1);
    }
  }
}

// P4. No node signs one commitment number, and so one leaf of its
// pq_funding_key, with two different digests.
spec NoLeafReuse observes eAnSig {
  var leaf: map[int, map[int, tDigest]];

  start state Watch {
    entry {
      leaf[0] = default(map[int, tDigest]);
      leaf[1] = default(map[int, tDigest]);
      leaf[1][0] = InitialDigest(0);
      leaf[0][0] = InitialDigest(1);
    }

    on eAnSig do (p: (signer: int, owner: int, h: int, d: tDigest,
      upd: seq[tUpd])) {

      if (p.h in leaf[p.signer]) {
        if (leaf[p.signer][p.h] != p.d) {
          print format("MONITOR NoLeafReuse: first ({0}), then ({1})",
            DigestStr(leaf[p.signer][p.h]), DigestStr(p.d));
        }
        assert leaf[p.signer][p.h] == p.d, format(
          "NoLeafReuse: {0} signed leaf {1} with two different digests",
          NodeName(p.signer), p.h);
      } else {
        leaf[p.signer][p.h] = p.d;
      }
    }
  }
}

// P5. Every commitment_signed sent for one owner and height carries the
// same digest and, for the holder's signature, the same turn updates.
spec ExactReplay observes eAnSig {
  var seen: map[int, map[int, (d: tDigest, upd: seq[tUpd])]];

  start state Watch {
    entry {
      seen[0] = default(map[int, (d: tDigest, upd: seq[tUpd])]);
      seen[1] = default(map[int, (d: tDigest, upd: seq[tUpd])]);
      seen[0][0] = (d = InitialDigest(0), upd = default(seq[tUpd]));
      seen[1][0] = (d = InitialDigest(1), upd = default(seq[tUpd]));
    }

    on eAnSig do (p: (signer: int, owner: int, h: int, d: tDigest,
      upd: seq[tUpd])) {

      if (p.h in seen[p.owner]) {
        if (seen[p.owner][p.h] != (d = p.d, upd = p.upd)) {
          print format("MONITOR ExactReplay: first ({0}) {1}",
            DigestStr(seen[p.owner][p.h].d),
            UpdsStr(seen[p.owner][p.h].upd));
          print format("MONITOR ExactReplay: then ({0}) {1}",
            DigestStr(p.d), UpdsStr(p.upd));
        }
        assert seen[p.owner][p.h] == (d = p.d, upd = p.upd), format(
          "ExactReplay: {0}'s commitment {1} was sent twice, differently",
          NodeName(p.owner), p.h);
      } else {
        seen[p.owner][p.h] = (d = p.d, upd = p.upd);
      }
    }
  }
}

// P6. At no moment do both nodes hold the turn.
spec TurnExclusive observes eAnState {
  var phase: map[int, Phase];

  start state Watch {
    entry {
      phase[0] = HOLD_IDLE;
      phase[1] = WAIT_IDLE;
    }

    on eAnState do (p: (node: int, phase: Phase, lc: tCommit,
      rc: tCommit)) {

      phase[p.node] = p.phase;
      assert !(IsHolder(phase[0]) && IsHolder(phase[1])), format(
        "TurnExclusive: both hold the turn, A in {0} and B in {1}",
        PhaseName(phase[0]), PhaseName(phase[1]));
    }
  }
}

// P7. A node that wants the turn eventually holds it, unless the channel
// failed. The monitor is hot while a node wants the turn and does not hold
// it; World's drain at the end of a run gives the protocol every chance to
// cool it, so a run that ends hot is a liveness bug.
spec TurnLiveness observes eAnWant, eAnState, eAnFailed {
  var wanting: set[int];

  start cold state Satisfied {
    on eAnWant do (p: (node: int)) {
      wanting += (p.node);
      goto Wanting;
    }

    ignore eAnState, eAnFailed;
  }

  hot state Wanting {
    on eAnWant do (p: (node: int)) {
      wanting += (p.node);
    }

    on eAnState do (p: (node: int, phase: Phase, lc: tCommit,
      rc: tCommit)) {

      if (p.node in wanting && IsHolder(p.phase)) {
        wanting -= (p.node);
      }
      if (sizeof(wanting) == 0) {
        goto Satisfied;
      }
    }

    on eAnFailed do (p: (node: int, why: string)) {
      wanting = default(set[int]);
      goto Satisfied;
    }
  }
}

// P8. The channel fails only after a corrupted commitment_signed: honest
// nodes never violate each other's receiver rules or fail to reestablish.
spec HonestNeverFails observes eAnCorrupt, eAnFailed {
  var corrupted: bool;

  start state Watch {
    on eAnCorrupt do (p: (node: int)) {
      corrupted = true;
    }

    on eAnFailed do (p: (node: int, why: string)) {
      assert corrupted, format(
        "HonestNeverFails: {0} failed the channel with no corruption: {1}",
        NodeName(p.node), p.why);
    }
  }
}
