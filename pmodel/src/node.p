// node.p is one node of the turn protocol of docs/spec/01-turn-protocol.md.
//
// The node follows the spec rule by rule, and every handler names the rules
// it implements (G, U, C, R, N, S, E). Its state is what the Go ledger
// holds: the phase, the node's current commitment (lc), the peer's current
// commitment as the node knows it (rc), the updates of the turn in progress
// (upd), whether an update_noop is outstanding (req), and the commitment the
// node signed for the peer and holds no revocation for (pc, with its digest
// pd). What the node persists is a separate value, disk, which is the
// ledger's Restored type: a crash keeps only disk.
//
// Nothing is signed. A commitment is a height and a table of HTLC and PTLC
// entries, each a status and a lock kind, and a commitment_signed carries the digest of the commitment it signs and
// one bit, ok, for whether both of its halves verify. The leaf of the
// signer's pq_funding_key that signs commitment n is n, so the node keeps no
// leaf counter.
//
// HTLC keys and digests name the nodes absolutely, 0 for A (the lesser node
// id) and 1 for B, so both nodes compute the same digest for the same
// commitment without translating between local and remote.
//
// The profile switches on one mutant at a time. Each breaks the node the
// way the TLA+ mutant of the same name in tla/TurnProtocol.tla does.

// HTLC statuses in a commitment table. An absent key means the commitment
// never held the HTLC.
fun S_LIVE(): int { return 1; }
fun S_FULFILLED(): int { return 2; }
fun S_FAILED(): int { return 3; }

// Lock kinds of an entry, as the ledger's LockKind: a hash lock makes it an
// HTLC and a point lock a PTLC. No rule depends on the kind; the table
// records it and the digest includes it.
fun L_HASH(): int { return 0; }
fun L_POINT(): int { return 1; }

// MaxId bounds the HTLC ids the trace printer looks for. World never lets a
// node offer this many HTLCs in one run.
fun MaxId(): int { return 32; }

// Phase is the node's phase (spec section 4), plus the two the state
// diagram adds: reestablishing after a reconnection, and failed.
enum Phase {
  HOLD_IDLE, BUILDING, SIGNED, REVOKED, WAIT_IDLE, FOLLOWING, ANSWERED,
  REESTABLISHING, FAILED
}

// Rec is the persisted record of rule S1.
enum Rec { AT_REST, HOLDER_SIGNED, HOLDER_REVOKED, RESPONDER_ANSWERED }

// MsgKind is the kind of a peer message. M_FAIL also stands for
// update_fail_malformed_htlc (spec section 9, point 8).
enum MsgKind { M_ADD, M_FUL, M_FAIL, M_CS, M_RAA, M_NOOP, M_YIELD, M_REEST }

// Cmd is a local command from the node's owner.
enum Cmd { C_ADD, C_FUL, C_FAIL, C_SIGN, C_REQUEST }

// tEntry is what a table holds for one HTLC or PTLC: its status and its
// lock kind.
type tEntry = (s: int, lk: int);

// tTable maps an HTLC key (offerer * 1000 + id) to its entry.
type tTable = map[int, tEntry];

// tCommit is a commitment: its number and its HTLCs.
type tCommit = (h: int, t: tTable);

// tDigest is what a leaf signs: the commitment's owner, its height and its
// HTLCs. The ledger's Digest string is printed from it by DigestStr.
type tDigest = (owner: int, h: int, t: tTable);

// tUpd is one update of a turn. The sender is always the turn holder. For
// an add, id is the sender's new HTLC id and lk its lock kind; for a
// removal, id is the id of an HTLC the receiver offered and lk is L_HASH,
// unused.
type tUpd = (kind: MsgKind, id: int, lk: int);

// tMsg is a peer message, uniform so that any two can be compared. id is
// an update's HTLC id and lk an add's lock kind; h is the height of a commitment_signed or of the
// commitment a revoke_and_ack revokes; d and ok are a commitment_signed's
// digest and whether both its halves verify; nc, nr and unf are the fields
// of channel_reestablish (rule E2).
type tMsg = (kind: MsgKind, id: int, lk: int, h: int, d: tDigest, ok: bool,
  nc: int, nr: int, unf: bool);

// tDisk is the persisted state (rule S1): both current commitments and one
// of four records. upd is set for HOLDER_SIGNED and HOLDER_REVOKED, pc and
// pd for HOLDER_SIGNED and RESPONDER_ANSWERED, and the rest are defaults.
type tDisk = (rec: Rec, lc: tCommit, rc: tCommit, upd: seq[tUpd],
  pc: tCommit, pd: tDigest);

// tStatus is what a node reports to World after each event. pending means
// the node is between the two halves of a transition that persists and
// sends, and only World's eFinish or a crash may come next.
type tStatus = (phase: Phase, req: bool, failed: bool, pending: bool);

// tProfile selects the production node (all false) or one mutant.
//
//   outOfTurnSig: a node in WaitIdle that has asked for the turn may sign
//     the peer's next commitment with no updates, and a node that receives
//     commitment_signed out of turn ignores it, as PR 867 allows (removes
//     C3 and C6).
//   signBeforePersist: the holder releases commitment_signed and writes
//     HolderSigned in a later step (removes S2 and C5).
//   replayNewUpdates: a holder whose commitment_signed the peer never
//     received abandons the turn on reconnection instead of replaying it
//     (removes E3 and E8).
//   noTurnBit: a node at rest ignores the peer's turn_unfinished (removes
//     E2 and E6).
//   revokeBeforeVerify: the receiver of commitment_signed does not check
//     the halves (removes the half check of C7).
//   noYield: an idle holder never answers update_noop (removes N2).
type tProfile = (outOfTurnSig: bool, signBeforePersist: bool,
  replayNewUpdates: bool, noTurnBit: bool, revokeBeforeVerify: bool,
  noYield: bool);

// Events from World to a node. A command's id is the HTLC a removal names,
// and its lk the lock kind of an add. eReconnect carries whether this node
// is the one that crashed; either way it continues from disk (rule E1).
event eCmd: (cmd: Cmd, id: int, lk: int);
event eMsg: tMsg;
event eReconnect: bool;
event eFinish;

// The node's outbox and acknowledgement to World.
event eSend: (from: int, msg: tMsg);
event eAck: (from: int, st: tStatus);

// Announcements the monitors in spec.p observe. Nodes are named by index,
// 0 for A and 1 for B.
//
//   eAnSig: a commitment_signed left the node: signer, the commitment's
//     owner, height and digest, and the turn updates sent with it (empty
//     for the non-holder's answer).
//   eAnAccept: the node accepted a commitment_signed for height h, whose
//     halves did (ok) or did not verify.
//   eAnRevoke: the node revoked its commitment h by persisting its next
//     one (rules R1 and S2).
//   eAnState: the node's phase and commitments after an event.
//   eAnFailed: the node failed the channel.
event eAnSig: (signer: int, owner: int, h: int, d: tDigest, upd: seq[tUpd]);
event eAnAccept: (node: int, h: int, ok: bool);
event eAnRevoke: (node: int, h: int);
event eAnState: (node: int, phase: Phase, lc: tCommit, rc: tCommit);
event eAnFailed: (node: int, why: string);

machine Node {
  var world: machine;
  var me: int;
  var peer: int;
  var name: string;
  var profile: tProfile;

  // The node's volatile state.
  var phase: Phase;
  var lc: tCommit;
  var rc: tCommit;
  var upd: seq[tUpd];
  var req: bool;
  var pc: tCommit;
  var pd: tDigest;

  // opt is set by the outOfTurnSig mutant once it has signed out of turn.
  var opt: bool;

  // The persisted state.
  var disk: tDisk;

  // The second half of a transition, held while the node is Pending: the
  // messages not yet released, the turn updates the commitment_signed
  // among them carries, and, for the signBeforePersist mutant, a write
  // not yet made.
  var staged: seq[tMsg];
  var stagedUpd: seq[tUpd];
  var stagedPersist: bool;

  start state Init {
    entry (p: (world: machine, me: int, profile: tProfile)) {
      world = p.world;
      me = p.me;
      peer = 1 - me;
      profile = p.profile;
      name = NodeName(me);

      // G1: the lesser node id holds the first turn, and both current
      // commitments are at height 0 with no HTLCs.
      phase = WAIT_IDLE;
      if (me == 0) {
        phase = HOLD_IDLE;
      }
      disk = Project();
      print format("CTRACE {0} begin lesser={1}", name, B(me == 0));
      Announce();
      goto Active;
    }
  }

  state Active {
    on eCmd do (c: (cmd: Cmd, id: int, lk: int)) {
      OnCmd(c.cmd, c.id, c.lk);
      Done();
    }

    on eMsg do (m: tMsg) {
      print format("CTRACE {0} in msg {1}", name, MsgStr(m));
      if (phase == REESTABLISHING) {
        OnReestablish(m);
      } else {
        OnMsg(m);
      }
      Done();
    }

    on eReconnect do (crashed: bool) {
      Reconnect(crashed);
      Done();
    }
  }

  // Pending: the first half of a transition is done and the second is
  // not. In production the write is done and the messages are not yet
  // released, so a crash here is a crash between the persist and the send.
  state Pending {
    on eFinish do {
      var i: int;

      if (stagedPersist) {
        stagedPersist = false;
        Persist();
      }
      while (i < sizeof(staged)) {
        Release(staged[i], stagedUpd);
        i = i + 1;
      }
      staged = default(seq[tMsg]);
      stagedUpd = default(seq[tUpd]);
      Done();
    }

    on eReconnect do (crashed: bool) {
      staged = default(seq[tMsg]);
      stagedUpd = default(seq[tUpd]);
      stagedPersist = false;
      Reconnect(crashed);
      Done();
    }
  }

  // Failed: the channel is failed (G4). World stops the run, so nothing
  // more arrives; anything that does is acknowledged and ignored.
  state Failed {
    on eCmd do (c: (cmd: Cmd, id: int, lk: int)) {
      Ack();
    }

    on eMsg do (m: tMsg) {
      Ack();
    }

    on eReconnect do (crashed: bool) {
      Ack();
    }
  }

  // Done announces the node's state, checks the persistence discipline,
  // acknowledges the event to World and rests in the matching P state.
  fun Done() {
    Announce();
    if (phase == FAILED) {
      Ack();
      goto Failed;
      return;
    }
    if (sizeof(staged) > 0 || stagedPersist) {
      Ack();
      goto Pending;
      return;
    }

    // S2, S3: what is on disk is the projection of the node's state, so no
    // transition changed persisted state without writing it.
    if (phase != REESTABLISHING) {
      assert disk == Project(), format(
        "PersistDiscipline: {0} differs from its disk", name);
    }
    Ack();
    goto Active;
  }

  fun Ack() {
    send world, eAck, (from = me, st = (phase = phase, req = req,
      failed = phase == FAILED,
      pending = sizeof(staged) > 0 || stagedPersist));
  }

  fun Announce() {
    announce eAnState, (node = me, phase = phase, lc = lc, rc = rc);
  }

  // Project returns the persisted state of the node's current state: the
  // ledger's Ledger.Restore (rule S1).
  fun Project(): tDisk {
    var d: tDisk;

    d.rec = AT_REST;
    d.lc = lc;
    d.rc = rc;
    if (phase == SIGNED) {
      d.rec = HOLDER_SIGNED;
      d.upd = upd;
      d.pc = pc;
      d.pd = pd;
    } else if (phase == REVOKED) {
      d.rec = HOLDER_REVOKED;
      d.upd = upd;
    } else if (phase == ANSWERED) {
      d.rec = RESPONDER_ANSWERED;
      d.pc = pc;
      d.pd = pd;
    }
    return d;
  }

  // Persist writes the whole persisted state in one write (rule S2).
  fun Persist() {
    disk = Project();
    print format("CTRACE {0} out persist {1}", name, DiskStr(disk));
  }

  // Release puts one message on the wire. A commitment_signed is announced
  // here, since this is when its leaf is spent.
  fun Release(m: tMsg, sigUpd: seq[tUpd]) {
    print format("CTRACE {0} out send {1}", name, MsgStr(m));
    if (m.kind == M_CS) {
      announce eAnSig, (signer = me, owner = peer, h = m.h, d = m.d,
        upd = sigUpd);
    }
    send world, eSend, (from = me, msg = m);
  }

  // Stage holds the messages of a transition that has persisted, to be
  // released on World's eFinish (rule S2: the write completes before any
  // message is released).
  fun Stage(msgs: seq[tMsg], sigUpd: seq[tUpd]) {
    staged = msgs;
    stagedUpd = sigUpd;
  }

  fun Refuse(why: string) {
    print format("CTRACE {0} out refuse {1}", name, why);
  }

  // Violate fails the channel on a peer message the protocol does not
  // allow (G4).
  fun Violate(why: string) {
    print format("CTRACE {0} out fail {1}", name, why);
    announce eAnFailed, (node = me, why = why);
    phase = FAILED;
  }

  // ---------------------------------------------------------------------
  // Local commands.
  // ---------------------------------------------------------------------

  fun OnCmd(cmd: Cmd, id: int, lk: int) {
    print format("CTRACE {0} in cmd {1}", name, CmdStr(cmd, id, lk));
    if (phase == REESTABLISHING) {
      // The ledger has no commands on a Restored value: nothing is done
      // until channel_reestablish is answered.
      Refuse("ErrReestablishing");
      return;
    }
    if (cmd == C_ADD) {
      CmdAdd(lk);
    } else if (cmd == C_FUL || cmd == C_FAIL) {
      CmdRemove(cmd, id);
    } else if (cmd == C_SIGN) {
      CmdSign();
    } else {
      CmdRequest();
    }
  }

  // HolderCheck is the ledger's holderUpdates: an update may be sent only
  // by the holder before it signs (rule U1). It returns the refusal
  // reason, or "" if the node may send an update.
  fun HolderCheck(): string {
    if (phase == HOLD_IDLE || phase == BUILDING) {
      return "";
    }
    if (phase == SIGNED || phase == REVOKED) {
      return "ErrAlreadySigned";
    }
    return "ErrNotHolder";
  }

  // CmdAdd offers a new HTLC or PTLC, by its lock kind, with the node's
  // next id (rules U1, U2).
  fun CmdAdd(lk: int) {
    var why: string;
    var u: tUpd;

    why = HolderCheck();
    if (why != "") {
      Refuse(why);
      return;
    }
    u = (kind = M_ADD, id = NextId(ApplySeq(lc.t, me, upd), me), lk = lk);
    upd += (sizeof(upd), u);
    phase = BUILDING;
    Release(UpdMsg(u), default(seq[tUpd]));
  }

  // CmdRemove fulfills or fails an HTLC the peer offered, if it is
  // irrevocably committed and not yet removed in this turn (rules U1, U3).
  fun CmdRemove(cmd: Cmd, id: int) {
    var why: string;
    var u: tUpd;

    why = HolderCheck();
    if (why == "") {
      why = RemovableErr(Key(peer, id), id);
    }
    if (why != "") {
      Refuse(why);
      return;
    }
    u = (kind = M_FAIL, id = id, lk = L_HASH());
    if (cmd == C_FUL) {
      u.kind = M_FUL;
    }
    upd += (sizeof(upd), u);
    phase = BUILDING;
    Release(UpdMsg(u), default(seq[tUpd]));
  }

  // CmdSign signs the peer's next commitment, its current commitment with
  // this turn's updates, with the leaf whose index is its height (rules
  // C1, C3, C4). The commitment, its digest and the turn's updates are
  // written before the commitment_signed is released (rules C5, S2).
  fun CmdSign() {
    var msgs: seq[tMsg];
    var m: tMsg;

    if (phase == WAIT_IDLE && profile.outOfTurnSig && req && !opt) {
      // Mutant: sign the peer's next commitment with no changes, as PR
      // 867 lets a node waiting for yield do.
      opt = true;
      m = CsMsg(rc.h + 1, (owner = peer, h = rc.h + 1, t = rc.t));
      Release(m, default(seq[tUpd]));
      return;
    }
    if (phase == HOLD_IDLE) {
      Refuse("ErrNothingToSign");
      return;
    }
    if (phase == SIGNED || phase == REVOKED) {
      Refuse("ErrAlreadySigned");
      return;
    }
    if (phase != BUILDING) {
      Refuse("ErrNotHolder");
      return;
    }

    pc = (h = rc.h + 1, t = ApplySeq(rc.t, me, upd));
    pd = (owner = peer, h = pc.h, t = pc.t);
    phase = SIGNED;
    m = CsMsg(pc.h, pd);
    if (profile.signBeforePersist) {
      // Mutant: release first, write later.
      Release(m, upd);
      stagedPersist = true;
      return;
    }
    Persist();
    msgs += (0, m);
    Stage(msgs, upd);
  }

  // CmdRequest asks for the turn with update_noop (rule N1).
  fun CmdRequest() {
    var m: tMsg;

    if (phase == WAIT_IDLE && req) {
      Refuse("ErrRequestOutstanding");
      return;
    }
    if (phase == FOLLOWING || phase == ANSWERED) {
      Refuse("ErrTurnInProgress");
      return;
    }
    if (phase != WAIT_IDLE) {
      Refuse("ErrHolder");
      return;
    }
    req = true;
    m = Blank();
    m.kind = M_NOOP;
    Release(m, default(seq[tUpd]));
  }

  // ---------------------------------------------------------------------
  // Peer messages.
  // ---------------------------------------------------------------------

  fun OnMsg(m: tMsg) {
    if (m.kind == M_NOOP) {
      RecvNoop();
    } else if (m.kind == M_YIELD) {
      RecvYield();
    } else if (m.kind == M_ADD || m.kind == M_FUL || m.kind == M_FAIL) {
      RecvUpdate(m);
    } else if (m.kind == M_CS) {
      RecvSig(m);
    } else if (m.kind == M_RAA) {
      RecvRevocation(m);
    } else {
      // G4: channel_reestablish outside reconnection.
      Violate("ErrUnexpectedReestablish");
    }
  }

  // RecvNoop answers a turn request with yield in HoldIdle (rule N2) and
  // ignores it in every other phase (rule N3). Neither is persisted (N6).
  fun RecvNoop() {
    var m: tMsg;

    if (phase != HOLD_IDLE || profile.noYield) {
      return;
    }
    phase = WAIT_IDLE;
    req = false;
    m = Blank();
    m.kind = M_YIELD;
    Release(m, default(seq[tUpd]));
  }

  // RecvYield takes the turn handed over in answer to the node's request
  // (rules G2, N5). Any other yield fails the channel.
  fun RecvYield() {
    if (phase != WAIT_IDLE || !req) {
      Violate("ErrUnexpectedYield");
      return;
    }
    phase = HOLD_IDLE;
    req = false;
    opt = false;
  }

  // RecvUpdate takes one update of the peer's turn (rules U4 to U7).
  fun RecvUpdate(m: tMsg) {
    var why: string;

    if (phase != WAIT_IDLE && phase != FOLLOWING) {
      Violate("ErrOutOfTurn");
      return;
    }
    if (m.kind == M_ADD) {
      if (m.id != NextId(ApplySeq(lc.t, peer, upd), peer)) {
        Violate("ErrBadHtlcID");
        return;
      }
    } else {
      why = RemovableErr(Key(me, m.id), m.id);
      if (why != "") {
        Violate(why);
        return;
      }
    }
    upd += (sizeof(upd), (kind = m.kind, id = m.id, lk = m.lk));
    phase = FOLLOWING;
    req = false;
    opt = false;
  }

  // CheckSig is rule C7: the height is the node's next, the digest is over
  // the commitment the node computes from the turn's updates by the given
  // sender, and both halves verify. It returns the reason the check fails,
  // or "".
  fun CheckSig(m: tMsg, sender: int): string {
    var c: tCommit;

    c = (h = lc.h + 1, t = ApplySeq(lc.t, sender, upd));
    if (m.h != c.h) {
      return "ErrWrongHeight";
    }
    if (m.d != (owner = me, h = c.h, t = c.t)) {
      return "ErrWrongDigest";
    }
    if (!m.ok && !profile.revokeBeforeVerify) {
      return "ErrBadSignature";
    }
    return "";
  }

  // RecvSig takes a commitment_signed. In Following it is the holder's,
  // answered with revoke_and_ack and the node's own commitment_signed
  // (rules C2, C4, C7, R1). In Revoked it is the answer to the node's own,
  // acknowledged with the revoke_and_ack that ends the turn (rules C7, R1,
  // R2, G2). Both write before they send (rule S2). In WaitIdle it opens an
  // empty turn (rule C8), and anywhere else it is out of turn or a
  // duplicate (rules C3, C6).
  fun RecvSig(m: tMsg) {
    var why: string;
    var old: int;
    var msgs: seq[tMsg];
    var r: tMsg;

    if (phase == FOLLOWING || phase == REVOKED) {
      if (phase == FOLLOWING) {
        why = CheckSig(m, peer);
      } else {
        why = CheckSig(m, me);
      }
      if (why != "") {
        Violate(why);
        return;
      }
      announce eAnAccept, (node = me, h = m.h, ok = m.ok);
      old = lc.h;
      r = Blank();
      r.kind = M_RAA;
      r.h = old;
      msgs += (0, r);
      if (phase == FOLLOWING) {
        lc = (h = old + 1, t = ApplySeq(lc.t, peer, upd));
        pc = (h = rc.h + 1, t = lc.t);
        pd = (owner = peer, h = pc.h, t = pc.t);
        upd = default(seq[tUpd]);
        phase = ANSWERED;
        msgs += (1, CsMsg(pc.h, pd));
      } else {
        lc = (h = old + 1, t = ApplySeq(lc.t, me, upd));
        upd = default(seq[tUpd]);
        phase = WAIT_IDLE;
        req = false;
      }
      Persist();
      announce eAnRevoke, (node = me, h = old);
      Stage(msgs, default(seq[tUpd]));
      return;
    }
    if (profile.outOfTurnSig) {
      // Mutant: PR 867 ignores a signature out of turn.
      return;
    }
    if (phase == WAIT_IDLE) {
      Violate("ErrEmptyTurn");
      return;
    }
    Violate("ErrOutOfTurn");
  }

  // RecvRevocation takes a revoke_and_ack for the peer's current
  // commitment (rule R3). In Signed the node moves to Revoked; in Answered
  // it takes the turn (G2). Either way the peer's current commitment
  // advances and is written (S2). Any other revoke_and_ack fails the
  // channel.
  fun RecvRevocation(m: tMsg) {
    if (phase != SIGNED && phase != ANSWERED) {
      Violate("ErrUnexpectedRevocation");
      return;
    }
    if (m.h != rc.h) {
      Violate("ErrWrongRevocation");
      return;
    }
    rc = pc;
    pc = default(tCommit);
    pd = default(tDigest);
    if (phase == SIGNED) {
      phase = REVOKED;
    } else {
      phase = HOLD_IDLE;
      req = false;
      opt = false;
    }
    Persist();
  }

  // ---------------------------------------------------------------------
  // Reconnection.
  // ---------------------------------------------------------------------

  // Reconnect is rule E1: after a cut or a crash the node continues from
  // disk and discards everything else, then sends channel_reestablish
  // (rule E2).
  fun Reconnect(crashed: bool) {
    var m: tMsg;

    if (phase == FAILED) {
      return;
    }
    if (crashed) {
      print format("CTRACE {0} in crash", name);
    } else {
      print format("CTRACE {0} in cut", name);
    }
    lc = disk.lc;
    rc = disk.rc;
    upd = disk.upd;
    pc = disk.pc;
    pd = disk.pd;
    req = false;
    opt = false;
    phase = REESTABLISHING;

    m = Blank();
    m.kind = M_REEST;
    m.nc = lc.h + 1;
    m.nr = rc.h;
    m.unf = disk.rec == HOLDER_SIGNED || disk.rec == HOLDER_REVOKED;
    Release(m, default(seq[tUpd]));
  }

  // OnReestablish answers the peer's channel_reestablish from the
  // persisted record (rules E3 to E7), as Restored.Reestablish does.
  fun OnReestablish(m: tMsg) {
    var owes: bool;
    var synced: bool;
    var inFlight: bool;
    var lacks: bool;
    var has: bool;
    var unf: bool;
    var r: tMsg;
    var i: int;

    if (m.kind != M_REEST) {
      // Every message after a reconnection follows the peer's
      // channel_reestablish on the same in-order link.
      Violate("ErrNotReestablished");
      return;
    }

    owes = lc.h > 0 && m.nr == lc.h - 1;
    synced = m.nr == lc.h;
    inFlight = disk.rec == HOLDER_SIGNED || disk.rec == RESPONDER_ANSWERED;
    lacks = inFlight && m.nc == pc.h;
    if (inFlight) {
      has = m.nc == pc.h + 1;
    } else {
      has = m.nc == rc.h + 1;
    }

    if (disk.rec == HOLDER_SIGNED) {
      // E3: our turn is signed and unfinished.
      if (!synced || !(lacks || has) || m.unf) {
        Violate("ErrCannotSync: our turn is signed and unfinished");
        return;
      }
      if (lacks && profile.replayNewUpdates) {
        // Mutant: abandon the turn instead of replaying it.
        Plan("Abandon");
        upd = default(seq[tUpd]);
        pc = default(tCommit);
        pd = default(tDigest);
        phase = HOLD_IDLE;
        Persist();
        return;
      }
      phase = SIGNED;
      if (lacks) {
        // E3, E8: the same updates in their original order, then the
        // same commitment_signed.
        Plan("ReplayTurn");
        while (i < sizeof(upd)) {
          Release(UpdMsg(upd[i]), default(seq[tUpd]));
          i = i + 1;
        }
        Release(CsMsg(pc.h, pd), upd);
        return;
      }
      Plan("Await");
      return;
    }

    if (disk.rec == HOLDER_REVOKED) {
      // E3: our turn is revoked and unfinished.
      if (!synced || !has || m.unf) {
        Violate("ErrCannotSync: our turn is revoked and unfinished");
        return;
      }
      phase = REVOKED;
      Plan("Await");
      return;
    }

    if (disk.rec == RESPONDER_ANSWERED) {
      // E4: the peer's turn is answered and unfinished.
      if (!(owes || synced) || !(lacks || has) ||
          !(m.unf || (synced && has))) {
        Violate("ErrCannotSync: the peer's turn is answered and unfinished");
        return;
      }
      phase = ANSWERED;
      if (!owes && !lacks) {
        Plan("Await");
        return;
      }
      Plan("ResendAnswer");
      if (owes) {
        r = Blank();
        r.kind = M_RAA;
        r.h = lc.h - 1;
        Release(r, default(seq[tUpd]));
      }
      if (lacks) {
        Release(CsMsg(pc.h, pd), default(seq[tUpd]));
      }
      return;
    }

    // AtRest: E5, E6 and E7.
    unf = m.unf && !profile.noTurnBit;
    if (!has) {
      Violate("ErrCannotSync: the peer expects a commitment we never signed");
      return;
    }
    if (unf && synced) {
      phase = WAIT_IDLE;
      Plan("Await");
      return;
    }
    if (unf) {
      Violate("ErrCannotSync: the peer's turn is unfinished but we owe it a revocation");
      return;
    }
    if (owes) {
      phase = WAIT_IDLE;
      Plan("ResendRevocation");
      r = Blank();
      r.kind = M_RAA;
      r.h = lc.h - 1;
      Release(r, default(seq[tUpd]));
      return;
    }
    if (synced) {
      phase = WAIT_IDLE;
      if (me == 0) {
        phase = HOLD_IDLE;
      }
      Plan("Resume");
      return;
    }
    Violate("ErrCannotSync: the peer expects a revocation we never sent");
  }

  fun Plan(p: string) {
    print format("CTRACE {0} out plan {1}", name, p);
  }

  // ---------------------------------------------------------------------
  // The ledger's table helpers.
  // ---------------------------------------------------------------------

  // RemovableErr is the ledger's removable: the HTLC with the given key is
  // live in both current commitments, which is BOLT 2's "irrevocably
  // committed", and this turn has not removed it (rules U3, U6).
  fun RemovableErr(k: int, id: int): string {
    var i: int;

    if (!(k in lc.t) || !(k in rc.t)) {
      return "ErrNotRemovable";
    }
    if (lc.t[k].s != S_LIVE() || rc.t[k].s != S_LIVE()) {
      return "ErrNotRemovable";
    }
    while (i < sizeof(upd)) {
      if (upd[i].kind != M_ADD && upd[i].id == id) {
        return "ErrAlreadyRemoved";
      }
      i = i + 1;
    }
    return "";
  }
}

// ---------------------------------------------------------------------------
// Functions shared by the node, World and the monitors.
// ---------------------------------------------------------------------------

fun Key(owner: int, id: int): int {
  return owner * 1000 + id;
}

// SetKey sets the status of the entry with key k and keeps its lock kind.
// An entry the table does not hold gets a hash lock, as a Go map read of a
// missing key gives the zero LockKind; no honest run removes such an entry.
fun SetKey(t: tTable, k: int, s: int): tTable {
  var e: tEntry;

  if (k in t) {
    e = t[k];
    e.s = s;
    t[k] = e;
  } else {
    t += (k, (s = s, lk = L_HASH()));
  }
  return t;
}

// AddKey returns the table with a live entry of lock kind lk at key k, as
// an add creates it.
fun AddKey(t: tTable, k: int, lk: int): tTable {
  if (k in t) {
    t[k] = (s = S_LIVE(), lk = lk);
  } else {
    t += (k, (s = S_LIVE(), lk = lk));
  }
  return t;
}

// ApplySeq returns the table after the updates, all sent by sender, are
// applied in order: an add creates the sender's entry with the add's lock
// kind, a removal ends an entry the other node offered and keeps its lock.
fun ApplySeq(t: tTable, sender: int, u: seq[tUpd]): tTable {
  var i: int;

  while (i < sizeof(u)) {
    if (u[i].kind == M_ADD) {
      t = AddKey(t, Key(sender, u[i].id), u[i].lk);
    } else if (u[i].kind == M_FUL) {
      t = SetKey(t, Key(1 - sender, u[i].id), S_FULFILLED());
    } else {
      t = SetKey(t, Key(1 - sender, u[i].id), S_FAILED());
    }
    i = i + 1;
  }
  return t;
}

// NextId is the id the owner's next add must take: ids are allocated in
// order, so it is the number of HTLCs the owner has offered (rule U2).
fun NextId(t: tTable, owner: int): int {
  var k: int;
  var n: int;

  foreach (k in keys(t)) {
    if (k / 1000 == owner) {
      n = n + 1;
    }
  }
  return n;
}

fun Blank(): tMsg {
  return (kind = M_NOOP, id = 0, lk = L_HASH(), h = 0, d = default(tDigest),
    ok = true, nc = 0, nr = 0, unf = false);
}

fun UpdMsg(u: tUpd): tMsg {
  var m: tMsg;

  m = Blank();
  m.kind = u.kind;
  m.id = u.id;
  m.lk = u.lk;
  return m;
}

fun CsMsg(h: int, d: tDigest): tMsg {
  var m: tMsg;

  m = Blank();
  m.kind = M_CS;
  m.h = h;
  m.d = d;
  return m;
}

fun NodeName(n: int): string {
  if (n == 0) {
    return "A";
  }
  return "B";
}

fun B(b: bool): int {
  if (b) {
    return 1;
  }
  return 0;
}

// ---------------------------------------------------------------------------
// Trace printing. Every line a node prints starts with "CTRACE <node>",
// then "in" for an input the Go ledger would be given or "out" for what it
// would return. scripts/extract_traces.sh pulls these lines out of a P run.
// ---------------------------------------------------------------------------

// NodeWord names a node as the ledger's digest does: the lesser node id is
// "first".
fun NodeWord(n: int): string {
  if (n == 0) {
    return "first";
  }
  return "second";
}

fun LockName(lk: int): string {
  if (lk == L_POINT()) {
    return "point";
  }
  return "hash";
}

fun StatusName(s: int): string {
  if (s == S_LIVE()) {
    return "live";
  }
  if (s == S_FULFILLED()) {
    return "fulfilled";
  }
  return "failed";
}

// TableStr prints a table as the ledger's Commitment.canonical does: the
// first node's entries, then the second's, each by id, as
// offerer/id=status:lock.
fun TableStr(t: tTable): string {
  var s: string;
  var piece: string;
  var o: int;
  var id: int;

  s = "";
  while (o < 2) {
    id = 0;
    while (id < MaxId()) {
      if (Key(o, id) in t) {
        piece = format("{0}/{1}={2}:{3}", NodeWord(o), id,
          StatusName(t[Key(o, id)].s), LockName(t[Key(o, id)].lk));
        if (s == "") {
          s = piece;
        } else {
          s = format("{0} {1}", s, piece);
        }
      }
      id = id + 1;
    }
    o = o + 1;
  }
  return format("{{{0}}}", s);
}

// DigestStr prints a digest exactly as the ledger's Digest string.
fun DigestStr(d: tDigest): string {
  return format("owner={0} h={1} {2}", NodeWord(d.owner), d.h,
    TableStr(d.t));
}

fun UpdStr(u: tUpd): string {
  if (u.kind == M_ADD) {
    return format("add id={0} lock={1}", u.id, LockName(u.lk));
  }
  if (u.kind == M_FUL) {
    return format("fulfill id={0}", u.id);
  }
  return format("fail id={0}", u.id);
}

fun UpdsStr(u: seq[tUpd]): string {
  var s: string;
  var i: int;

  s = "";
  while (i < sizeof(u)) {
    if (s == "") {
      s = format("{0}", UpdStr(u[i]));
    } else {
      s = format("{0},{1}", s, UpdStr(u[i]));
    }
    i = i + 1;
  }
  return format("[{0}]", s);
}

fun MsgStr(m: tMsg): string {
  if (m.kind == M_ADD || m.kind == M_FUL || m.kind == M_FAIL) {
    return UpdStr((kind = m.kind, id = m.id, lk = m.lk));
  }
  if (m.kind == M_CS) {
    return format("cs h={0} ok={1} d={2}", m.h, B(m.ok), DigestStr(m.d));
  }
  if (m.kind == M_RAA) {
    return format("raa h={0}", m.h);
  }
  if (m.kind == M_NOOP) {
    return "noop";
  }
  if (m.kind == M_YIELD) {
    return "yield";
  }
  return format("reest nc={0} nr={1} unf={2}", m.nc, m.nr, B(m.unf));
}

fun CmdStr(c: Cmd, id: int, lk: int): string {
  if (c == C_ADD) {
    return format("add lock={0}", LockName(lk));
  }
  if (c == C_FUL) {
    return format("fulfill id={0}", id);
  }
  if (c == C_FAIL) {
    return format("fail id={0}", id);
  }
  if (c == C_SIGN) {
    return "sign";
  }
  return "request";
}

fun CommitStr(c: tCommit): string {
  return format("h={0} {1}", c.h, TableStr(c.t));
}

fun DiskStr(d: tDisk): string {
  var head: string;

  head = format("local=({0}) remote=({1})", CommitStr(d.lc),
    CommitStr(d.rc));
  if (d.rec == HOLDER_SIGNED) {
    return format("HolderSigned {0} upd={1} pending=({2})", head,
      UpdsStr(d.upd), DigestStr(d.pd));
  }
  if (d.rec == HOLDER_REVOKED) {
    return format("HolderRevoked {0} upd={1}", head, UpdsStr(d.upd));
  }
  if (d.rec == RESPONDER_ANSWERED) {
    return format("ResponderAnswered {0} pending=({1})", head,
      DigestStr(d.pd));
  }
  return format("AtRest {0}", head);
}

fun PhaseName(p: Phase): string {
  if (p == HOLD_IDLE) {
    return "HoldIdle";
  }
  if (p == BUILDING) {
    return "Building";
  }
  if (p == SIGNED) {
    return "Signed";
  }
  if (p == REVOKED) {
    return "Revoked";
  }
  if (p == WAIT_IDLE) {
    return "WaitIdle";
  }
  if (p == FOLLOWING) {
    return "Following";
  }
  if (p == ANSWERED) {
    return "Answered";
  }
  if (p == REESTABLISHING) {
    return "Reestablishing";
  }
  return "Failed";
}

fun IsHolder(p: Phase): bool {
  return p == HOLD_IDLE || p == BUILDING || p == SIGNED || p == REVOKED;
}

fun IsResting(p: Phase): bool {
  return p == HOLD_IDLE || p == WAIT_IDLE;
}
