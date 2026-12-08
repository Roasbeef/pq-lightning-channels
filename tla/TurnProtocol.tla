---------------------------- MODULE TurnProtocol ----------------------------
(***************************************************************************)
(* The turn-taking channel update protocol of docs/spec/turn-protocol.md,  *)
(* for two nodes, A (the lesser node id) and B.                            *)
(*                                                                         *)
(* The model has no amounts, scripts or signatures. An HTLC is a key       *)
(* <<offerer, id>> with a status, a commitment is a height and a table of  *)
(* statuses, and a signature is a record of who signed what with which     *)
(* leaf of the signer's stateful pq_funding_key. Both halves of a          *)
(* commitment_signed are one boolean, ok, which the environment can flip   *)
(* in flight.                                                              *)
(*                                                                         *)
(* Each node has a volatile state, mem, and a persisted state, disk. A cut *)
(* of the connection or a crash empties both message queues, and on        *)
(* reconnection each node rebuilds its state from disk and the peer's      *)
(* channel_reestablish. The persisted record is the Restored type of the   *)
(* Go ledger, and every action that changes it writes it before the        *)
(* messages it sends can be received.                                      *)
(*                                                                         *)
(* The Mut* constants each remove one rule of the spec. With all of them   *)
(* FALSE this is the protocol. tla/README.md says which property each      *)
(* mutant breaks.                                                          *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    MaxId,                 \* Each node offers HTLCs with ids 0..MaxId-1.
    MaxFaults,             \* Cuts plus crashes in one behaviour.
    MaxCorrupt,            \* commitment_signed messages corrupted in flight.
    MutOutOfTurnSig,       \* Allow commitment_signed out of turn (PR 867).
    MutSignBeforePersist,  \* Release a signature before the counter is written.
    MutReplayNewUpdates,   \* Rebuild an unfinished turn after reconnection.
    MutNoTurnBit,          \* Ignore the turn_unfinished field on reconnection.
    MutRevokeBeforeVerify, \* Revoke without checking the PQC half.
    MutNoYield             \* Never answer update_noop with yield.

Nodes == {"A", "B"}
Lesser == "A"
Users == {"uA", "uB"}
UNode(u) == IF u = "uA" THEN "A" ELSE "B"
Peer(n) == IF n = "A" THEN "B" ELSE "A"
Ids == 0..(MaxId - 1)
Keys == Nodes \X Ids
EmptyTable == [k \in Keys |-> "none"]

(* An update. k is "add", "ful" (update_fulfill_htlc) or "fail"            *)
(* (update_fail_htlc and update_fail_malformed_htlc). An add names the     *)
(* sender's new HTLC id, a removal names an HTLC the receiver offered.     *)
Upd(k, i) == [k |-> k, id |-> i]

ApplyOne(t, o, u) ==
    IF u.k = "add" THEN [t EXCEPT ![<<o, u.id>>] = "live"]
    ELSE [t EXCEPT ![<<Peer(o), u.id>>] = u.k]

RECURSIVE ApplySeq(_, _, _)
\* The table after the updates U, all sent by node o, are applied to t.
ApplySeq(t, o, U) ==
    IF U = <<>> THEN t ELSE ApplySeq(ApplyOne(t, o, Head(U)), o, Tail(U))

\* HTLC ids are allocated in order, so the next id is the number used.
NextId(t, o) == Cardinality({i \in Ids : t[<<o, i>>] # "none"})

RemovedIn(U, i) == \E j \in 1..Len(U) : U[j].k # "add" /\ U[j].id = i

\* An HTLC offered by owner may be removed when it is live in both current
\* commitments (irrevocably committed) and this turn has not removed it.
Removable(s, owner, i) ==
    /\ s.lt[<<owner, i>>] = "live"
    /\ s.rt[<<owner, i>>] = "live"
    /\ ~RemovedIn(s.upd, i)

(* Messages are uniform records so that TLC can compare any two.           *)
MsgOf(t, id, h, d, l, ok) ==
    [t |-> t, id |-> id, h |-> h, d |-> d, leaf |-> l, ok |-> ok]
UpdMsg(u) == MsgOf(u.k, u.id, 0, <<>>, 0, TRUE)
UpdMsgs(U) == [j \in 1..Len(U) |-> UpdMsg(U[j])]
NoopMsg == MsgOf("noop", 0, 0, <<>>, 0, TRUE)
YieldMsg == MsgOf("yield", 0, 0, <<>>, 0, TRUE)
CsMsg(h, d, l) == MsgOf("cs", 0, h, d, l, TRUE)
RaaMsg(h) == MsgOf("raa", 0, h, <<>>, 0, TRUE)

(* A released signature: signer used leaf on digest d, the commitment of   *)
(* owner at height h, sent with the turn updates upd.                      *)
SigRec(signer, owner, h, d, l, U) ==
    [signer |-> signer, owner |-> owner, h |-> h, d |-> d, leaf |-> l,
     upd |-> U]

(* A node's state. st is the phase; lh, lt are the node's current          *)
(* commitment; rh, rt the peer's current commitment as the node knows it;  *)
(* ph, pt, pl the commitment the node signed for the peer and has no       *)
(* revocation for yet (ph = 0 for none) and the leaf that signed it; upd   *)
(* the updates of the turn in progress; leaf the next unused leaf; req     *)
(* whether an update_noop is outstanding; opt is used by MutOutOfTurnSig   *)
(* only.                                                                   *)
InitMem(n) ==
    [st |-> IF n = Lesser THEN "HoldIdle" ELSE "WaitIdle",
     lh |-> 0, lt |-> EmptyTable, rh |-> 0, rt |-> EmptyTable,
     ph |-> 0, pt |-> EmptyTable, pl |-> 0,
     upd |-> <<>>, leaf |-> 1, req |-> FALSE, opt |-> FALSE]

Class(st) == IF st \in {"Signed", "Revoked", "Answered"} THEN st ELSE "Rest"

\* What is on disk for a node in state s: the Restored value of the ledger.
Project(s) ==
    [s EXCEPT !.st = Class(s.st),
              !.upd = IF Class(s.st) \in {"Signed", "Revoked"}
                      THEN s.upd ELSE <<>>,
              !.req = FALSE,
              !.opt = FALSE]

HolderPhases == {"HoldIdle", "Building", "Signed", "Revoked"}

(* The outcome of receiving a message. fail means a protocol violation:    *)
(* the receiver fails the channel. rev is the height the receiver revokes, *)
(* or -1. took means the receiver took the turn.                           *)
Ok(s, out, persist, sigs, rev, acc, took) ==
    [fail |-> FALSE, s |-> s, out |-> out, persist |-> persist,
     sigs |-> sigs, rev |-> rev, acc |-> acc, took |-> took]
Bad == [fail |-> TRUE, s |-> "none", out |-> <<>>, persist |-> FALSE,
        sigs |-> {}, rev |-> -1, acc |-> {}, took |-> FALSE]
Same(s) == Ok(s, <<>>, FALSE, {}, -1, {}, FALSE)

\* Receiving commitment_signed. Following: the other node's turn, answered
\* with revoke_and_ack and our commitment_signed. Revoked: the second
\* signature of our own turn, answered with the revoke_and_ack that ends it.
RecvSig(n, s, m) ==
    LET p == Peer(n)
        h == s.lh + 1
        mover == IF s.st = "Following" THEN p ELSE n
        t == ApplySeq(s.lt, mover, s.upd)
        good == /\ m.h = h
                /\ m.d = <<n, h, t>>
                /\ (m.ok \/ MutRevokeBeforeVerify)
        acc == IF m.ok THEN {h} ELSE {}
        h2 == s.rh + 1
        d2 == <<p, h2, t>>
    IN
    IF s.st = "Following" THEN
        IF ~good THEN Bad
        ELSE Ok([s EXCEPT !.st = "Answered", !.lh = h, !.lt = t,
                          !.ph = h2, !.pt = t, !.pl = s.leaf,
                          !.leaf = s.leaf + 1, !.upd = <<>>],
                <<RaaMsg(s.lh), CsMsg(h2, d2, s.leaf)>>, TRUE,
                {SigRec(n, p, h2, d2, s.leaf, <<>>)}, s.lh, acc, FALSE)
    ELSE IF s.st = "Revoked" THEN
        IF ~good THEN Bad
        ELSE Ok([s EXCEPT !.st = "WaitIdle", !.lh = h, !.lt = t,
                          !.upd = <<>>, !.req = FALSE],
                <<RaaMsg(s.lh)>>, TRUE, {}, s.lh, acc, FALSE)
    ELSE IF MutOutOfTurnSig THEN Same(s)
    ELSE Bad

Recv(n, s, m) ==
    LET p == Peer(n) IN
    CASE m.t = "noop" ->
            IF s.st = "HoldIdle" /\ ~MutNoYield
            THEN Ok([s EXCEPT !.st = "WaitIdle"], <<YieldMsg>>, FALSE, {},
                    -1, {}, FALSE)
            ELSE Same(s)
      [] m.t = "yield" ->
            IF s.st = "WaitIdle" /\ s.req
            THEN Ok([s EXCEPT !.st = "HoldIdle", !.req = FALSE,
                              !.opt = FALSE],
                    <<>>, FALSE, {}, -1, {}, TRUE)
            ELSE Bad
      [] m.t = "add" ->
            IF /\ s.st \in {"WaitIdle", "Following"}
               /\ m.id \in Ids
               /\ m.id = NextId(ApplySeq(s.lt, p, s.upd), p)
            THEN Same([s EXCEPT !.st = "Following", !.req = FALSE,
                                !.opt = FALSE,
                                !.upd = Append(@, Upd("add", m.id))])
            ELSE Bad
      [] m.t \in {"ful", "fail"} ->
            IF /\ s.st \in {"WaitIdle", "Following"}
               /\ m.id \in Ids
               /\ Removable(s, n, m.id)
            THEN Same([s EXCEPT !.st = "Following", !.req = FALSE,
                                !.opt = FALSE,
                                !.upd = Append(@, Upd(m.t, m.id))])
            ELSE Bad
      [] m.t = "cs" -> RecvSig(n, s, m)
      [] m.t = "raa" ->
            IF s.st = "Signed" /\ m.h = s.rh
            THEN Ok([s EXCEPT !.st = "Revoked", !.rh = s.ph, !.rt = s.pt,
                              !.ph = 0, !.pt = EmptyTable, !.pl = 0],
                    <<>>, TRUE, {}, -1, {}, FALSE)
            ELSE IF s.st = "Answered" /\ m.h = s.rh
            THEN Ok([s EXCEPT !.st = "HoldIdle", !.rh = s.ph, !.rt = s.pt,
                              !.ph = 0, !.pt = EmptyTable, !.pl = 0,
                              !.req = FALSE, !.opt = FALSE],
                    <<>>, TRUE, {}, -1, {}, TRUE)
            ELSE Bad

\* The holder signs the other node's next commitment.
SignRes(n, s) ==
    LET p == Peer(n)
        h == s.rh + 1
        t == ApplySeq(s.rt, n, s.upd)
        d == <<p, h, t>>
    IN [s |-> [s EXCEPT !.st = "Signed", !.ph = h, !.pt = t, !.pl = s.leaf,
                        !.leaf = s.leaf + 1],
        msg |-> CsMsg(h, d, s.leaf),
        sig |-> SigRec(n, p, h, d, s.leaf, s.upd)]

\* MutOutOfTurnSig only: a node waiting for yield signs the other node's
\* next commitment with no changes of its own, as PR 867 allows.
OptSignRes(n, s) ==
    LET p == Peer(n)
        h == s.rh + 1
        d == <<p, h, s.rt>>
    IN [s |-> [s EXCEPT !.leaf = s.leaf + 1, !.opt = TRUE],
        msg |-> CsMsg(h, d, s.leaf),
        sig |-> SigRec(n, p, h, d, s.leaf, <<>>)]

(* channel_reestablish: BOLT 2's two counters and the one field this       *)
(* protocol adds, turn_unfinished.                                         *)
ReestMsg(d) ==
    [nc |-> d.lh + 1, nr |-> d.rh, unf |-> d.st \in {"Signed", "Revoked"}]

OkR(s, out, sigs) == [ok |-> TRUE, s |-> s, out |-> out, sigs |-> sigs]
BadR == [ok |-> FALSE, s |-> "none", out |-> <<>>, sigs |-> {}]

\* Node n with persisted state d answers the peer's channel_reestablish r.
Reest(n, d, r) ==
    LET p == Peer(n)
        owes == d.lh > 0 /\ r.nr = d.lh - 1
        synced == r.nr = d.lh
        lacks == d.ph > 0 /\ r.nc = d.ph
        has == IF d.ph > 0 THEN r.nc = d.ph + 1 ELSE r.nc = d.rh + 1
        unf == r.unf /\ ~MutNoTurnBit
        base == [d EXCEPT !.req = FALSE, !.opt = FALSE]
        dig == <<p, d.ph, d.pt>>
        resend == CsMsg(d.ph, dig, d.pl)
    IN
    CASE d.st = "Signed" ->
            IF ~(synced /\ (lacks \/ has) /\ ~r.unf) THEN BadR
            ELSE IF lacks /\ MutReplayNewUpdates
            THEN OkR([base EXCEPT !.st = "HoldIdle", !.ph = 0,
                                  !.pt = EmptyTable, !.pl = 0, !.upd = <<>>],
                     <<>>, {})
            ELSE IF lacks
            THEN OkR(base, UpdMsgs(d.upd) \o <<resend>>,
                     {SigRec(n, p, d.ph, dig, d.pl, d.upd)})
            ELSE OkR(base, <<>>, {})
      [] d.st = "Revoked" ->
            IF synced /\ has /\ ~r.unf THEN OkR(base, <<>>, {}) ELSE BadR
      [] d.st = "Answered" ->
            IF /\ (owes \/ synced)
               /\ (lacks \/ has)
               /\ (r.unf \/ (synced /\ has))
            THEN OkR(base,
                     (IF owes THEN <<RaaMsg(d.lh - 1)>> ELSE <<>>)
                        \o (IF lacks THEN <<resend>> ELSE <<>>),
                     IF lacks THEN {SigRec(n, p, d.ph, dig, d.pl, <<>>)}
                     ELSE {})
            ELSE BadR
      [] d.st = "Rest" ->
            IF ~has THEN BadR
            ELSE IF unf
            THEN IF synced THEN OkR([base EXCEPT !.st = "WaitIdle"], <<>>, {})
                 ELSE BadR
            ELSE IF owes
            THEN OkR([base EXCEPT !.st = "WaitIdle"], <<RaaMsg(d.lh - 1)>>, {})
            ELSE IF synced
            THEN OkR([base EXCEPT !.st = IF n = Lesser THEN "HoldIdle"
                                             ELSE "WaitIdle"], <<>>, {})
            ELSE BadR

InitSent ==
    {SigRec(Peer(n), n, 0, <<n, 0, EmptyTable>>, 0, <<>>) : n \in Nodes}

(***************************************************************************
--algorithm TurnProtocol
variables
    mem = [n \in Nodes |-> InitMem(n)],
    disk = [n \in Nodes |-> Project(InitMem(n))],
    net = [n \in Nodes |-> <<>>],   \* net[n]: messages in flight to n.
    conn = TRUE,
    dirty = [n \in Nodes |-> FALSE], \* MutSignBeforePersist only.
    failed = FALSE,
    faults = 0,
    corrupt = 0,
    wants = [n \in Nodes |-> FALSE],
    \* Ghost state for the properties.
    sent = InitSent,
    revokedBelow = [n \in Nodes |-> 0],
    acceptedOK = [n \in Nodes |-> {0}];

define
    Holder(n) == mem[n].st \in HolderPhases
    Resting(n) == mem[n].st \in {"HoldIdle", "WaitIdle"}
    Live(n) == conn /\ ~failed /\ ~dirty[n]
    Unrevoked(n) == {x \in sent : x.owner = n /\ x.h >= revokedBelow[n]}
end define;

\* The protocol engine of each node: receiving, signing in turn, asking for
\* the turn. It is weakly fair: a node does not stall.
fair process proto \in Nodes
begin
P:
  while TRUE do
    either
        await Live(self) /\ net[self] # <<>>;
        with r = Recv(self, mem[self], Head(net[self])) do
            if r.fail then
                failed := TRUE;
                net := [net EXCEPT ![self] = Tail(@)];
            else
                net := [net EXCEPT ![self] = Tail(@),
                                   ![Peer(self)] = @ \o r.out];
                mem[self] := r.s;
                if r.persist then
                    disk[self] := Project(r.s);
                end if;
                sent := sent \cup r.sigs;
                if r.rev >= 0 then
                    revokedBelow[self] := r.rev + 1;
                end if;
                acceptedOK[self] := acceptedOK[self] \cup r.acc;
                if r.took then
                    wants[self] := FALSE;
                end if;
            end if;
        end with;
    or
        await Live(self) /\ mem[self].st = "Building";
        with r = SignRes(self, mem[self]) do
            mem[self] := r.s;
            if MutSignBeforePersist then
                dirty[self] := TRUE;
            else
                disk[self] := Project(r.s);
            end if;
            net := [net EXCEPT ![Peer(self)] = Append(@, r.msg)];
            sent := sent \cup {r.sig};
        end with;
    or
        await /\ Live(self) /\ wants[self]
              /\ mem[self].st = "WaitIdle" /\ ~mem[self].req;
        mem[self] := [mem[self] EXCEPT !.req = TRUE];
        net := [net EXCEPT ![Peer(self)] = Append(@, NoopMsg)];
    or
        await /\ MutOutOfTurnSig /\ Live(self)
              /\ mem[self].st = "WaitIdle" /\ mem[self].req
              /\ ~mem[self].opt;
        with r = OptSignRes(self, mem[self]) do
            mem[self] := r.s;
            disk[self] := Project(r.s);
            net := [net EXCEPT ![Peer(self)] = Append(@, r.msg)];
            sent := sent \cup {r.sig};
        end with;
    or
        await dirty[self];
        disk[self] := Project(mem[self]);
        dirty[self] := FALSE;
    end either;
  end while;
end process;

\* The application on each node: adding and removing HTLCs in its own turn,
\* and coming to want the turn. It is not fair: it may never act.
process user \in Users
begin
U:
  while TRUE do
    either
        await /\ Live(UNode(self))
              /\ mem[UNode(self)].st \in {"HoldIdle", "Building"}
              /\ NextId(ApplySeq(mem[UNode(self)].lt, UNode(self),
                                 mem[UNode(self)].upd), UNode(self))
                 < MaxId;
        with n = UNode(self),
             i = NextId(ApplySeq(mem[n].lt, n, mem[n].upd), n) do
            mem[n] := [mem[n] EXCEPT !.st = "Building",
                                     !.upd = Append(@, Upd("add", i))];
            net := [net EXCEPT ![Peer(n)] = Append(@, UpdMsg(Upd("add", i)))];
        end with;
    or
        with n = UNode(self), i \in Ids, k \in {"ful", "fail"} do
            await /\ Live(n)
                  /\ mem[n].st \in {"HoldIdle", "Building"}
                  /\ Removable(mem[n], Peer(n), i);
            mem[n] := [mem[n] EXCEPT !.st = "Building",
                                     !.upd = Append(@, Upd(k, i))];
            net := [net EXCEPT ![Peer(n)] = Append(@, UpdMsg(Upd(k, i)))];
        end with;
    or
        await ~failed /\ ~wants[UNode(self)] /\ ~Holder(UNode(self));
        wants[UNode(self)] := TRUE;
    end either;
  end while;
end process;

\* Faults: a cut connection, a crash, a corrupted signature. Not fair.
process env = "env"
begin
E:
  while TRUE do
    either
        await conn /\ ~failed /\ faults < MaxFaults;
        with c \in {"cut"} \cup Nodes do
            conn := FALSE;
            net := [n \in Nodes |-> <<>>];
            faults := faults + 1;
            if c \in Nodes then
                \* A crash loses what was not written.
                dirty[c] := FALSE;
            end if;
        end with;
    or
        await conn /\ ~failed /\ corrupt < MaxCorrupt;
        with n \in Nodes,
             i \in {j \in 1..Len(net[n]) : net[n][j].t = "cs" /\ net[n][j].ok} do
            net[n][i].ok := FALSE;
            corrupt := corrupt + 1;
        end with;
    end either;
  end while;
end process;

\* Reconnection: both nodes rebuild from disk and exchange
\* channel_reestablish, then each sends what its plan says. Fair.
fair process link = "link"
begin
L:
  while TRUE do
    either
        await ~conn /\ ~failed /\ ~dirty["A"] /\ ~dirty["B"];
        with ra = Reest("A", disk["A"], ReestMsg(disk["B"])),
             rb = Reest("B", disk["B"], ReestMsg(disk["A"])) do
            if ra.ok /\ rb.ok then
                mem := [n \in Nodes |-> IF n = "A" THEN ra.s ELSE rb.s];
                disk := [n \in Nodes |-> Project(IF n = "A" THEN ra.s
                                                 ELSE rb.s)];
                net := [n \in Nodes |-> IF n = "A" THEN rb.out ELSE ra.out];
                sent := sent \cup ra.sigs \cup rb.sigs;
                conn := TRUE;
            else
                failed := TRUE;
            end if;
        end with;
    or
        \* A failed channel is a final state, not a deadlock.
        await failed;
        skip;
    end either;
  end while;
end process;

end algorithm;
***************************************************************************)
\* BEGIN TRANSLATION
VARIABLES mem, disk, net, conn, dirty, failed, faults, corrupt, wants, sent, 
          revokedBelow, acceptedOK

(* define statement *)
Holder(n) == mem[n].st \in HolderPhases
Resting(n) == mem[n].st \in {"HoldIdle", "WaitIdle"}
Live(n) == conn /\ ~failed /\ ~dirty[n]
Unrevoked(n) == {x \in sent : x.owner = n /\ x.h >= revokedBelow[n]}


vars == << mem, disk, net, conn, dirty, failed, faults, corrupt, wants, sent, 
           revokedBelow, acceptedOK >>

ProcSet == (Nodes) \cup (Users) \cup {"env"} \cup {"link"}

Init == (* Global variables *)
        /\ mem = [n \in Nodes |-> InitMem(n)]
        /\ disk = [n \in Nodes |-> Project(InitMem(n))]
        /\ net = [n \in Nodes |-> <<>>]
        /\ conn = TRUE
        /\ dirty = [n \in Nodes |-> FALSE]
        /\ failed = FALSE
        /\ faults = 0
        /\ corrupt = 0
        /\ wants = [n \in Nodes |-> FALSE]
        /\ sent = InitSent
        /\ revokedBelow = [n \in Nodes |-> 0]
        /\ acceptedOK = [n \in Nodes |-> {0}]

proto(self) == /\ \/ /\ Live(self) /\ net[self] # <<>>
                     /\ LET r == Recv(self, mem[self], Head(net[self])) IN
                          IF r.fail
                             THEN /\ failed' = TRUE
                                  /\ net' = [net EXCEPT ![self] = Tail(@)]
                                  /\ UNCHANGED << mem, disk, wants, sent, 
                                                  revokedBelow, acceptedOK >>
                             ELSE /\ net' = [net EXCEPT ![self] = Tail(@),
                                                        ![Peer(self)] = @ \o r.out]
                                  /\ mem' = [mem EXCEPT ![self] = r.s]
                                  /\ IF r.persist
                                        THEN /\ disk' = [disk EXCEPT ![self] = Project(r.s)]
                                        ELSE /\ TRUE
                                             /\ disk' = disk
                                  /\ sent' = (sent \cup r.sigs)
                                  /\ IF r.rev >= 0
                                        THEN /\ revokedBelow' = [revokedBelow EXCEPT ![self] = r.rev + 1]
                                        ELSE /\ TRUE
                                             /\ UNCHANGED revokedBelow
                                  /\ acceptedOK' = [acceptedOK EXCEPT ![self] = acceptedOK[self] \cup r.acc]
                                  /\ IF r.took
                                        THEN /\ wants' = [wants EXCEPT ![self] = FALSE]
                                        ELSE /\ TRUE
                                             /\ wants' = wants
                                  /\ UNCHANGED failed
                     /\ dirty' = dirty
                  \/ /\ Live(self) /\ mem[self].st = "Building"
                     /\ LET r == SignRes(self, mem[self]) IN
                          /\ mem' = [mem EXCEPT ![self] = r.s]
                          /\ IF MutSignBeforePersist
                                THEN /\ dirty' = [dirty EXCEPT ![self] = TRUE]
                                     /\ disk' = disk
                                ELSE /\ disk' = [disk EXCEPT ![self] = Project(r.s)]
                                     /\ dirty' = dirty
                          /\ net' = [net EXCEPT ![Peer(self)] = Append(@, r.msg)]
                          /\ sent' = (sent \cup {r.sig})
                     /\ UNCHANGED <<failed, wants, revokedBelow, acceptedOK>>
                  \/ /\ /\ Live(self) /\ wants[self]
                        /\ mem[self].st = "WaitIdle" /\ ~mem[self].req
                     /\ mem' = [mem EXCEPT ![self] = [mem[self] EXCEPT !.req = TRUE]]
                     /\ net' = [net EXCEPT ![Peer(self)] = Append(@, NoopMsg)]
                     /\ UNCHANGED <<disk, dirty, failed, wants, sent, revokedBelow, acceptedOK>>
                  \/ /\ /\ MutOutOfTurnSig /\ Live(self)
                        /\ mem[self].st = "WaitIdle" /\ mem[self].req
                        /\ ~mem[self].opt
                     /\ LET r == OptSignRes(self, mem[self]) IN
                          /\ mem' = [mem EXCEPT ![self] = r.s]
                          /\ disk' = [disk EXCEPT ![self] = Project(r.s)]
                          /\ net' = [net EXCEPT ![Peer(self)] = Append(@, r.msg)]
                          /\ sent' = (sent \cup {r.sig})
                     /\ UNCHANGED <<dirty, failed, wants, revokedBelow, acceptedOK>>
                  \/ /\ dirty[self]
                     /\ disk' = [disk EXCEPT ![self] = Project(mem[self])]
                     /\ dirty' = [dirty EXCEPT ![self] = FALSE]
                     /\ UNCHANGED <<mem, net, failed, wants, sent, revokedBelow, acceptedOK>>
               /\ UNCHANGED << conn, faults, corrupt >>

user(self) == /\ \/ /\ /\ Live(UNode(self))
                       /\ mem[UNode(self)].st \in {"HoldIdle", "Building"}
                       /\ NextId(ApplySeq(mem[UNode(self)].lt, UNode(self),
                                          mem[UNode(self)].upd), UNode(self))
                          < MaxId
                    /\ LET n == UNode(self) IN
                         LET i == NextId(ApplySeq(mem[n].lt, n, mem[n].upd), n) IN
                           /\ mem' = [mem EXCEPT ![n] = [mem[n] EXCEPT !.st = "Building",
                                                                       !.upd = Append(@, Upd("add", i))]]
                           /\ net' = [net EXCEPT ![Peer(n)] = Append(@, UpdMsg(Upd("add", i)))]
                    /\ wants' = wants
                 \/ /\ LET n == UNode(self) IN
                         \E i \in Ids:
                           \E k \in {"ful", "fail"}:
                             /\ /\ Live(n)
                                /\ mem[n].st \in {"HoldIdle", "Building"}
                                /\ Removable(mem[n], Peer(n), i)
                             /\ mem' = [mem EXCEPT ![n] = [mem[n] EXCEPT !.st = "Building",
                                                                         !.upd = Append(@, Upd(k, i))]]
                             /\ net' = [net EXCEPT ![Peer(n)] = Append(@, UpdMsg(Upd(k, i)))]
                    /\ wants' = wants
                 \/ /\ ~failed /\ ~wants[UNode(self)] /\ ~Holder(UNode(self))
                    /\ wants' = [wants EXCEPT ![UNode(self)] = TRUE]
                    /\ UNCHANGED <<mem, net>>
              /\ UNCHANGED << disk, conn, dirty, failed, faults, corrupt, sent, 
                              revokedBelow, acceptedOK >>

env == /\ \/ /\ conn /\ ~failed /\ faults < MaxFaults
             /\ \E c \in {"cut"} \cup Nodes:
                  /\ conn' = FALSE
                  /\ net' = [n \in Nodes |-> <<>>]
                  /\ faults' = faults + 1
                  /\ IF c \in Nodes
                        THEN /\ dirty' = [dirty EXCEPT ![c] = FALSE]
                        ELSE /\ TRUE
                             /\ dirty' = dirty
             /\ UNCHANGED corrupt
          \/ /\ conn /\ ~failed /\ corrupt < MaxCorrupt
             /\ \E n \in Nodes:
                  \E i \in {j \in 1..Len(net[n]) : net[n][j].t = "cs" /\ net[n][j].ok}:
                    /\ net' = [net EXCEPT ![n][i].ok = FALSE]
                    /\ corrupt' = corrupt + 1
             /\ UNCHANGED <<conn, dirty, faults>>
       /\ UNCHANGED << mem, disk, failed, wants, sent, revokedBelow, 
                       acceptedOK >>

link == /\ \/ /\ ~conn /\ ~failed /\ ~dirty["A"] /\ ~dirty["B"]
              /\ LET ra == Reest("A", disk["A"], ReestMsg(disk["B"])) IN
                   LET rb == Reest("B", disk["B"], ReestMsg(disk["A"])) IN
                     IF ra.ok /\ rb.ok
                        THEN /\ mem' = [n \in Nodes |-> IF n = "A" THEN ra.s ELSE rb.s]
                             /\ disk' = [n \in Nodes |-> Project(IF n = "A" THEN ra.s
                                                                 ELSE rb.s)]
                             /\ net' = [n \in Nodes |-> IF n = "A" THEN rb.out ELSE ra.out]
                             /\ sent' = (sent \cup ra.sigs \cup rb.sigs)
                             /\ conn' = TRUE
                             /\ UNCHANGED failed
                        ELSE /\ failed' = TRUE
                             /\ UNCHANGED << mem, disk, net, conn, sent >>
           \/ /\ failed
              /\ TRUE
              /\ UNCHANGED <<mem, disk, net, conn, failed, sent>>
        /\ UNCHANGED << dirty, faults, corrupt, wants, revokedBelow, 
                        acceptedOK >>

Next == env \/ link
           \/ (\E self \in Nodes: proto(self))
           \/ (\E self \in Users: user(self))

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in Nodes : WF_vars(proto(self))
        /\ WF_vars(link)

\* END TRANSLATION

-----------------------------------------------------------------------------
(* Properties. docs/spec/turn-protocol.md numbers them P1 to P8.           *)

\* P1a. For each owner and height, every signature released is for the same
\* commitment, with the same leaf and the same turn updates. This is also
\* exact replay (P5): a retransmission is the original.
ExactReplay ==
    \A x, y \in sent : x.owner = y.owner /\ x.h = y.h => x = y

\* P1b. A node has at most one signed commitment beyond its current one, and
\* the channel has at most one such commitment in flight at a time.
OneInFlight ==
    /\ \A n \in Nodes : Cardinality(Unrevoked(n)) <= 2
    /\ Cardinality(Unrevoked("A")) + Cardinality(Unrevoked("B")) <= 3

\* P2. When neither node is in a turn, both hold the same commitments.
Agreement ==
    Resting("A") /\ Resting("B") =>
        /\ mem["A"].lh = mem["B"].lh /\ mem["A"].lt = mem["B"].lt
        /\ mem["A"].rh = mem["B"].lh /\ mem["A"].rt = mem["B"].lt
        /\ mem["B"].rh = mem["A"].lh /\ mem["B"].rt = mem["A"].lt

\* P3. A node revokes height k only after accepting height k+1 with both
\* halves valid.
BothHalves ==
    \A n \in Nodes : \A k \in 0..(revokedBelow[n] - 1) : k + 1 \in acceptedOK[n]

\* P4. No leaf of a node's pq_funding_key signs two different messages.
NoLeafReuse ==
    \A x, y \in sent : x.signer = y.signer /\ x.leaf = y.leaf => x.d = y.d

\* P4, the mechanism: every leaf a node has released is below the counter on
\* its disk.
CounterPersisted ==
    \A x \in sent : x.signer \in Nodes /\ x.leaf > 0 =>
        x.leaf < disk[x.signer].leaf

\* P6. At most one node holds the turn.
TurnExclusive == ~(Holder("A") /\ Holder("B"))

\* P7. Honest nodes never fail the channel; only a corrupted signature does.
HonestNeverFails == failed => corrupt > 0

\* The model's own discipline: what is on disk is the projection of the
\* node's state, so nothing that must be persisted was left unwritten.
PersistDiscipline ==
    \A n \in Nodes : conn /\ ~dirty[n] => disk[n] = Project(mem[n])

\* A witness, not a property: it must be violated, which shows the model
\* reaches a removal locked in by both nodes after a reconnection. check.sh
\* fails if TLC cannot violate it.
NoRemovalAfterFault ==
    ~(/\ faults > 0
      /\ Resting("A") /\ Resting("B")
      /\ \E k \in Keys : mem["A"].lt[k] \in {"ful", "fail"})

\* P8. A node that wants the turn gets it, unless the channel fails.
TurnLiveness == \A n \in Nodes : wants[n] ~> (Holder(n) \/ failed)

=============================================================================
