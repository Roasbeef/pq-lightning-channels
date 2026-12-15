import PqChain.Pair.Frame

/-!
  # The two-node world on bytes

  `WWorld` is the world of `PqChain.Pair.World` with byte strings in
  flight: a node sends each message as `Material.enc` encodes it, and the
  receiver decodes the front of its queue with `Material.dec` against its
  own ledger before its ledger sees it. An input that does not decode, or
  that the ledger rejects, fails the channel. On reconnection each node
  sends its `channel_reestablish` as bytes, and the other decodes it with
  `Material.decReest`.

  A node sends only messages whose fields fit BOLT 2's `u64` fields
  (`Msg.Fits`): a step that would send one that does not is not taken.

  `wreach_sim` proves that every world the byte-level world reaches is the
  encoding (`embed`) of a world the message world reaches, under the
  material's law `Material.Opens`. So the theorems of `PqChain.Pair.Props`
  hold of the byte-level world: `wired_never_fails` (P8),
  `wired_one_holder` (P6) and `wired_agreement` (P2). `wxstep_complete`
  proves the converse for single steps: a step of the message world from a
  reachable world, whose messages fit, is a step of the byte-level world
  between the encodings. Together they say that on bytes the nodes take
  the same steps, and that every message a node sends decodes at the other
  node to that message.
-/

namespace PqChain.Pair

open PqChannels.Ledger PqChain.Wire

/-- **Two nodes and the network, on bytes.** -/
structure WWorld where
  /-- One node's ledger. -/
  x : Ledger
  /-- The other node's ledger. -/
  y : Ledger
  /-- The bytes in flight to `x`, one string for each message. -/
  toX : List (List UInt8)
  /-- The bytes in flight to `y`. -/
  toY : List (List UInt8)
  /-- Whether the connection is up. -/
  up : Bool
  /-- Whether a node has failed the channel. -/
  failed : Bool

/-- The same world with the two nodes' names exchanged. -/
def WWorld.swap (w : WWorld) : WWorld := ⟨w.y, w.x, w.toY, w.toX, w.up, w.failed⟩

@[simp] theorem WWorld.swap_swap (w : WWorld) : w.swap.swap = w := rfl

/-- The byte-level form of a world: each message in flight encoded. -/
def embed (M : Material) (w : World) : WWorld :=
  ⟨w.x, w.y, w.toX.map M.enc, w.toY.map M.enc, w.up, w.failed⟩

theorem embed_swap (M : Material) (w : World) : embed M w.swap = (embed M w).swap := rfl

/-- **A step of node `x`, or of the link, on bytes.** -/
inductive WXStep (M : Material) : WWorld → Kind → WWorld → Prop
  /-- `x` runs a local command and sends the messages encoded. -/
  | cmd (w : WWorld) (c : Cmd) (l : Ledger) (s : PqChannels.Ledger.Step) (hup : w.up = true)
      (hok : w.failed = false) (h : w.x.exec c.op = .ok (l, s))
      (hfit : ∀ m ∈ s.send, m.Fits) :
      WXStep M w (.cmd c) { w with x := l, toY := w.toY ++ s.send.map M.enc }
  /-- `x` decodes the bytes at the front of its queue, and its ledger
  accepts the message. -/
  | recv (w : WWorld) (bs : List UInt8) (rest : List (List UInt8)) (m : Msg) (l : Ledger)
      (s : PqChannels.Ledger.Step) (hup : w.up = true) (hok : w.failed = false) (hq : w.toX = bs :: rest)
      (hd : M.dec w.x bs = some m) (h : w.x.exec (.receive m) = .ok (l, s))
      (hfit : ∀ m ∈ s.send, m.Fits) :
      WXStep M w .recv { w with x := l, toX := rest, toY := w.toY ++ s.send.map M.enc }
  /-- The bytes at the front do not decode, or the ledger rejects the
  message: the channel fails. -/
  | reject (w : WWorld) (bs : List UInt8) (rest : List (List UInt8)) (hup : w.up = true)
      (hok : w.failed = false) (hq : w.toX = bs :: rest)
      (h : M.dec w.x bs = none ∨ ∃ m e, M.dec w.x bs = some m ∧ w.x.exec (.receive m) = .error e) :
      WXStep M w .recv { w with toX := rest, failed := true }
  /-- The connection is lost: every byte in flight is lost. -/
  | cut (w : WWorld) (hup : w.up = true) (hok : w.failed = false) :
      WXStep M w .cut { w with up := false, toX := [], toY := [] }
  /-- The connection comes back: each node decodes the other's
  `channel_reestablish`, and sends the messages of its plan encoded. -/
  | link (w : WWorld) (rx ry : Reest) (lx ly : Ledger) (sx sy : PqChannels.Ledger.Step) (hdown : w.up = false)
      (hok : w.failed = false) (hfr : (reest w.x).Fits ∧ (reest w.y).Fits)
      (hrx : M.decReest (M.encReest (reest w.y)) = some rx)
      (hry : M.decReest (M.encReest (reest w.x)) = some ry)
      (hx : w.x.exec (.reconnect rx) = .ok (lx, sx))
      (hy : w.y.exec (.reconnect ry) = .ok (ly, sy))
      (hfit : (∀ m ∈ sx.send, m.Fits) ∧ ∀ m ∈ sy.send, m.Fits) :
      WXStep M w .link ⟨lx, ly, sy.send.map M.enc, sx.send.map M.enc, true, false⟩
  /-- The connection comes back and a node cannot decode or cannot
  reestablish: the channel fails. -/
  | linkFail (w : WWorld) (hdown : w.up = false) (hok : w.failed = false)
      (hfr : (reest w.x).Fits ∧ (reest w.y).Fits)
      (h : (∀ r, M.decReest (M.encReest (reest w.y)) = some r → ∀ p, w.x.exec (.reconnect r) ≠ .ok p) ∨
        (∀ r, M.decReest (M.encReest (reest w.x)) = some r → ∀ p, w.y.exec (.reconnect r) ≠ .ok p)) :
      WXStep M w .link { w with failed := true }

/-- **A step of the byte-level world**: of `x`, or of `y` as a step of `x`
in the swapped world. -/
def WStep (M : Material) (w : WWorld) : Side × Kind → WWorld → Prop
  | (.x, k), w' => WXStep M w k w'
  | (.y, k), w' => WXStep M w.swap k w'.swap

/-- **The worlds the byte-level world reaches** from a new channel. -/
inductive WReach (M : Material) : WWorld → Prop
  | init : WReach M (embed M World.init)
  | step {w w' : WWorld} (a : Side × Kind) : WReach M w → WStep M w a w' → WReach M w'

/-! ## From bytes to messages -/

/-- Every message in flight fits. -/
def World.Fits (w : World) : Prop := (∀ m ∈ w.toX, m.Fits) ∧ ∀ m ∈ w.toY, m.Fits

/-- No step of `x` fails the channel. -/
def Safe (w : World) : Prop := ∀ k w', XStep w k w' → w'.failed = false

theorem reach_safe {w : World} (h : Reach w) : Safe w :=
  fun k _ hs => step_never_fails (a := (.x, k)) h hs

theorem reach_safe_swap {w : World} (h : Reach w) : Safe w.swap := fun k w' hs => by
  have := step_never_fails (a := (.y, k)) (w' := w'.swap) h (by simpa [Step] using hs)
  simpa using this

/-- In a safe world, the message at the front of `x`'s queue is accepted. -/
theorem front_accepted {w : World} {m : Msg} {rest : List Msg} (hs : Safe w) (hup : w.up = true)
    (hok : w.failed = false) (hq : w.toX = m :: rest) : ∃ p, w.x.exec (.receive m) = .ok p := by
  cases he : w.x.exec (.receive m) with
  | ok p => exact ⟨p, rfl⟩
  | error e =>
    have := hs _ _ (XStep.reject w m rest e hup hok hq he)
    simp at this

/-- **A step of `x` on bytes is a step of `x` on messages**, between the
encodings, from a safe world with normal and fitting messages in flight. -/
theorem wxstep_sim (M : Material) (hM : M.Opens) {w : World} {k : Kind} {ww' : WWorld}
    (hs : Safe w) (hn : w.Normal) (hf : w.Fits) (h : WXStep M (embed M w) k ww') :
    ∃ w', XStep w k w' ∧ ww' = embed M w' ∧ w'.Fits := by
  obtain ⟨x, y, tx, ty, up, f⟩ := w
  cases h with
  | cmd c l s hup hok h hfit =>
    refine ⟨_, XStep.cmd _ c l s hup hok h, ?_, hf.1, ?_⟩
    · simp [embed]
    · intro m hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hf.2 m hm
      · exact hfit m hm
  | recv bs rest m' l s hup hok hq hd h hfit =>
    simp only [embed] at hq hd h
    cases tx with
    | nil => cases hq
    | cons m tx =>
      simp only [List.map_cons, List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have hacc := front_accepted (w := ⟨x, y, m :: tx, ty, up, f⟩) hs hup hok rfl
      have hde := M.dec_enc hM (hn.2.2.1 m (List.mem_cons_self ..)) (hf.1 m (List.mem_cons_self ..))
        hacc
      rw [hde] at hd
      cases hd
      refine ⟨_, XStep.recv _ _ tx l s hup hok rfl h, ?_, ?_, ?_⟩
      · simp [embed]
      · exact fun m' hm' => hf.1 m' (List.mem_cons_of_mem _ hm')
      · intro m' hm'
        rcases List.mem_append.1 hm' with hm' | hm'
        · exact hf.2 m' hm'
        · exact hfit m' hm'
  | reject bs rest hup hok hq h =>
    simp only [embed] at hq h
    cases tx with
    | nil => cases hq
    | cons m tx =>
      simp only [List.map_cons, List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      obtain ⟨p, hp⟩ := front_accepted (w := ⟨x, y, m :: tx, ty, up, f⟩) hs hup hok rfl
      have hde := M.dec_enc hM (hn.2.2.1 m (List.mem_cons_self ..)) (hf.1 m (List.mem_cons_self ..))
        ⟨p, hp⟩
      rcases h with h | ⟨m', e, hd, he⟩
      · rw [hde] at h; cases h
      · rw [hde] at hd
        cases hd
        rw [hp] at he
        cases he
  | cut hup hok => exact ⟨_, XStep.cut _ hup hok, rfl, by simp [World.Fits]⟩
  | link rx ry lx ly sx sy hdown hok hfr hrx hry hx hy hfit =>
    simp only [embed] at hfr hrx hry hx hy
    rw [M.decReest_encReest hfr.2] at hrx
    rw [M.decReest_encReest hfr.1] at hry
    cases hrx
    cases hry
    exact ⟨_, XStep.link _ lx ly sx sy hdown hok hx hy, rfl, hfit.2, hfit.1⟩
  | linkFail hdown hok hfr h =>
    simp only [embed] at hfr h
    refine ⟨_, XStep.linkFail _ hdown hok ?_, rfl, hf⟩
    rcases h with h | h
    · exact Or.inl (h _ (M.decReest_encReest hfr.2))
    · exact Or.inr (h _ (M.decReest_encReest hfr.1))

theorem World.Fits.swap {w : World} (h : w.Fits) : w.swap.Fits := ⟨h.2, h.1⟩

/-- **Every world the byte-level world reaches is the encoding of one the
message world reaches.** -/
theorem wreach_sim (M : Material) (hM : M.Opens) {ww : WWorld} (h : WReach M ww) :
    ∃ w, Reach w ∧ ww = embed M w ∧ w.Fits := by
  induction h with
  | init => exact ⟨World.init, Reach.init, rfl, by simp [World.Fits, World.init]⟩
  | step a _ hs ih =>
    obtain ⟨w, hr, rfl, hf⟩ := ih
    obtain ⟨side, k⟩ := a
    cases side with
    | x =>
      obtain ⟨w', hs', rfl, hf'⟩ := wxstep_sim M hM (reach_safe hr) (reach_normal hr) hf hs
      exact ⟨w', Reach.step (.x, k) hr hs', rfl, hf'⟩
    | y =>
      have hs : WXStep M (embed M w.swap) k _ := hs
      obtain ⟨w', hs', he, hf'⟩ :=
        wxstep_sim M hM (reach_safe_swap hr) (reach_normal hr).swap hf.swap hs
      refine ⟨w'.swap, Reach.step (.y, k) hr (by simpa [Step] using hs'), ?_, hf'.swap⟩
      rw [embed_swap, ← he, WWorld.swap_swap]

/-! ## The properties on bytes -/

/-- **P8 on bytes**: an honest run never fails the channel. -/
theorem wired_never_fails (M : Material) (hM : M.Opens) {ww : WWorld} (h : WReach M ww) :
    ww.failed = false := by
  obtain ⟨w, hr, rfl, -⟩ := wreach_sim M hM h
  exact never_fails hr

/-- **P6 on bytes**: at most one node holds the turn. -/
theorem wired_one_holder (M : Material) (hM : M.Opens) {ww : WWorld} (h : WReach M ww) :
    ¬ (ww.x.turn.holds ∧ ww.y.turn.holds) := by
  obtain ⟨w, hr, rfl, -⟩ := wreach_sim M hM h
  exact one_holder hr

/-- **P2 on bytes**: two resting nodes agree on both commitments. -/
theorem wired_agreement (M : Material) (hM : M.Opens) {ww : WWorld} (h : WReach M ww)
    (hx : ww.x.turn.rests) (hy : ww.y.turn.rests) :
    ww.y.loc = ww.x.loc.flip ∧ ww.x.rem = ww.y.loc.flip ∧ ww.y.rem = ww.x.loc.flip := by
  obtain ⟨w, hr, rfl, -⟩ := wreach_sim M hM h
  exact agreement hr hx hy

/-! ## From messages to bytes -/

/-- **A step of `x` on messages is a step on bytes**, from a reachable
world with fitting messages in flight, when what it sends fits. -/
theorem wxstep_complete (M : Material) (hM : M.Opens) {w w' : World} {k : Kind}
    (hs : Safe w) (hn : w.Normal) (hf : w.Fits) (h : XStep w k w')
    (hfit : w'.Fits) (hfr : w.up = false → (reest w.x).Fits ∧ (reest w.y).Fits) :
    WXStep M (embed M w) k (embed M w') := by
  cases h with
  | cmd c l s hup hok h =>
    have hfit : ∀ m ∈ s.send, m.Fits := fun m hm => hfit.2 m (List.mem_append_right _ hm)
    have := WXStep.cmd (M := M) (embed M w) c l s hup hok h hfit
    simpa [embed] using this
  | recv m rest l s hup hok hq h =>
    have hfit' : ∀ m ∈ s.send, m.Fits := fun m hm => hfit.2 m (List.mem_append_right _ hm)
    have hm : m ∈ w.toX := by rw [hq]; exact List.mem_cons_self ..
    have hde := M.dec_enc hM (hn.2.2.1 m hm) (hf.1 m hm) ⟨_, h⟩
    have := WXStep.recv (M := M) (embed M w) (M.enc m) (rest.map M.enc) m l s hup hok
      (by simp [embed, hq]) hde h hfit'
    simpa [embed] using this
  | reject m rest e hup hok hq h =>
    have := hs _ _ (XStep.reject w m rest e hup hok hq h)
    simp at this
  | cut hup hok =>
    have := WXStep.cut (M := M) (embed M w) hup hok
    simpa [embed] using this
  | link lx ly sx sy hdown hok hx hy =>
    have hfr := hfr hdown
    exact WXStep.link (M := M) (embed M w) _ _ lx ly sx sy hdown hok hfr
      (M.decReest_encReest hfr.2) (M.decReest_encReest hfr.1) hx hy ⟨hfit.2, hfit.1⟩
  | linkFail hdown hok h =>
    have := hs _ _ (XStep.linkFail w hdown hok h)
    simp at this

end PqChain.Pair
