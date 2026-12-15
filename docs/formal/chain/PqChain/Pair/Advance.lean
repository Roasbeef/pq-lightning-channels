import PqChain.Pair.Rank

/-!
  # Every step moves a waiting node closer to the turn, or keeps it there

  One lemma for each shape of `Conf` and each node, for the steps that can
  happen while the connection is up: a command or a received message. Each
  proves `Progress`: the step does not raise the rank of a node that does
  not hold the turn, unless that node takes it, and the step `helper` names
  lowers it. The steps are computed exactly as in `PqChain.Pair.Preserve`.
-/

namespace PqChain.Pair

open PqChannels.Ledger

/-! ## Ranks of the shapes -/

theorem rank_building {b b' r : Bool} {C L : Commitment} {vs rest : List Update}
    {tx ty : List Msg} {up f : Bool} :
    rank .y ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨b', L, L, fol vs r⟩, tx, ty, up, f⟩ =
      if vs ++ rest = [] then (if r then (8, 0) else (9, 0)) else (7, 0) := by
  by_cases he : vs ++ rest = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he
    cases r <;> rfl
  · simp only [he, ↓reduceIte, hold_ne _ he]
    rfl

theorem rank_building_busy {b b' : Bool} {C L : Commitment} {us : List Update} {t : Turn}
    {tx ty : List Msg} {up f : Bool} :
    rank .y ⟨⟨b, C, C, .building us⟩, ⟨b', L, L, t⟩, tx, ty, up, f⟩ = (7, 0) := rfl

theorem rank_signed {b b' r : Bool} {C L : Commitment} {us vs : List Update} {p : InFlight}
    {tx ty : List Msg} {up f : Bool} :
    rank .y ⟨⟨b, C, C, .signed us p⟩, ⟨b', L, L, fol vs r⟩, tx, ty, up, f⟩ = (6, ty.length) := by
  cases vs <;> rfl

theorem rank_afterSign {b b' r : Bool} {C L : Commitment} {us vs : List Update} {t : Turn}
    {tx ty : List Msg} {up f : Bool} :
    rank .y ⟨afterSign ⟨b, C, C, t⟩ us, ⟨b', L, L, fol vs r⟩, tx, ty, up, f⟩ = (6, ty.length) := by
  cases vs <;> rfl

theorem rank_answered {b b' : Bool} {C L L' : Commitment} {us : List Update} {p q : InFlight}
    {tx ty : List Msg} {up f : Bool} :
    rank .y ⟨⟨b, C, C, .signed us p⟩, ⟨b', L, L', .answered q⟩, tx, ty, up, f⟩ =
      (5, tx.length) := rfl

theorem rank_revoked {b b' : Bool} {C C' L L' : Commitment} {us : List Update} {q : InFlight}
    {tx ty : List Msg} {up f : Bool} :
    rank .y ⟨⟨b, C, C', .revoked us⟩, ⟨b', L, L', .answered q⟩, tx, ty, up, f⟩ = (4, 0) := rfl

theorem rank_finished_y {b b' r : Bool} {C L L' : Commitment} {q : InFlight}
    {tx ty : List Msg} {up f : Bool} :
    rank .y ⟨⟨b, C, C, .waitIdle r⟩, ⟨b', L, L', .answered q⟩, tx, ty, up, f⟩ = (3, 0) := rfl

theorem rank_finished_x {b b' r : Bool} {C L L' : Commitment} {q : InFlight}
    {tx ty : List Msg} {up f : Bool} :
    rank .x ⟨⟨b, C, C, .waitIdle r⟩, ⟨b', L, L', .answered q⟩, tx, ty, up, f⟩ = (10, 0) := rfl

theorem rank_wait_x {b b' r : Bool} {C L : Commitment} {tx ty : List Msg} {up f : Bool} :
    rank .x ⟨⟨b, C, C, .waitIdle r⟩, ⟨b', L, L, .waitIdle true⟩, tx, ty, up, f⟩ =
      if tx.head? = some .yield then (2, 0) else (10, 0) := rfl

theorem rank_wait_y {b b' r : Bool} {C L : Commitment} {tx ty : List Msg} {up f : Bool} :
    rank .y ⟨⟨b, C, C, .waitIdle r⟩, ⟨b', L, L, .waitIdle true⟩, tx, ty, up, f⟩ =
      if ty.head? = some .yield then (2, 0) else (10, 0) := by
  cases r <;> rfl

theorem rank_idle_x {b b' r : Bool} {C L : Commitment} {tx ty : List Msg} {up f : Bool} :
    rank .x ⟨⟨b, C, C, .waitIdle r⟩, ⟨b', L, L, .holdIdle⟩, tx, ty, up, f⟩ =
      if r then (8, 0) else (9, 0) := by
  cases r <;> rfl

@[simp] theorem rankOf_signed_fol (us vs : List Update) (p : InFlight) (r : Bool)
    (qp qn : List Msg) : rankOf (.signed us p) (fol vs r) qp qn = (6, qn.length) := by
  cases vs <;> rfl

@[simp] theorem rankOf_hold_fol_ne (us vs : List Update) (r : Bool) (qp qn : List Msg)
    (h : us ≠ []) : rankOf (hold us) (fol vs r) qp qn = (7, 0) := by
  rw [hold_ne _ h]; rfl

theorem lt_first {a b c d : Nat} (h : a < c) : RLt (a, b) (c, d) := Or.inl h

theorem le_first {a b c d : Nat} (h : a < c) : RLe (a, b) (c, d) := Or.inl h

/-- A node that holds the turn before the step needs nothing. -/
theorem no_obligation {l : Ledger} (h : l.turn.holds = true) (hn : l.turn.holds = false) :
    False := by rw [h] at hn; cases hn

/-! ## `building` -/

theorem building_prog_x {b : Bool} {C : Commitment} {vs rest : List Update} {r : Bool}
    {tx ty : List Msg} {k : Kind} {w' : World}
    (hq : ty = rest.map .update ∧ NoopQ vs (vs ++ rest) r tx)
    (hs : XStep ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, true, false⟩
      k w') (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, true, false⟩
      (.x, k) w' := by
  obtain ⟨hty, hn⟩ := hq
  intro n hnh
  cases n with
  | x => exact (no_obligation (hold_holds _) hnh).elim
  | y =>
  right
  rw [rank_building]
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    rcases cmd_cases' c h with ⟨hc, -, us, u, ht, hu, rfl, hs⟩ | ⟨hc, us, ht, rfl, hs⟩ | ⟨-, ht, -⟩
    · obtain rfl := hold_eq ht
      rw [rank_building_busy]
      by_cases he : vs ++ rest = []
      · simp only [he, ↓reduceIte]
        cases r
        · exact ⟨le_first (by omega), fun _ => lt_first (by omega)⟩
        · exact ⟨le_first (by omega), fun _ => lt_first (by omega)⟩
      · simp only [he, ↓reduceIte]
        refine ⟨RLe.refl _, fun ha => ?_⟩
        simp [helper] at ha; exact (hc ha).elim
    · obtain ⟨rfl, hne⟩ := hold_building ht
      simp only [hne, ↓reduceIte]
      rw [rank_afterSign]
      exact ⟨le_first (by omega), fun _ => lt_first (by omega)⟩
    · revert ht; generalize vs ++ rest = us; intro ht; cases us <;> cases ht
  | recv m rest' l s hup _ hq' h =>
    dsimp only at h hq'
    obtain ⟨rfl, rfl, rfl⟩ := noop_front hn hq'
    by_cases he : vs ++ rest = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he
      have hr : r = true := hn.2.1 rfl rfl
      subst hr
      simp only [List.append_nil, hold] at h
      rw [recv_noop_idle] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.append_nil, ↓reduceIte]
      show RLe (rank .y ⟨⟨b, C, C, .waitIdle false⟩, ⟨!b, C.flip, C.flip, .waitIdle true⟩, _, _, _, _⟩) _ ∧ _
      rw [rank_wait_y]
      simp [hty]
      exact ⟨le_first (by omega), fun _ => lt_first (by omega)⟩
    · rw [recv_noop_busy _ (by rw [hold_ne _ he]; simp)] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [he, ↓reduceIte]
      show RLe (rank .y ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨!b, C.flip, C.flip, fol vs r⟩, _, _, _, _⟩) _ ∧ _
      rw [rank_building]
      simp only [he, ↓reduceIte]
      exact ⟨RLe.refl _, fun ha => by simp [helper] at ha⟩
  | reject m rest' e hup _ hq' h =>
    dsimp only at h hq'
    obtain ⟨rfl, rfl, rfl⟩ := noop_front hn hq'
    by_cases he : vs ++ rest = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he
      simp only [List.append_nil, hold] at h
      rw [recv_noop_idle] at h
      cases h
    · rw [recv_noop_busy _ (by rw [hold_ne _ he]; simp)] at h
      cases h
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

theorem building_prog_y {b : Bool} {C : Commitment} {vs rest : List Update} {r : Bool}
    {tx ty : List Msg} {k : Kind} {w' : World}
    (hv : Valid .local C.table (vs ++ rest))
    (hq : ty = rest.map .update ∧ NoopQ vs (vs ++ rest) r tx)
    (hs : XStep (World.swap
      ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, true, false⟩) k w')
    (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, true, false⟩
      (.y, k) w'.swap := by
  obtain ⟨hty, hn⟩ := hq
  intro n hnh
  cases n with
  | x => exact (no_obligation (hold_holds _) hnh).elim
  | y =>
  right
  rw [rank_building]
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only [World.swap] at h
    obtain ⟨ht, rfl, hs⟩ := cmd_follower c h (fun us => fol_not_holder vs r us)
    obtain ⟨rfl, rfl⟩ := fol_waitIdle ht
    simp only [List.nil_append] at *
    by_cases he : rest = []
    · subst he
      simp [rank, hold, RLe, RLt, helper]
    · simp [rank, hold_ne _ he, he, RLe, RLt, helper]
  | recv m rest' l s hup _ hq' h =>
    dsimp only [World.swap] at h hq'
    cases rest with
    | nil => simp [hty] at hq'
    | cons u rest =>
      simp only [hty, List.map_cons, List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      have hv' : Valid .local C.table ((vs ++ [u]) ++ rest) := by simpa using hv
      rw [recv_update b r C vs u (Valid.last hv'.prefix)] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hne : vs ++ u :: rest ≠ [] := by simp
      simp [rank, hold_ne _ hne, RLe, RLt, helper]
  | reject m rest' e hup _ hq' h =>
    dsimp only [World.swap] at h hq'
    cases rest with
    | nil => simp [hty] at hq'
    | cons u rest =>
      simp only [hty, List.map_cons, List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      have hv' : Valid .local C.table ((vs ++ [u]) ++ rest) := by simpa using hv
      rw [recv_update b r C vs u (Valid.last hv'.prefix)] at h
      cases h
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

/-! ## `yielding` -/

theorem yielding_prog_x {b : Bool} {C : Commitment} {r : Bool} {tx ty : List Msg} {k : Kind}
    {w' : World} (hq : tx = [] ∧ ty = .yield :: (if r then [.noop] else []))
    (hs : XStep ⟨⟨b, C, C, .waitIdle r⟩, ⟨!b, C.flip, C.flip, .waitIdle true⟩, tx, ty, true, false⟩
      k w') (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, C, .waitIdle r⟩, ⟨!b, C.flip, C.flip, .waitIdle true⟩, tx, ty, true, false⟩
      (.x, k) w' := by
  obtain ⟨htx, hty⟩ := hq
  subst htx hty
  intro n hnh
  right
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    obtain ⟨ht, rfl, hs⟩ := cmd_follower c h (fun _ => ⟨by simp, by simp⟩)
    cases ht
    cases n <;> simp [rank, hs, RLe, RLt, helper]
  | recv m rest' l s hup _ hq' h => cases hq'
  | reject m rest' e hup _ hq' h => cases hq'
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

theorem yielding_prog_y {b : Bool} {C : Commitment} {r : Bool} {tx ty : List Msg} {k : Kind}
    {w' : World} (hq : tx = [] ∧ ty = .yield :: (if r then [.noop] else []))
    (hs : XStep (World.swap
      ⟨⟨b, C, C, .waitIdle r⟩, ⟨!b, C.flip, C.flip, .waitIdle true⟩, tx, ty, true, false⟩) k w')
    (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, C, .waitIdle r⟩, ⟨!b, C.flip, C.flip, .waitIdle true⟩, tx, ty, true, false⟩
      (.y, k) w'.swap := by
  obtain ⟨htx, hty⟩ := hq
  subst htx hty
  intro n hnh
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only [World.swap] at h
    obtain ⟨ht, -⟩ := cmd_follower c h (fun _ => ⟨by simp, by simp⟩)
    cases ht
  | recv m rest' l s hup _ hq' h =>
    dsimp only [World.swap] at h hq'
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [recv_yield] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases n with
    | y => left; rfl
    | x => right; cases r <;> simp [rank, RLe, RLt, helper]
  | reject m rest' e hup _ hq' h =>
    dsimp only [World.swap] at h hq'
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [recv_yield] at h
    cases h
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

/-! ## `signed` -/

theorem signed_prog_x {b : Bool} {C : Commitment} {vs rest : List Update} {r : Bool}
    {tx ty : List Msg} {k : Kind} {w' : World} (hne : vs ++ rest ≠ [])
    (hq : ty = rest.map .update ++ [.commitSig (sent C (vs ++ rest) b).sig] ∧
      NoopQ vs (vs ++ rest) r tx)
    (hs : XStep ⟨⟨b, C, C, .signed (vs ++ rest) (sent C (vs ++ rest) b)⟩,
      ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, true, false⟩ k w') (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, C, .signed (vs ++ rest) (sent C (vs ++ rest) b)⟩,
      ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, true, false⟩ (.x, k) w' := by
  obtain ⟨hty, hn⟩ := hq
  intro n hnh
  cases n with
  | x => exact (no_obligation rfl hnh).elim
  | y =>
  right
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h =>
    dsimp only at h hq'
    obtain ⟨rfl, rfl, rfl⟩ := noop_front hn hq'
    rw [recv_noop_busy _ (by simp)] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rank, RLe, RLt, helper]
  | reject m rest' e hup _ hq' h =>
    dsimp only at h hq'
    obtain ⟨rfl, rfl, rfl⟩ := noop_front hn hq'
    rw [recv_noop_busy _ (by simp)] at h
    cases h
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

theorem signed_prog_y {b : Bool} {C : Commitment} {vs rest : List Update} {r : Bool}
    {tx ty : List Msg} {k : Kind} {w' : World} (hne : vs ++ rest ≠ [])
    (hv : Valid .local C.table (vs ++ rest))
    (hq : ty = rest.map .update ++ [.commitSig (sent C (vs ++ rest) b).sig] ∧
      NoopQ vs (vs ++ rest) r tx)
    (hs : XStep (World.swap ⟨⟨b, C, C, .signed (vs ++ rest) (sent C (vs ++ rest) b)⟩,
      ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, true, false⟩) k w') (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, C, .signed (vs ++ rest) (sent C (vs ++ rest) b)⟩,
      ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, true, false⟩ (.y, k) w'.swap := by
  obtain ⟨hty, hn⟩ := hq
  intro n hnh
  cases n with
  | x => exact (no_obligation rfl hnh).elim
  | y =>
  right
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only [World.swap] at h
    obtain ⟨ht, rfl, hs⟩ := cmd_follower c h (fun us => fol_not_holder vs r us)
    obtain ⟨rfl, rfl⟩ := fol_waitIdle ht
    simp [rank, RLe, RLt, helper]
  | recv m rest' l s hup _ hq' h =>
    dsimp only [World.swap] at h hq'
    cases rest with
    | nil =>
      simp only [hty, List.map_nil, List.nil_append, List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      simp only [List.append_nil] at h hne ⊢
      rw [recv_sig b r C vs hne] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [rank, hty, RLe, RLt, helper]
    | cons u rest =>
      simp only [hty, List.map_cons, List.cons_append, List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      have hv' : Valid .local C.table ((vs ++ [u]) ++ rest) := by simpa using hv
      rw [recv_update b r C vs u (Valid.last hv'.prefix)] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [rank, hty, RLe, RLt, helper]
  | reject m rest' e hup _ hq' h =>
    dsimp only [World.swap] at h hq'
    cases rest with
    | nil =>
      simp only [hty, List.map_nil, List.nil_append, List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      simp only [List.append_nil] at h hne
      rw [recv_sig b r C vs hne] at h
      cases h
    | cons u rest =>
      simp only [hty, List.map_cons, List.cons_append, List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      have hv' : Valid .local C.table ((vs ++ [u]) ++ rest) := by simpa using hv
      rw [recv_update b r C vs u (Valid.last hv'.prefix)] at h
      cases h
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

/-! ## `answered` -/

theorem answered_prog_x {b : Bool} {C : Commitment} {us : List Update} {tx ty : List Msg}
    {k : Kind} {w' : World}
    (hq : ty = [] ∧ (tx = [.revokeAndAck C.height, .commitSig (answer C us b).sig] ∨
        tx = [.noop, .revokeAndAck C.height, .commitSig (answer C us b).sig]))
    (hs : XStep ⟨⟨b, C, C, .signed us (sent C us b)⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩ k w')
    (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, C, .signed us (sent C us b)⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩
      (.x, k) w' := by
  obtain ⟨hty, htx⟩ := hq
  intro n hnh
  cases n with
  | x => exact (no_obligation rfl hnh).elim
  | y =>
  right
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h =>
    dsimp only at h hq'
    rcases htx with htx | htx
    · rw [htx] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_rev_signed] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [rank, htx, RLe, RLt, helper]
    · rw [htx] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_noop_busy _ (by simp)] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [rank, htx, RLe, RLt, helper]
  | reject m rest' e hup _ hq' h =>
    dsimp only at h hq'
    rcases htx with htx | htx
    · rw [htx] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_rev_signed] at h
      cases h
    · rw [htx] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_noop_busy _ (by simp)] at h
      cases h
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

theorem answered_prog_y {b : Bool} {C : Commitment} {us : List Update} {tx ty : List Msg}
    {k : Kind} {w' : World}
    (hq : ty = [] ∧ (tx = [.revokeAndAck C.height, .commitSig (answer C us b).sig] ∨
        tx = [.noop, .revokeAndAck C.height, .commitSig (answer C us b).sig]))
    (hs : XStep (World.swap ⟨⟨b, C, C, .signed us (sent C us b)⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩) k w')
    (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, C, .signed us (sent C us b)⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩
      (.y, k) w'.swap := by
  obtain ⟨hty, -⟩ := hq
  subst hty
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only [World.swap] at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h => cases hq'
  | reject m rest' e hup _ hq' h => cases hq'
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

/-! ## `revoked` -/

theorem revoked_prog_x {b : Bool} {C : Commitment} {us : List Update} {tx ty : List Msg}
    {k : Kind} {w' : World} (hq : ty = [] ∧ tx = [.commitSig (answer C us b).sig])
    (hs : XStep ⟨⟨b, C, next C us, .revoked us⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩ k w')
    (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, next C us, .revoked us⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩
      (.x, k) w' := by
  obtain ⟨hty, htx⟩ := hq
  subst hty htx
  intro n hnh
  cases n with
  | x => exact (no_obligation rfl hnh).elim
  | y =>
  right
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h =>
    dsimp only at h hq'
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [recv_sig_revoked] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rank, RLe, RLt, helper]
  | reject m rest' e hup _ hq' h =>
    dsimp only at h hq'
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [recv_sig_revoked] at h
    cases h
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

theorem revoked_prog_y {b : Bool} {C : Commitment} {us : List Update} {tx ty : List Msg}
    {k : Kind} {w' : World} (hq : ty = [] ∧ tx = [.commitSig (answer C us b).sig])
    (hs : XStep (World.swap ⟨⟨b, C, next C us, .revoked us⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩) k w')
    (hk : k ≠ .cut) :
    Progress ⟨⟨b, C, next C us, .revoked us⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩
      (.y, k) w'.swap := by
  obtain ⟨hty, -⟩ := hq
  subst hty
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only [World.swap] at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h => cases hq'
  | reject m rest' e hup _ hq' h => cases hq'
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

/-! ## `finished` -/

theorem finished_prog_x {b : Bool} {C : Commitment} {us : List Update} {r : Bool}
    {tx ty : List Msg} {k : Kind} {w' : World}
    (hq : tx = [] ∧ ty = .revokeAndAck C.height :: (if r then [.noop] else []))
    (hs : XStep ⟨⟨b, next C us, next C us, .waitIdle r⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩ k w')
    (hk : k ≠ .cut) :
    Progress ⟨⟨b, next C us, next C us, .waitIdle r⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩
      (.x, k) w' := by
  obtain ⟨htx, hty⟩ := hq
  subst htx hty
  intro n hnh
  right
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    obtain ⟨ht, rfl, hs⟩ := cmd_follower c h (fun _ => ⟨by simp, by simp⟩)
    cases ht
    cases n <;> simp [rank, hs, RLe, RLt, helper]
  | recv m rest' l s hup _ hq' h => cases hq'
  | reject m rest' e hup _ hq' h => cases hq'
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

theorem finished_prog_y {b : Bool} {C : Commitment} {us : List Update} {r : Bool}
    {tx ty : List Msg} {k : Kind} {w' : World}
    (hq : tx = [] ∧ ty = .revokeAndAck C.height :: (if r then [.noop] else []))
    (hs : XStep (World.swap ⟨⟨b, next C us, next C us, .waitIdle r⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩) k w')
    (hk : k ≠ .cut) :
    Progress ⟨⟨b, next C us, next C us, .waitIdle r⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, true, false⟩
      (.y, k) w'.swap := by
  obtain ⟨htx, hty⟩ := hq
  subst htx hty
  intro n hnh
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only [World.swap] at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h =>
    dsimp only [World.swap] at h hq'
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [recv_rev_answered] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases n with
    | y => left; rfl
    | x => right; cases r <;> simp [rank, RLe, RLt, helper]
  | reject m rest' e hup _ hq' h =>
    dsimp only [World.swap] at h hq'
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [recv_rev_answered] at h
    cases h
  | cut => exact (hk rfl).elim
  | link _ _ _ _ hdown => cases hdown
  | linkFail hdown => cases hdown

end PqChain.Pair
