import PqChain.Pair.Shape

/-!
  # Every step keeps the invariant

  One lemma for each shape of `Conf` and each node: whatever step the node
  or the link takes, the next world is in `Inv`. Each message a node
  receives is the one the shape says is at the front of its queue, and the
  lemmas of `PqChain.Pair.Deliver` and `PqChain.Pair.Relink` say the node
  accepts it, so `reject` and `linkFail` never apply. `reach_inv` puts the
  lemmas together.
-/

namespace PqChain.Pair

open PqChannels.Ledger

/-! ## Small facts about the phases -/

theorem hold_building {us us' : List Update} (h : hold us = .building us') :
    us' = us ∧ us ≠ [] := by
  cases us with
  | nil => cases h
  | cons u us => cases h; exact ⟨rfl, List.cons_ne_nil _ _⟩

theorem fol_waitIdle {vs : List Update} {r r' : Bool} (h : fol vs r = .waitIdle r') :
    vs = [] ∧ r = r' := by
  cases vs with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons v vs => cases h

theorem fol_not_holder (vs : List Update) (r : Bool) (us : List Update) :
    fol vs r ≠ .holdIdle ∧ fol vs r ≠ .building us := by
  cases vs <;> exact ⟨by simp [fol], by simp [fol]⟩

theorem noop_front {vs us : List Update} {r : Bool} {tx rest : List Msg} {m : Msg}
    (hn : NoopQ vs us r tx) (h : tx = m :: rest) : m = .noop ∧ rest = [] ∧ tx = [.noop] := by
  rcases hn.1 with rfl | rfl
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- A step that is not `cut` or `link` needs the connection up. -/
theorem up_of_down {up : Bool} {tx ty : List Msg} (h : Down up tx ty) (hup : up = true) : False := by
  rw [h.1] at hup; cases hup

/-! ## `building` -/

theorem building_x {b : Bool} {C : Commitment} {vs rest : List Update} {r : Bool}
    {tx ty : List Msg} {up : Bool} {k : Kind} {w' : World}
    (hv : Valid .local C.table (vs ++ rest))
    (hq : Down up tx ty ∨ up = true ∧ ty = rest.map .update ∧ NoopQ vs (vs ++ rest) r tx)
    (hs : XStep ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, up, false⟩
      k w') : Inv w' := by
  have hlx := relink_rest b (!b) C (hold (vs ++ rest)) (fol vs r) C.flip
    (hold_restore _ _ _) (fol_restore _ _ _ _) rfl
  have hly := relink_rest (!b) b C.flip (fol vs r) (hold (vs ++ rest)) C
    (fol_restore _ _ _ _) (hold_restore _ _ _) rfl
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h hup
    rcases hq with hd | ⟨-, hty, hn⟩
    · exact (up_of_down hd hup).elim
    rcases cmd_cases c h with ⟨us, u, ht, hu, rfl, hs⟩ | ⟨us, ht, rfl, hs⟩ | ⟨ht, -⟩
    · obtain rfl := hold_eq ht
      refine Or.inl (Conf.building' b C vs (rest ++ [u]) r ?_ rfl rfl ?_ ?_)
      · simp [← List.append_assoc, hold_snoc]
      · rw [← List.append_assoc]; exact .snoc hv hu
      · refine Or.inr ⟨hup, by simp [hty, hs], hn.1, hn.2.1, fun _ h => by simp at h⟩
    · obtain ⟨rfl, hne⟩ := hold_building ht
      refine Or.inl (Conf.signed' b C vs rest r rfl rfl rfl hne hv (Or.inr ⟨hup, ?_, hn⟩))
      simp [hty, hs]
      rfl
    · revert ht; generalize vs ++ rest = us; intro ht; cases us <;> cases ht
  | recv m rest' l s hup _ hq' h =>
    dsimp only at h hup hq'
    rcases hq with hd | ⟨-, hty, hn⟩
    · exact (up_of_down hd hup).elim
    obtain ⟨rfl, rfl, rfl⟩ := noop_front hn hq'
    by_cases he : vs ++ rest = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he
      have hr : r = true := hn.2.1 rfl rfl
      subst hr
      simp only [List.append_nil, hold] at h
      rw [recv_noop_idle] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hup
      exact Or.inl (Conf.yielding' b C false rfl rfl rfl (Or.inr ⟨rfl, rfl, by simp [hty]⟩))
    · rw [recv_noop_busy _ (by rw [hold_ne _ he]; simp)] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine Or.inl (Conf.building' b C vs rest r rfl rfl rfl hv (Or.inr ⟨hup, by simp [hty], ?_⟩))
      exact ⟨Or.inl rfl, fun h => by simp at h, fun _ h => absurd h he⟩
  | reject m rest' e hup _ hq' h =>
    dsimp only at h hup hq'
    rcases hq with hd | ⟨-, hty, hn⟩
    · exact (up_of_down hd hup).elim
    obtain ⟨rfl, rfl, rfl⟩ := noop_front hn hq'
    by_cases he : vs ++ rest = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he
      simp only [List.append_nil, hold] at h
      rw [recv_noop_idle] at h
      cases h
    · rw [recv_noop_busy _ (by rw [hold_ne _ he]; simp)] at h
      cases h
  | cut hup _ =>
    exact Or.inl (Conf.building b C vs rest r [] [] false hv (Or.inl ⟨rfl, rfl, rfl⟩))
  | link lx ly sx sy hdown _ hx hy =>
    dsimp only at hx hy
    rw [hlx] at hx
    rw [hly] at hy
    simp only [Except.ok.injEq, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    cases b
    · exact Or.inr (Conf.idle true C.flip false (by simp [World.swap]) (by simp [World.swap])
        rfl rfl rfl rfl)
    · exact Or.inl (Conf.idle true C false rfl rfl rfl rfl rfl rfl)
  | linkFail hdown _ h =>
    dsimp only at h
    rcases h with h | h
    · exact (h _ hlx).elim
    · exact (h _ hly).elim

theorem building_y {b : Bool} {C : Commitment} {vs rest : List Update} {r : Bool}
    {tx ty : List Msg} {up : Bool} {k : Kind} {w' : World}
    (hv : Valid .local C.table (vs ++ rest))
    (hq : Down up tx ty ∨ up = true ∧ ty = rest.map .update ∧ NoopQ vs (vs ++ rest) r tx)
    (hs : XStep (World.swap
      ⟨⟨b, C, C, hold (vs ++ rest)⟩, ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, up, false⟩) k w') :
    Inv w'.swap := by
  cases k with
  | cut => exact building_x hv hq (XStep.cut_swap hs)
  | link => exact building_x hv hq (XStep.link_swap hs)
  | cmd c =>
    cases hs with
    | cmd _ l s hup _ h =>
      dsimp only [World.swap] at h hup ⊢
      rcases hq with hd | ⟨-, hty, hn⟩
      · exact (up_of_down hd hup).elim
      obtain ⟨ht, rfl, hs⟩ := cmd_follower c h (fun us => fol_not_holder vs r us)
      obtain ⟨rfl, rfl⟩ := fol_waitIdle ht
      have htx : tx = [] := by
        rcases hn.1 with h | h
        · exact h
        · cases hn.2.1 h rfl
      refine Or.inl (Conf.building' b C [] rest true rfl rfl rfl hv
        (Or.inr ⟨hup, hty, ?_, ?_, ?_⟩))
      · simp [htx, hs]
      · intro _ _; rfl
      · intro _ _; simp [htx, hs]
  | recv =>
    cases hs with
    | recv m rest' l s hup _ hq' h =>
      dsimp only [World.swap] at h hup hq' ⊢
      rcases hq with hd | ⟨-, hty, hn⟩
      · exact (up_of_down hd hup).elim
      cases rest with
      | nil => simp [hty] at hq'
      | cons u rest =>
        simp only [hty, List.map_cons, List.cons.injEq] at hq'
        obtain ⟨rfl, rfl⟩ := hq'
        have hv' : Valid .local C.table ((vs ++ [u]) ++ rest) := by simpa using hv
        rw [recv_update b r C vs u (Valid.last hv'.prefix)] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine Or.inl (Conf.building' b C (vs ++ [u]) rest r (by simp) (by simp [fol_snoc]) rfl
          hv' (Or.inr ⟨hup, rfl, ?_, ?_, ?_⟩))
        · simpa using hn.1
        · intro _ h; simp at h
        · intro _ h; simp at h
    | reject m rest' e hup _ hq' h =>
      dsimp only [World.swap] at h hup hq'
      rcases hq with hd | ⟨-, hty, hn⟩
      · exact (up_of_down hd hup).elim
      cases rest with
      | nil => simp [hty] at hq'
      | cons u rest =>
        simp only [hty, List.map_cons, List.cons.injEq] at hq'
        obtain ⟨rfl, rfl⟩ := hq'
        have hv' : Valid .local C.table ((vs ++ [u]) ++ rest) := by simpa using hv
        rw [recv_update b r C vs u (Valid.last hv'.prefix)] at h
        cases h

/-! ## `yielding` -/

theorem yielding_x {b : Bool} {C : Commitment} {r : Bool} {tx ty : List Msg} {up : Bool}
    {k : Kind} {w' : World}
    (hq : Down up tx ty ∨ up = true ∧ tx = [] ∧ ty = .yield :: (if r then [.noop] else []))
    (hs : XStep ⟨⟨b, C, C, .waitIdle r⟩, ⟨!b, C.flip, C.flip, .waitIdle true⟩, tx, ty, up, false⟩
      k w') : Inv w' := by
  have hlx := relink_rest b (!b) C (.waitIdle r) (.waitIdle true) C.flip rfl rfl rfl
  have hly := relink_rest (!b) b C.flip (.waitIdle true) (.waitIdle r) C rfl rfl rfl
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h hup
    rcases hq with hd | ⟨-, htx, hty⟩
    · exact (up_of_down hd hup).elim
    obtain ⟨ht, rfl, hs⟩ := cmd_follower c h (fun _ => ⟨by simp, by simp⟩)
    cases ht
    exact Or.inl (Conf.yielding' b C true rfl rfl rfl (Or.inr ⟨hup, htx, by simp [hty, hs]⟩))
  | recv m rest' l s hup _ hq' h =>
    dsimp only at hup hq'
    rcases hq with hd | ⟨-, htx, -⟩
    · exact (up_of_down hd hup).elim
    rw [htx] at hq'; cases hq'
  | reject m rest' e hup _ hq' h =>
    dsimp only at hup hq'
    rcases hq with hd | ⟨-, htx, -⟩
    · exact (up_of_down hd hup).elim
    rw [htx] at hq'; cases hq'
  | cut hup _ => exact Or.inl (Conf.yielding b C r [] [] false (Or.inl ⟨rfl, rfl, rfl⟩))
  | link lx ly sx sy hdown _ hx hy =>
    dsimp only at hx hy
    rw [hlx] at hx
    rw [hly] at hy
    simp only [Except.ok.injEq, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    cases b
    · exact Or.inr (Conf.idle true C.flip false (by simp [World.swap]) (by simp [World.swap])
        rfl rfl rfl rfl)
    · exact Or.inl (Conf.idle true C false rfl rfl rfl rfl rfl rfl)
  | linkFail hdown _ h =>
    dsimp only at h
    rcases h with h | h
    · exact (h _ hlx).elim
    · exact (h _ hly).elim

theorem yielding_y {b : Bool} {C : Commitment} {r : Bool} {tx ty : List Msg} {up : Bool}
    {k : Kind} {w' : World}
    (hq : Down up tx ty ∨ up = true ∧ tx = [] ∧ ty = .yield :: (if r then [.noop] else []))
    (hs : XStep (World.swap
      ⟨⟨b, C, C, .waitIdle r⟩, ⟨!b, C.flip, C.flip, .waitIdle true⟩, tx, ty, up, false⟩) k w') :
    Inv w'.swap := by
  cases k with
  | cut => exact yielding_x hq (XStep.cut_swap hs)
  | link => exact yielding_x hq (XStep.link_swap hs)
  | cmd c =>
    cases hs with
    | cmd _ l s hup _ h =>
      dsimp only [World.swap] at h
      obtain ⟨ht, -⟩ := cmd_follower c h (fun _ => ⟨by simp, by simp⟩)
      cases ht
  | recv =>
    cases hs with
    | recv m rest' l s hup _ hq' h =>
      dsimp only [World.swap] at h hup hq' ⊢
      rcases hq with hd | ⟨-, htx, hty⟩
      · exact (up_of_down hd hup).elim
      rw [hty] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_yield] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Conf.idle (!b) C.flip r rfl (by simp) rfl hup (by simp [htx]) rfl)
    | reject m rest' e hup _ hq' h =>
      dsimp only [World.swap] at h hup hq'
      rcases hq with hd | ⟨-, htx, hty⟩
      · exact (up_of_down hd hup).elim
      rw [hty] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_yield] at h
      cases h

/-! ## `signed` -/

theorem signed_x {b : Bool} {C : Commitment} {vs rest : List Update} {r : Bool}
    {tx ty : List Msg} {up : Bool} {k : Kind} {w' : World} (hne : vs ++ rest ≠ [])
    (hv : Valid .local C.table (vs ++ rest))
    (hq : Down up tx ty ∨ up = true ∧
      ty = rest.map .update ++ [.commitSig (sent C (vs ++ rest) b).sig] ∧
      NoopQ vs (vs ++ rest) r tx)
    (hs : XStep ⟨⟨b, C, C, .signed (vs ++ rest) (sent C (vs ++ rest) b)⟩,
      ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, up, false⟩ k w') : Inv w' := by
  have hlx := relink_signed_holder b r C (vs ++ rest) vs
  have hly := relink_signed_follower b r C (vs ++ rest) vs
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h =>
    dsimp only at h hup hq'
    rcases hq with hd | ⟨-, hty, hn⟩
    · exact (up_of_down hd hup).elim
    obtain ⟨rfl, rfl, rfl⟩ := noop_front hn hq'
    rw [recv_noop_busy _ (by simp)] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine Or.inl (Conf.signed' b C vs rest r rfl rfl rfl hne hv (Or.inr ⟨hup, by simp [hty], ?_⟩))
    exact ⟨Or.inl rfl, fun h => by simp at h, fun _ h => absurd h hne⟩
  | reject m rest' e hup _ hq' h =>
    dsimp only at h hup hq'
    rcases hq with hd | ⟨-, hty, hn⟩
    · exact (up_of_down hd hup).elim
    obtain ⟨rfl, rfl, rfl⟩ := noop_front hn hq'
    rw [recv_noop_busy _ (by simp)] at h
    cases h
  | cut hup _ =>
    exact Or.inl (Conf.signed b C vs rest r [] [] false hne hv (Or.inl ⟨rfl, rfl, rfl⟩))
  | link lx ly sx sy hdown _ hx hy =>
    dsimp only at hx hy
    rw [hlx] at hx
    rw [hly] at hy
    simp only [Except.ok.injEq, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    refine Or.inl (Conf.signed' b C [] (vs ++ rest) false (by simp) rfl rfl (by simpa using hne)
      (by simpa using hv) (Or.inr ⟨rfl, by simp, ?_⟩))
    exact ⟨Or.inl rfl, fun h => by simp at h, fun h => by simp at h⟩
  | linkFail hdown _ h =>
    dsimp only at h
    rcases h with h | h
    · exact (h _ hlx).elim
    · exact (h _ hly).elim

theorem signed_y {b : Bool} {C : Commitment} {vs rest : List Update} {r : Bool}
    {tx ty : List Msg} {up : Bool} {k : Kind} {w' : World} (hne : vs ++ rest ≠ [])
    (hv : Valid .local C.table (vs ++ rest))
    (hq : Down up tx ty ∨ up = true ∧
      ty = rest.map .update ++ [.commitSig (sent C (vs ++ rest) b).sig] ∧
      NoopQ vs (vs ++ rest) r tx)
    (hs : XStep (World.swap ⟨⟨b, C, C, .signed (vs ++ rest) (sent C (vs ++ rest) b)⟩,
      ⟨!b, C.flip, C.flip, fol vs r⟩, tx, ty, up, false⟩) k w') : Inv w'.swap := by
  cases k with
  | cut => exact signed_x hne hv hq (XStep.cut_swap hs)
  | link => exact signed_x hne hv hq (XStep.link_swap hs)
  | cmd c =>
    cases hs with
    | cmd _ l s hup _ h =>
      dsimp only [World.swap] at h hup ⊢
      rcases hq with hd | ⟨-, hty, hn⟩
      · exact (up_of_down hd hup).elim
      obtain ⟨ht, rfl, hs⟩ := cmd_follower c h (fun us => fol_not_holder vs r us)
      obtain ⟨rfl, rfl⟩ := fol_waitIdle ht
      have htx : tx = [] := by
        rcases hn.1 with h | h
        · exact h
        · cases hn.2.1 h rfl
      refine Or.inl (Conf.signed' b C [] rest true rfl rfl rfl hne hv
        (Or.inr ⟨hup, hty, ?_, ?_, ?_⟩))
      · simp [htx, hs]
      · intro _ _; rfl
      · intro _ h; exact absurd h hne
  | recv =>
    cases hs with
    | recv m rest' l s hup _ hq' h =>
      dsimp only [World.swap] at h hup hq' ⊢
      rcases hq with hd | ⟨-, hty, hn⟩
      · exact (up_of_down hd hup).elim
      cases rest with
      | nil =>
        simp only [hty, List.map_nil, List.nil_append, List.cons.injEq] at hq'
        obtain ⟨rfl, rfl⟩ := hq'
        simp only [List.append_nil] at h hne hn ⊢
        rw [recv_sig b r C vs hne] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine Or.inl (Conf.answered' b C vs (by simp) rfl rfl (Or.inr ⟨hup, rfl, ?_⟩))
        rcases hn.1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      | cons u rest =>
        simp only [hty, List.map_cons, List.cons_append, List.cons.injEq] at hq'
        obtain ⟨rfl, rfl⟩ := hq'
        have hv' : Valid .local C.table ((vs ++ [u]) ++ rest) := by simpa using hv
        rw [recv_update b r C vs u (Valid.last hv'.prefix)] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine Or.inl (Conf.signed' b C (vs ++ [u]) rest r (by simp) (by simp [fol_snoc]) rfl
          (by simp) hv' (Or.inr ⟨hup, by simp, ?_, ?_, ?_⟩))
        · simpa using hn.1
        · intro _ h; simp at h
        · intro _ h; simp at h
    | reject m rest' e hup _ hq' h =>
      dsimp only [World.swap] at h hup hq'
      rcases hq with hd | ⟨-, hty, hn⟩
      · exact (up_of_down hd hup).elim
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

/-! ## `answered` -/

theorem answered_x {b : Bool} {C : Commitment} {us : List Update} {tx ty : List Msg}
    {up : Bool} {k : Kind} {w' : World}
    (hq : Down up tx ty ∨ up = true ∧ ty = [] ∧
      (tx = [.revokeAndAck C.height, .commitSig (answer C us b).sig] ∨
        tx = [.noop, .revokeAndAck C.height, .commitSig (answer C us b).sig]))
    (hs : XStep ⟨⟨b, C, C, .signed us (sent C us b)⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩ k w') :
    Inv w' := by
  have hlx := relink_answered_holder b C us
  have hly := relink_answered_follower b C us
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h =>
    dsimp only at h hup hq'
    rcases hq with hd | ⟨-, hty, htx | htx⟩
    · exact (up_of_down hd hup).elim
    · rw [htx] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_rev_signed] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl (Conf.revoked' b C us rfl rfl rfl (Or.inr ⟨hup, by simp [hty], rfl⟩))
    · rw [htx] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_noop_busy _ (by simp)] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl (Conf.answered' b C us rfl rfl rfl (Or.inr ⟨hup, by simp [hty], Or.inl rfl⟩))
  | reject m rest' e hup _ hq' h =>
    dsimp only at h hup hq'
    rcases hq with hd | ⟨-, hty, htx | htx⟩
    · exact (up_of_down hd hup).elim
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
  | cut hup _ => exact Or.inl (Conf.answered b C us [] [] false (Or.inl ⟨rfl, rfl, rfl⟩))
  | link lx ly sx sy hdown _ hx hy =>
    dsimp only at hx hy
    rw [hlx] at hx
    rw [hly] at hy
    simp only [Except.ok.injEq, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    exact Or.inl (Conf.answered' b C us rfl rfl rfl (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))
  | linkFail hdown _ h =>
    dsimp only at h
    rcases h with h | h
    · exact (h _ hlx).elim
    · exact (h _ hly).elim

theorem answered_y {b : Bool} {C : Commitment} {us : List Update} {tx ty : List Msg}
    {up : Bool} {k : Kind} {w' : World}
    (hq : Down up tx ty ∨ up = true ∧ ty = [] ∧
      (tx = [.revokeAndAck C.height, .commitSig (answer C us b).sig] ∨
        tx = [.noop, .revokeAndAck C.height, .commitSig (answer C us b).sig]))
    (hs : XStep (World.swap ⟨⟨b, C, C, .signed us (sent C us b)⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩) k w') :
    Inv w'.swap := by
  cases k with
  | cut => exact answered_x hq (XStep.cut_swap hs)
  | link => exact answered_x hq (XStep.link_swap hs)
  | cmd c =>
    cases hs with
    | cmd _ l s hup _ h =>
      dsimp only [World.swap] at h
      exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv =>
    cases hs with
    | recv m rest' l s hup _ hq' h =>
      dsimp only [World.swap] at hup hq'
      rcases hq with hd | ⟨-, hty, -⟩
      · exact (up_of_down hd hup).elim
      rw [hty] at hq'; cases hq'
    | reject m rest' e hup _ hq' h =>
      dsimp only [World.swap] at hup hq'
      rcases hq with hd | ⟨-, hty, -⟩
      · exact (up_of_down hd hup).elim
      rw [hty] at hq'; cases hq'

/-! ## `revoked` -/

theorem revoked_x {b : Bool} {C : Commitment} {us : List Update} {tx ty : List Msg}
    {up : Bool} {k : Kind} {w' : World}
    (hq : Down up tx ty ∨ up = true ∧ ty = [] ∧ tx = [.commitSig (answer C us b).sig])
    (hs : XStep ⟨⟨b, C, next C us, .revoked us⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩ k w') :
    Inv w' := by
  have hlx := relink_revoked_holder b C us
  have hly := relink_revoked_follower b C us
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h
    exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv m rest' l s hup _ hq' h =>
    dsimp only at h hup hq'
    rcases hq with hd | ⟨-, hty, htx⟩
    · exact (up_of_down hd hup).elim
    rw [htx] at hq'
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [recv_sig_revoked] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl (Conf.finished' b C us false rfl rfl rfl (Or.inr ⟨hup, rfl, by simp [hty]⟩))
  | reject m rest' e hup _ hq' h =>
    dsimp only at h hup hq'
    rcases hq with hd | ⟨-, hty, htx⟩
    · exact (up_of_down hd hup).elim
    rw [htx] at hq'
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [recv_sig_revoked] at h
    cases h
  | cut hup _ => exact Or.inl (Conf.revoked b C us [] [] false (Or.inl ⟨rfl, rfl, rfl⟩))
  | link lx ly sx sy hdown _ hx hy =>
    dsimp only at hx hy
    rw [hlx] at hx
    rw [hly] at hy
    simp only [Except.ok.injEq, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    exact Or.inl (Conf.revoked' b C us rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩))
  | linkFail hdown _ h =>
    dsimp only at h
    rcases h with h | h
    · exact (h _ hlx).elim
    · exact (h _ hly).elim

theorem revoked_y {b : Bool} {C : Commitment} {us : List Update} {tx ty : List Msg}
    {up : Bool} {k : Kind} {w' : World}
    (hq : Down up tx ty ∨ up = true ∧ ty = [] ∧ tx = [.commitSig (answer C us b).sig])
    (hs : XStep (World.swap ⟨⟨b, C, next C us, .revoked us⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩) k w') :
    Inv w'.swap := by
  cases k with
  | cut => exact revoked_x hq (XStep.cut_swap hs)
  | link => exact revoked_x hq (XStep.link_swap hs)
  | cmd c =>
    cases hs with
    | cmd _ l s hup _ h =>
      dsimp only [World.swap] at h
      exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv =>
    cases hs with
    | recv m rest' l s hup _ hq' h =>
      dsimp only [World.swap] at hup hq'
      rcases hq with hd | ⟨-, hty, -⟩
      · exact (up_of_down hd hup).elim
      rw [hty] at hq'; cases hq'
    | reject m rest' e hup _ hq' h =>
      dsimp only [World.swap] at hup hq'
      rcases hq with hd | ⟨-, hty, -⟩
      · exact (up_of_down hd hup).elim
      rw [hty] at hq'; cases hq'

/-! ## `finished` -/

theorem finished_x {b : Bool} {C : Commitment} {us : List Update} {r : Bool}
    {tx ty : List Msg} {up : Bool} {k : Kind} {w' : World}
    (hq : Down up tx ty ∨ up = true ∧ tx = [] ∧
      ty = .revokeAndAck C.height :: (if r then [.noop] else []))
    (hs : XStep ⟨⟨b, next C us, next C us, .waitIdle r⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩ k w') :
    Inv w' := by
  have hlx := relink_finished_holder b r C us
  have hly := relink_finished_follower b r C us
  cases hs with
  | cmd c l s hup _ h =>
    dsimp only at h hup
    rcases hq with hd | ⟨-, htx, hty⟩
    · exact (up_of_down hd hup).elim
    obtain ⟨ht, rfl, hs⟩ := cmd_follower c h (fun _ => ⟨by simp, by simp⟩)
    cases ht
    exact Or.inl (Conf.finished' b C us true rfl rfl rfl (Or.inr ⟨hup, htx, by simp [hty, hs]⟩))
  | recv m rest' l s hup _ hq' h =>
    dsimp only at hup hq'
    rcases hq with hd | ⟨-, htx, -⟩
    · exact (up_of_down hd hup).elim
    rw [htx] at hq'; cases hq'
  | reject m rest' e hup _ hq' h =>
    dsimp only at hup hq'
    rcases hq with hd | ⟨-, htx, -⟩
    · exact (up_of_down hd hup).elim
    rw [htx] at hq'; cases hq'
  | cut hup _ => exact Or.inl (Conf.finished b C us r [] [] false (Or.inl ⟨rfl, rfl, rfl⟩))
  | link lx ly sx sy hdown _ hx hy =>
    dsimp only at hx hy
    rw [hlx] at hx
    rw [hly] at hy
    simp only [Except.ok.injEq, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    exact Or.inl (Conf.finished' b C us false rfl rfl rfl (Or.inr ⟨rfl, rfl, by simp⟩))
  | linkFail hdown _ h =>
    dsimp only at h
    rcases h with h | h
    · exact (h _ hlx).elim
    · exact (h _ hly).elim

theorem finished_y {b : Bool} {C : Commitment} {us : List Update} {r : Bool}
    {tx ty : List Msg} {up : Bool} {k : Kind} {w' : World}
    (hq : Down up tx ty ∨ up = true ∧ tx = [] ∧
      ty = .revokeAndAck C.height :: (if r then [.noop] else []))
    (hs : XStep (World.swap ⟨⟨b, next C us, next C us, .waitIdle r⟩,
      ⟨!b, (next C us).flip, C.flip, .answered (answer C us b)⟩, tx, ty, up, false⟩) k w') :
    Inv w'.swap := by
  cases k with
  | cut => exact finished_x hq (XStep.cut_swap hs)
  | link => exact finished_x hq (XStep.link_swap hs)
  | cmd c =>
    cases hs with
    | cmd _ l s hup _ h =>
      dsimp only [World.swap] at h
      exact (cmd_none c h (fun _ => ⟨by simp, by simp, by simp⟩)).elim
  | recv =>
    cases hs with
    | recv m rest' l s hup _ hq' h =>
      dsimp only [World.swap] at h hup hq' ⊢
      rcases hq with hd | ⟨-, htx, hty⟩
      · exact (up_of_down hd hup).elim
      rw [hty] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_rev_answered] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Conf.idle (!b) (next C us).flip r rfl (by simp) rfl hup (by simp [htx]) rfl)
    | reject m rest' e hup _ hq' h =>
      dsimp only [World.swap] at h hup hq'
      rcases hq with hd | ⟨-, htx, hty⟩
      · exact (up_of_down hd hup).elim
      rw [hty] at hq'
      simp only [List.cons.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [recv_rev_answered] at h
      cases h

/-! ## Every reachable world -/

theorem conf_x {w w' : World} {k : Kind} (hc : Conf w) (hs : XStep w k w') : Inv w' := by
  cases hc with
  | building b C vs rest r tx ty up hv hq => exact building_x hv hq hs
  | yielding b C r tx ty up hq => exact yielding_x hq hs
  | signed b C vs rest r tx ty up hne hv hq => exact signed_x hne hv hq hs
  | answered b C us tx ty up hq => exact answered_x hq hs
  | revoked b C us tx ty up hq => exact revoked_x hq hs
  | finished b C us r tx ty up hq => exact finished_x hq hs

theorem conf_y {w w' : World} {k : Kind} (hc : Conf w) (hs : XStep w.swap k w') :
    Inv w'.swap := by
  cases hc with
  | building b C vs rest r tx ty up hv hq => exact building_y hv hq hs
  | yielding b C r tx ty up hq => exact yielding_y hq hs
  | signed b C vs rest r tx ty up hne hv hq => exact signed_y hne hv hq hs
  | answered b C us tx ty up hq => exact answered_y hq hs
  | revoked b C us tx ty up hq => exact revoked_y hq hs
  | finished b C us r tx ty up hq => exact finished_y hq hs

/-- **Every step keeps the invariant.** -/
theorem inv_step {w w' : World} {a : Side × Kind} (hi : Inv w) (hs : Step w a w') : Inv w' := by
  obtain ⟨side, k⟩ := a
  cases side with
  | x =>
    have hs : XStep w k w' := hs
    rcases hi with hc | hc
    · exact conf_x hc hs
    · have hs' : XStep w.swap.swap k w' := by simpa using hs
      simpa using (conf_y hc hs').swap
  | y =>
    have hs : XStep w.swap k w'.swap := hs
    rcases hi with hc | hc
    · simpa using conf_y hc hs
    · simpa using (conf_x hc hs).swap

/-- A new channel is in the invariant. -/
theorem inv_init : Inv World.init :=
  Or.inl (Conf.idle true ⟨0, .empty⟩ false rfl rfl rfl rfl rfl rfl)

/-- **Every reachable world is in the invariant.** -/
theorem reach_inv {w : World} (h : Reach w) : Inv w := by
  induction h with
  | init => exact inv_init
  | step a _ hs ih => exact inv_step ih hs

end PqChain.Pair
