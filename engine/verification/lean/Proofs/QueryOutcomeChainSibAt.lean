module
public import Proofs.QueryOutcomeChainSibRank
public import Proofs.QueryOutcomeChainMadeX

/-! Part OE of goal 5, run 27, step (3): **the obligations of the rules for the check of a place**
(`OutcomeSib.at_rel`), with the base check `madeXC` and the rank part `Rk`.

At a good place `κ` whose frame satisfies `madeXC`, the rules ask (`FrameOwn.At`):

- of the instance an application makes: `madeXC` (`worldCheckX`), and every application on its path
  is on the path of the instance of the frame of `κ` (`AncHeld`), or it is the application of `κ`
  itself, in the frame of `κ` (the maker frame is pinned: `madeX_unique`, `apply_key_unique`,
  `frame_pin`), whose levels and owner the frame of `κ` holds;
- of a row and a supplied row: `madeXC`, and the applications on its path are on the path of the
  instance of the frame of `κ` (a path of an application ends with the application or a position after
  positions, never with a label or a label and a position);
- of the binders: `madeXC`, and the binder is made by `κ` (`belowCheck`);
- of the owner pairs a name, a projection or a key reads: the rank part (`rk_name`, `rk_project`,
  `rk_key`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank OutcomeChain OutcomeChain.MadeXProof Demand

variable {w : World} {A : Annotations}

/-! ## Paths of applications -/

theorem label_ne_app (q : Key) (l : Nat) (p : Key) (n : Nat) (ps : List Nat) :
    q ++ [.label l] ≠ p ++ [.application n] ++ ps.map Segment.position := by
  intro h
  rcases List.eq_nil_or_concat ps with rfl | ⟨ys, y, rfl⟩
  · simp only [List.map_nil, List.append_nil] at h
    exact absurd (last_inj h).2 (by simp)
  · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
      ← List.append_assoc] at h
    exact absurd (last_inj h).2 (by simp)

/-- An application path on the path of a row `q ++ [l, k]` is on `q`. -/
theorem app_prefix_row {X : Key} {p q : Key} {n : Nat} {ps : List Nat} {l k : Nat}
    (hX : X = p ++ [.application n] ++ ps.map Segment.position)
    (h : X <+: q ++ [.label l, .position k]) : X <+: q := by
  rw [show q ++ [Segment.label l, .position k] = (q ++ [.label l]) ++ [.position k] by simp,
    List.prefix_concat_iff] at h
  rcases h with h | h
  · exact absurd (hX ▸ h.symm) (by
      rw [show q ++ [Segment.label l] ++ [.position k] = q ++ [.label l, .position k] by simp]
      exact row_ne_app _ _ _ _ _ _)
  rw [List.prefix_concat_iff] at h
  rcases h with h | h
  · exact absurd (hX ▸ h.symm) (label_ne_app _ _ _ _ _)
  · exact h

/-- A prefix of an application path `I ++ [n] ++ Ps` is on `I`, or is `I ++ [n] ++ qs` with `qs` a
prefix of `Ps`. -/
theorem app_prefix_app {X I : Key} {n : Nat} :
    ∀ {Ps : List Nat}, X <+: I ++ [.application n] ++ Ps.map Segment.position →
      X <+: I ∨ ∃ qs, qs <+: Ps ∧ X = I ++ [.application n] ++ qs.map Segment.position := by
  intro Ps
  induction Ps using List.reverseRecOn with
  | nil =>
    intro h
    simp only [List.map_nil, List.append_nil] at h
    rcases (List.prefix_concat_iff).1 h with h | h
    · exact Or.inr ⟨[], List.nil_prefix, by simpa using h⟩
    · exact Or.inl h
  | append_singleton ys y ih =>
    intro h
    rw [List.map_append, ← List.append_assoc] at h
    rcases (List.prefix_concat_iff).1 h with h | h
    · refine Or.inr ⟨ys ++ [y], List.prefix_refl _, ?_⟩
      rw [h, List.map_append, ← List.append_assoc]
      rfl
    · rcases ih h with h' | ⟨qs, hq, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨qs, hq.trans (List.prefix_append _ _), h'⟩

/-! ## What the frame of `κ` holds -/

variable {Src : Place → Value → Prop}

theorem ancHeld_of_prefix {κ : Place} {X : Instance} (h : X.path <+: κ.frame.instance.path) :
    AncHeld κ X :=
  fun hF => hF.instance'.holds h

theorem heldOwn_self (κ : Place) : HeldOwn w A Src κ κ.frame.instance κ.frame.owner :=
  fun hF => hF.owns ⟨rfl, rfl⟩

theorem levels_self (κ : Place) : LevelsBelow w A κ κ.frame :=
  fun ys _ _ _ hb => Or.inr (Or.inr ⟨κ.frame, Or.inl rfl, rfl, rfl, by
    rw [hb]; exact List.suffix_append _ _⟩)

/-! ## The obligations -/

variable {c : Ctx} {L L' : Limits}

theorem idxS_srcC {Φ : Frame} (h : IdxS (SrcI w A c L') Φ) : IdxS (SrcC w A c L') Φ := by
  intro k t j op hk
  obtain ⟨l, b, v, ts, h1, h2, h3, h4⟩ := h k t j op hk
  exact ⟨l, b, v, ts, h1, srcC_of_srcI h2, h3, h4⟩

/-- **The obligations of the rules at a good place whose frame satisfies `madeXC`.** -/
theorem at_rel (E : Env w A L') (hpin : PinS (SrcC w A c L')) (H : TS.Hyp w A L) (κ : Place)
    (hg : GoodP w A κ) (hB : FrameHold.HoldF (madeXC w A c L') κ.frame) :
    FrameOwn.At w (relCheck w A (SrcC w A c L') w (madeXC w A c L') (Rk w A) κ) κ where
  app f n args he hmo := by
    obtain ⟨Φ, e⟩ := κ
    change e = _ at he
    subst he
    refine ⟨(worldCheckX (c := c) E).app hg hB hmo, fun X M ⟨⟨f', n', args', hX, hgM, hIM, hmM⟩, hp⟩ => ?_⟩
    have hXp : X.path = M.instance.path ++ [.application n'] ++ M.positions.map Segment.position := by
      rw [hX]; rfl
    rcases app_prefix_app (X := X.path) hp with h | ⟨qs, hq, h⟩
    · exact Or.inr (ancHeld_of_prefix h)
    · left
      rw [hXp] at h
      obtain ⟨hpp, rfl, hpos⟩ := app_path_inj h
      have hmΦ : MadeX w A (SrcC w A c L') Φ.instance :=
        (madeX_of hB).mono fun _ _ h => srcC_of_srcI h
      have hii : M.instance = Φ.instance := madeX_unique E hpin hmM hmΦ hpp
      obtain ⟨Γ₁, ns₁, ops₁, a₁, ho₁⟩ := tied_apply hgM
      obtain ⟨Γ₂, ns₂, ops₂, a₂, ho₂⟩ := tied_apply hg
      rw [hii] at ho₁
      obtain ⟨how, hoe, -, -⟩ := apply_key_unique E.scope ho₁ ho₂
      have hlen : M.positions.length = Φ.positions.length := by
        have := congrArg List.length hoe
        simpa [Frame.operators, Frame.positions] using this
      have hqs : qs = Φ.positions := hq.eq_of_length (by rw [← hpos, hlen])
      have hMΦ : M = Φ := frame_pin hpin (goodP_frame hgM) (goodP_frame hg) hIM
        (idxS_srcC (idxS_of hB)) hii how hoe (hpos.trans hqs)
      subst hMΦ
      exact ⟨levels_self ⟨M, _⟩, Or.inr (heldOwn_self ⟨M, _⟩)⟩
  row l fb D m dd n he hD hm hT hb hreq j hj := by
    obtain ⟨Φ, e⟩ := κ
    change e = _ at he
    subst he
    refine ⟨(worldCheckX (c := c) E).row hg hB hD hm hT hb hreq j hj,
      fun X M ⟨⟨f', n', args', hX, _⟩, hp⟩ => Or.inr (ancHeld_of_prefix ?_)⟩
    exact app_prefix_row (by rw [hX]; rfl) hp
  sup l fb D m dd he hb hD hm hT hs hN := by
    refine ⟨(worldCheckX (c := c) E).sup hB hb hD hm hT hs hN,
      fun X M ⟨⟨f', n', args', hX, _⟩, hp⟩ => Or.inr (ancHeld_of_prefix ?_)⟩
    refine app_prefix_row (l := l) (k := 0) (by rw [hX]; rfl) ?_
    simpa [Frame.keyOf, Instance.path] using hp
  list l b v ts j t hbo hnc hmo hv ht := by
    have hgl := (ranked_operand H hg (l := l) (Or.inl (by simp [hbo]))).1
    exact And.intro ((worldCheckX (c := c) E).list (π := ⟨κ.frame, l⟩) hgl hB hnc hmo hv ht κ.expr b hbo)
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
  pend l b hbo := ⟨madeXC_pend (c := c) E hB, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  nm l he := by
    obtain ⟨Φ, e⟩ := κ
    change e = _ at he
    subst he
    exact Or.inl (rk_name H hg)
  proj e l ds ty j he hj := by
    obtain ⟨Φ, e'⟩ := κ
    change e' = _ at he
    subst he
    exact Or.inl (rk_project H hg hj)
  key l v ts hx hm hv t ht j hj D hD k hk := by
    obtain ⟨Φ, e⟩ := κ
    exact Or.inl (rk_key H hg hx hm hv ht hj hD hk)

end OutcomeSib

end Lemma.Ir
