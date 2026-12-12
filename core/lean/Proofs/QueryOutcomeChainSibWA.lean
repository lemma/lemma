module
public import Proofs.QueryOutcomeChainSibOwn
public import Proofs.QueryOutcomePinCross

/-! Part OE of goal 5, run 28, step (a): **the check of a place of the widening world with the makers of
the accepting world** (`OutcomeSib.sib_hold_wa`).

In the accepting world, a binder of a frame of an entry of the answer is an element of a list of the
widening world (`MadeXProof.SrcI`, second disjunct), whose frame satisfies the check of the widening
world (`madeXW`, run 28). The element is an outcome of the widening world there, not of the accepting
world (the list may change in the accepting world, `cov`), so its check is taken in the widening world
(`below_all` there), with the makers of the applications of the accepting world (`relCheck`'s `wm`), so
that what it gives is what the accepting world asks.

- `madeX_wa`: an instance made in the widening world is made in the accepting world, with the sources
  of the setup (`SrcC`): the goodness of places (`twin_wa`), the roots (`unsettled_acc`) and the
  regions (one evidence) carry over.
- `at_rel_wa`: the obligations of the rules (`at_rel` with the pinning of a maker in the accepting
  world: `madeX_unique`, `frame_pin` with `pinCross`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank OutcomeChain OutcomeChain.MadeXProof Demand

variable {c : Ctx} {A : Annotations} {L : Limits}

/-! ## From the widening world to the accepting world -/

theorem goodP_wa {π : Place} (h : GoodP (c.widening A L) A π) : GoodP (c.accepting A L) A π :=
  RKA.tP (twin_wa c A L) h

theorem isRoot_wa (hS : Setup c A L) {R : Key} {dd : Nat} (h : Ren.IsRoot (c.widening A L) R dd) :
    Ren.IsRoot (c.accepting A L) R dd := by
  obtain ⟨Φ, l, D, m, hR, hms, hD, hm, hT, hu⟩ := h
  exact ⟨Φ, l, D, m, hR, hms, hD, hm, hT, PinCrossProof.unsettled_acc hS hu⟩

theorem srcC_wa {κ : Place} {v : Value} (h : SrcI (c.widening A L) A c L κ v) :
    SrcC (c.accepting A L) A c L κ v :=
  .inr ⟨rfl, srcW_of_srcI_wid h⟩

theorem idxS_wa {Φ : Frame} (h : IdxS (SrcI (c.widening A L) A c L) Φ) :
    IdxS (SrcC (c.accepting A L) A c L) Φ := by
  intro k t j op hk
  obtain ⟨l, b, v, ts, h1, h2, h3, h4⟩ := h k t j op hk
  exact ⟨l, b, v, ts, h1, srcC_wa h2, h3, h4⟩

/-- **An instance made in the widening world is made in the accepting world.** -/
theorem madeX_wa (hS : Setup c A L) {i : Instance}
    (h : MadeX (c.widening A L) A (SrcI (c.widening A L) A c L) i) :
    MadeX (c.accepting A L) A (SrcC (c.accepting A L) A c L) i := by
  induction h with
  | root => exact .root
  | row _ hRg hD hm hT ih => exact .row ih hRg hD hm hT
  | rootRow hR => exact .rootRow (isRoot_wa hS hR)
  | app hg hI hRg _ ih => exact .app (goodP_wa hg) (idxS_wa hI) hRg ih

/-! ## The obligations of the rules -/

/-- **The obligations of the rules at a good place of the widening world whose frame satisfies its
`madeXC`, with the makers of the accepting world.** -/
theorem at_rel_wa (hS : Setup c A L) (κ : Place) (hg : GoodP (c.widening A L) A κ)
    (hB : FrameHold.HoldF (madeXC (c.widening A L) A c L) κ.frame) :
    FrameOwn.At (c.widening A L) (relCheck (c.widening A L) A (SrcC (c.accepting A L) A c L)
      (c.accepting A L) (madeXC (c.widening A L) A c L) (Rk (c.widening A L) A) κ) κ where
  app f n args he hmo := by
    have E : Env (c.widening A L) A L := env_widening hS
    have Ea : Env (c.accepting A L) A L := env_accepting hS
    have hpin : PinS (SrcC (c.accepting A L) A c L) := pinS_srcC hS (.inr rfl) pinCross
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
      have hmΦ : MadeX (c.accepting A L) A (SrcC (c.accepting A L) A c L) Φ.instance :=
        madeX_wa hS (madeX_of hB)
      have hii : M.instance = Φ.instance := madeX_unique Ea hpin hmM hmΦ hpp
      obtain ⟨Γ₁, ns₁, ops₁, a₁, ho₁⟩ := tied_apply hgM
      obtain ⟨Γ₂, ns₂, ops₂, a₂, ho₂⟩ := tied_apply (goodP_wa hg)
      rw [hii] at ho₁
      obtain ⟨how, hoe, -, -⟩ := apply_key_unique Ea.scope ho₁ ho₂
      have hlen : M.positions.length = Φ.positions.length := by
        have := congrArg List.length hoe
        simpa [Frame.operators, Frame.positions] using this
      have hqs : qs = Φ.positions := hq.eq_of_length (by rw [← hpos, hlen])
      have hMΦ : M = Φ := frame_pin hpin (goodP_frame hgM) (goodP_frame (goodP_wa hg)) hIM
        (idxS_wa (idxS_of hB)) hii how hoe (hpos.trans hqs)
      subst hMΦ
      exact ⟨levels_self ⟨M, _⟩, Or.inr (heldOwn_self ⟨M, _⟩)⟩
  row l fb D m dd n he hD hm hT hb hreq j hj := by
    have E : Env (c.widening A L) A L := env_widening hS
    obtain ⟨Φ, e⟩ := κ
    change e = _ at he
    subst he
    refine ⟨(worldCheckX (c := c) E).row hg hB hD hm hT hb hreq j hj,
      fun X M ⟨⟨f', n', args', hX, _⟩, hp⟩ => Or.inr (ancHeld_of_prefix ?_)⟩
    exact app_prefix_row (by rw [hX]; rfl) hp
  sup l fb D m dd he hb hD hm hT hs hN := by
    have E : Env (c.widening A L) A L := env_widening hS
    refine ⟨(worldCheckX (c := c) E).sup hB hb hD hm hT hs hN,
      fun X M ⟨⟨f', n', args', hX, _⟩, hp⟩ => Or.inr (ancHeld_of_prefix ?_)⟩
    refine app_prefix_row (l := l) (k := 0) (by rw [hX]; rfl) ?_
    simpa [Frame.keyOf, Instance.path] using hp
  list l b v ts j t hbo hnc hmo hv ht := by
    have E : Env (c.widening A L) A L := env_widening hS
    have H : TS.Hyp (c.widening A L) A L := TS.hyp_widening hS (chOf c A L)
    have hgl := (ranked_operand H hg (l := l) (Or.inl (by simp [hbo]))).1
    exact And.intro ((worldCheckX (c := c) E).list (π := ⟨κ.frame, l⟩) hgl hB hnc hmo hv ht κ.expr b hbo)
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
  pend l b hbo := by
    have E : Env (c.widening A L) A L := env_widening hS
    exact ⟨madeXC_pend (c := c) E hB, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  nm l he := by
    have H : TS.Hyp (c.widening A L) A L := TS.hyp_widening hS (chOf c A L)
    obtain ⟨Φ, e⟩ := κ
    change e = _ at he
    subst he
    exact Or.inl (rk_name H hg)
  proj e l ds ty j he hj := by
    have H : TS.Hyp (c.widening A L) A L := TS.hyp_widening hS (chOf c A L)
    obtain ⟨Φ, e'⟩ := κ
    change e' = _ at he
    subst he
    exact Or.inl (rk_project H hg hj)
  key l v ts hx hm hv t ht j hj D hD k hk := by
    have H : TS.Hyp (c.widening A L) A L := TS.hyp_widening hS (chOf c A L)
    obtain ⟨Φ, e⟩ := κ
    exact Or.inl (rk_key H hg hx hm hv ht hj hD hk)

/-- **The outcomes and the elements of every good place of the widening world whose frame satisfies
its `madeXC` satisfy its check, with the makers of the accepting world.** -/
theorem sib_hold_wa (hS : Setup c A L) (κ : Place) (hg : GoodP (c.widening A L) A κ)
    (hB : FrameHold.HoldF (madeXC (c.widening A L) A c L) κ.frame) :
    (∀ o, MayOut (c.widening A L) κ o →
      FrameOwn.HoldO (relCheck (c.widening A L) A (SrcC (c.accepting A L) A c L) (c.accepting A L)
        (madeXC (c.widening A L) A c L) (Rk (c.widening A L) A) κ) o) ∧
    (∀ t, ElemFrom (c.widening A L) κ t →
      FrameOwn.HoldT (relCheck (c.widening A L) A (SrcC (c.accepting A L) A c L) (c.accepting A L)
        (madeXC (c.widening A L) A c L) (Rk (c.widening A L) A) κ) t) :=
  below_all (w := c.widening A L) (wm := c.accepting A L) (Src := SrcC (c.accepting A L) A c L)
    (B := madeXC (c.widening A L) A c L) (Rk := Rk (c.widening A L) A)
    (ranked_world (TS.hyp_widening hS (chOf c A L))) (fun _ hlt h => rk_up hlt h)
    (fun κ' hg' hB' => at_rel_wa hS κ' hg' hB') κ hg hB

end OutcomeSib

end Lemma.Ir
