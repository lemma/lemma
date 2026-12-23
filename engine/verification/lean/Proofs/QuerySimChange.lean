module
public import Proofs.QuerySim
public import Proofs.QueryRank

/-! What the simulation needs of the lists that change in the source (`SimChange`, P8f), at the good
places: by induction on the order of the places (`μ`). A list that changes in the source may have a
`present` source there (`SimWorlds.fix₁`); it is the list operand of a place, so it is good and below
the place (`RankedWorld.operand`), and the places it depends on are good and not above it, so the
simulation at it needs `SimChange` only at lists below it. What the simulation needs besides
(`SimOkAtR`) is a premise here. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW.Rank

/-- The places that a good place depends on are good and not above it. -/
theorem World.Dep.good {w : World} {A : Annotations} (hR : RankedWorld w A) {π ρ : Place}
    (hd : World.Dep w π ρ) (hg : GoodP w A π) : GoodP w A ρ ∧ μ w A ρ ≤ μ w A π := by
  induction hd with
  | here => exact ⟨hg, le_rfl⟩
  | read _ hr ih =>
    obtain ⟨hg', hlt⟩ := hR.read ih.1 hr
    exact ⟨hg', le_trans (le_of_lt hlt) ih.2⟩
  | list _ hb ih =>
    exact (fun h => ⟨h.1, le_trans (le_of_lt h.2) ih.2⟩) (hR.operand ih.1 (Or.inl (by rw [hb]; rfl)))
  | pick _ hx ih =>
    obtain ⟨hg', hlt⟩ := hR.operand ih.1 (Or.inr (Or.inl hx))
    exact ⟨hg', le_trans (le_of_lt hlt) ih.2⟩
  | bound _ hk ih =>
    obtain ⟨hg', hlt⟩ := hR.element ih.1 hk
    exact ⟨hg', le_trans (le_of_lt hlt) ih.2⟩
  | elem _ ht ih =>
    obtain ⟨hg', hle⟩ := hR.elem ih.1 ht
    exact ⟨hg', le_trans hle ih.2⟩

/-- **P8f.** At every good place of the source, the simulation has what it needs, when it has
`SimOkAtR` at every place: `SimChange` follows by induction on `μ`. -/
theorem simOkS_good {w₁ w₂ : World} {O₁ O₂ : Key → Prop} {A : Annotations}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    (hR : RankedWorld w₁ A) (hag : ∀ π, SimAgree w₁ w₂ O₁ O₂ π)
    (hrest : ∀ κ κ₂, PRel w₂ κ κ₂ → SimOkAtR w₁ w₂ κ κ₂) :
    ∀ π, GoodP w₁ A π → SimOkS w₁ w₂ π := by
  intro π
  induction π using (InvImage.wf (μ w₁ A) wellFounded_lt).induction with
  | h π ih =>
    intro hg
    refine ⟨fun ρ _ => hrest ρ, ?_⟩
    intro Φ e l b hd hb hc Ψ hΦ
    obtain ⟨hge, hle⟩ := hd.good hR hg
    obtain ⟨hgl, hlt⟩ : GoodP w₁ A ⟨Φ, l⟩ ∧ μ w₁ A ⟨Φ, l⟩ < μ w₁ A ⟨Φ, e⟩ :=
      hR.operand hge (Or.inl (by rw [hb]; rfl))
    have hok : SimOkS w₁ w₂ ⟨Φ, l⟩ := ih _ (lt_of_lt_of_le hlt hle) hgl
    exact sim_mayBePresent hW hnf (hW.fix₁ _ hc) (hag _) hok ⟨rfl, hΦ⟩

/-- The target world of the pairs may yet supply only keys of members with no fallback. -/
theorem simNoFallback_widening (c : Ctx) (A : Annotations) :
    SimNoFallback (c.widening A) c.openW :=
  ⟨id, fun _ h => h.2.1⟩

/-- The two worlds of Shrinking agree on what every place may be: the requests of the target give
no rows. -/
theorem simAgree_widening {c c' : Ctx} {A : Annotations} (hS' : Setup c' A)
    (hE : Extends c c') (π : Place) :
    SimAgree (c'.widening A) (c.widening A) c'.openW c.openW π :=
  SimAgree.of_global (KeyAgree.widening hS' hE) fun h => h.elim

/-- `simOkS_good` for the Shrinking pair. -/
theorem simOkS_good_widening {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c')
    (hrest : ∀ κ κ₂, PRel (c.widening A) κ κ₂ → SimOkAtR (c'.widening A) (c.widening A) κ κ₂) :
    ∀ π, GoodP (c'.widening A) A π → SimOkS (c'.widening A) (c.widening A) π :=
  simOkS_good (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A)
    (ranked_widening hS' (chOf c' A)) (simAgree_widening hS' hE) hrest

/-- In the answer world no list changes. -/
theorem simChange_answer {c c' : Ctx} {A : Annotations} (π : Place) :
    SimChange (c'.answerWorld) (c.widening A) π :=
  fun _ _ _ _ _ _ hc => hc.elim

/-- What the simulation needs for the answer pair, at every place: no list changes. -/
theorem simOkS_answer_of {c c' : Ctx} {A : Annotations}
    (hrest : ∀ κ κ₂, PRel (c.widening A) κ κ₂ → SimOkAtR (c'.answerWorld) (c.widening A) κ κ₂) :
    ∀ π, SimOkS (c'.answerWorld) (c.widening A) π :=
  fun π => ⟨fun ρ _ => hrest ρ, simChange_answer π⟩

/-- At the fixpoint, a place that changes in the world of the requests that widen `c'` is good. -/
theorem widening_changes_good {c' : Ctx} {A : Annotations} (hS' : Setup c' A)
    {ρ : Place} (hc : (c'.widening A).Changes ρ) : GoodP (c'.widening A) A ρ :=
  QueryDepthW.Fix.good_with (((QueryDepthW.Fix.fix_exists hS') ρ).mp hc).1

/-- `SimChange` for the Shrinking pair at every place: a list changes only at a good place
(`widening_changes_good`), where `simOkS_good_widening` applies. -/
theorem simChange_widening {c c' : Ctx} {A : Annotations} (hS : Setup c A)
    (hS' : Setup c' A) (hE : Extends c c')
    (hrest : ∀ κ κ₂, PRel (c.widening A) κ κ₂ → SimOkAtR (c'.widening A) (c.widening A) κ κ₂)
    (π : Place) : SimChange (c'.widening A) (c.widening A) π := by
  intro Φ e l b _ _ hc Ψ hΦ
  have hW := SimWorlds.widening hS hS' hE
  exact sim_mayBePresent hW (simNoFallback_widening c A) (hW.fix₁ _ hc)
    (simAgree_widening hS' hE _)
    (simOkS_good_widening hS hS' hE hrest _ (widening_changes_good hS' hc)) ⟨rfl, hΦ⟩

end Lemma.Ir
