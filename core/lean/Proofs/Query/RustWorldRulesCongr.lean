module
public import Proofs.Query.RustWorldRulesCompute

/-! Part C9b of goal 5, run 16: **what each rule of `compute` reads of the map of the records**.
`compute` (world.rs) runs its rules one after the other; each rule's model is stated at the map of
the world it leaves (`recOf`). A rule reads the map only at the places it finishes, which keep their
records while the world grows (`fin_stable`), so its model is the same at the map of the end
(`*_congr`, as `FinSrcOk` for `elements`). An exact record of the map of a world stays exact at the
map of a later world (**`recOf_exact_mono`**), finished or not. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool}

/-! ## Exactness at a later map -/

/-- **An exact record of the map of a world is exact at the map of a later world**: finished
there, its record is exact (`finRec_exact`); not finished there, it was not finished before
(`recOf_stable`), so both maps hold `noRec`. -/
theorem recOf_exact_mono {T : List Key} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    (h0 : WorldRep nodes heap W w wid ps T) (hS : StpR nodes w wid T W heap ps W' heap' ps')
    {ρ : Place} (hρ : ARec.Rep w ρ (recOf nodes W heap ps ρ)) :
    ARec.Rep w ρ (recOf nodes W' heap' ps' ρ) := by
  by_cases h' : ∃ a, FinRec nodes W' heap' ps' ρ a
  · obtain ⟨a, ha⟩ := h'
    rw [recOf_eq hS.1.rep.table.2.1 ha]
    exact finRec_exact hS.1.rep ha
  · have hn : ¬ ∃ a, FinRec nodes W heap ps ρ a := by
      rintro ⟨a, ha⟩
      exact h' ⟨a, (recOf_stable hS.keepsR hS.1.ext hS.1.pre h0.table.2.1 hS.1.rep.table.2.1
        ha).1⟩
    have e1 : recOf nodes W heap ps ρ = noRec := by unfold recOf; rw [dite_eq_right_of_eq_false (eq_false hn)]
    have e2 : recOf nodes W' heap' ps' ρ = noRec := by unfold recOf; rw [dite_eq_right_of_eq_false (eq_false h')]
    rw [e2]; rw [e1] at hρ; exact hρ

/-- The places finished in a world agree between its map and the map of a later world. -/
theorem recOf_agree {T : List Key} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    (h0 : WorldRep nodes heap W w wid ps T) (hS : StpR nodes w wid T W heap ps W' heap' ps')
    {L : List Place} (hF : ∀ ρ ∈ L, ∃ a, FinRec nodes W heap ps ρ a) :
    (∀ ρ ∈ L, ∃ a, FinRec nodes W' heap' ps' ρ a) ∧
      ∀ ρ ∈ L, recOf nodes W' heap' ps' ρ = recOf nodes W heap ps ρ :=
  fin_stable h0 hS (L := (· ∈ L)) hF

/-! ## `element_rules` -/

/-- The places `element_rules` finishes. -/
def elemFin (R : Place → ARec) (π : Place) : List Place := (elemList? π).toList ++ elemReads R π

theorem elem_congr {R R' : Place → ARec} {π : Place} (h : ∀ σ ∈ elemFin R π, R' σ = R σ) :
    elemFin R' π = elemFin R π ∧ elemReads R' π = elemReads R π ∧
      ∀ A, elementRep R' π A = elementRep R π A := by
  unfold elemFin elemReads elementRep at *
  rcases hl : elemList? π with _ | lp
  · simp
  · simp only [hl, Option.toList_some, List.singleton_append, List.mem_cons] at h ⊢
    have e : R' lp = R lp := h lp (Or.inl rfl)
    rw [e]
    refine ⟨rfl, rfl, fun A => (joinForced_congr _ _ fun σ hσ => (h σ (Or.inr hσ)).symm).symm⟩

/-! ## `pick_rules` -/

theorem pick_congr {R R' : Place → ARec} {π : Place} (h : ∀ σ ∈ pickFin R π, R' σ = R σ) :
    pickFin R' π = pickFin R π ∧ pickReads R' π = pickReads R π ∧
      ∀ A, pickRep R' π A = pickRep R π A := by
  unfold pickFin pickReads pickRep at *
  rcases hl : π.expr.picksFrom? with _ | l
  · simp
  · simp only [hl, List.mem_cons] at h ⊢
    have e : R' ⟨π.frame, l⟩ = R ⟨π.frame, l⟩ := h _ (Or.inl rfl)
    rw [e]
    refine ⟨rfl, rfl, fun A => ?_⟩
    split
    · next ht =>
      refine (joinForced_congr _ _ fun σ hσ => (h σ (Or.inr ?_)).symm).symm
      simp only [ht, ↓reduceIte]
      exact hσ
    · rfl

/-! ## `body_rules` -/

theorem body_congr {R R' : Place → ARec} {π : Place} (h : ∀ σ ∈ bodyFin R π, R' σ = R σ) :
    bodyFin R' π = bodyFin R π ∧ bodyReads R' π = bodyReads R π ∧
      mapEls R' π = mapEls R π ∧ ∀ A, bodyRep R' π A = bodyRep R π A := by
  rcases hl : π.expr.bodyOp? with _ | ⟨l, b⟩
  · have hm : ∀ R : Place → ARec, mapEls R π = [] := by
      intro R
      obtain ⟨Φ, x⟩ := π
      cases x <;> simp_all [Expr.bodyOp?, mapEls]
    simp [bodyFin, bodyReads, bodyRep, hl, hm]
  · have hf : bodyFin R π = ⟨π.frame, l⟩ ::
        (if (R ⟨π.frame, l⟩).rep.isTop ∧ π.expr = .product l b then [bodyPlace π l b] else []) := by
      simp [bodyFin, hl]
    have e : R' ⟨π.frame, l⟩ = R ⟨π.frame, l⟩ := h _ (by rw [hf]; exact List.mem_cons_self)
    have hm : mapEls R' π = mapEls R π := by
      obtain ⟨Φ, x⟩ := π
      cases x <;> simp only [mapEls]
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      rw [e]
    refine ⟨by simp [bodyFin, hl, e], by simp [bodyReads, hl, e], hm, fun A => ?_⟩
    simp only [bodyRep, hl, e]
    split
    · next ht =>
      by_cases hp : π.expr = .product l b
      · have eb : R' (bodyPlace π l b) = R (bodyPlace π l b) :=
          h _ (by rw [hf]; simp [ht, hp])
        simp [hp, eb]
      · simp [hp]
    · rfl

/-! ## `given_rules` -/

theorem fallback_congr {R R' : Place → ARec} {π : Place}
    (h : ∀ σ ∈ fallbackFin w π, R' σ = R σ) : fallbackSrc w R' π = fallbackSrc w R π := by
  unfold fallbackSrc
  unfold fallbackFin at h
  split
  · next l e hx =>
    simp only [hx] at h
    by_cases hc : π.frame.instance.argument l = none ∧ w.ctx.req (π.frame.keyOf l) = none
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      rw [h _ List.mem_cons_self]
    · simp only [not_and] at hc
      by_cases h1 : π.frame.instance.argument l = none
      · simp [h1, hc h1]
      · simp [h1]
  · rfl

theorem fallbackSrc_sub {R : Place → ARec} {π σ : Place} (h : σ ∈ fallbackSrc w R π) :
    σ ∈ fallbackFin w π := by
  unfold fallbackSrc at h
  unfold fallbackFin
  split at h
  · next l e hx =>
    simp only [hx]
    split at h
    · next hc =>
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.1, hc.2.1⟩)]
      exact h
    · simp at h
  · simp at h

/-! ## `key_rules` -/

/-- The list place of `unique`/`index`, which `key_rules` finishes. -/
def keyFin (π : Place) : List Place := (keyList? π.expr).toList.map fun l => ⟨π.frame, l⟩

theorem keyRd_congr {R R' : Place → ARec} {π : Place} (h : ∀ σ ∈ keyFin π, R' σ = R σ)
    (σ : Place) : KeyRd w R' π σ ↔ KeyRd w R π σ := by
  unfold KeyRd
  constructor
  · rintro ⟨l, hl, ht, hτ⟩
    have e : R' ⟨π.frame, l⟩ = R ⟨π.frame, l⟩ := h _ (by simp [keyFin, hl])
    rw [e] at ht hτ
    exact ⟨l, hl, ht, hτ⟩
  · rintro ⟨l, hl, ht, hτ⟩
    have e : R' ⟨π.frame, l⟩ = R ⟨π.frame, l⟩ := h _ (by simp [keyFin, hl])
    rw [← e] at ht hτ
    exact ⟨l, hl, ht, hτ⟩

/-! ## `elements` -/

theorem elems_congr {R R' : Place → ARec} {π : Place} {rd : List Place}
    (h : ∀ σ ∈ elemsFin w R π rd, R' σ = R σ) :
    elemsFin w R' π rd = elemsFin w R π rd ∧
      (passSrc π rd ++ memberSrc w R' π rd ++ pickedSrc R' π ++ endSrc R' π ++ foundSrc R' π) =
        (passSrc π rd ++ memberSrc w R π rd ++ pickedSrc R π ++ endSrc R π ++ foundSrc R π) := by
  unfold elemsFin at h ⊢
  simp only [List.mem_append] at h
  obtain ⟨m1, m2⟩ := (finSrcOk_member (w := w) π rd).congr R R' fun σ hσ => h σ (by tauto)
  obtain ⟨p1, p2⟩ := (finSrcOk_picked π).congr R R' fun σ hσ => h σ (by tauto)
  obtain ⟨e1, e2⟩ := (finSrcOk_end π).congr R R' fun σ hσ => h σ (by tauto)
  obtain ⟨f1, f2⟩ := (finSrcOk_find π).congr R R' fun σ hσ => h σ (by tauto)
  rw [m1, m2, p1, p2, e1, e2, f1, f2]
  exact ⟨rfl, rfl⟩

/-- The places `elements` adds are places it finishes. -/
theorem elemsSrc_sub {R : Place → ARec} {π : Place} {rd : List Place} {σ : Place}
    (h : σ ∈ passSrc π rd ++ memberSrc w R π rd ++ pickedSrc R π ++ endSrc R π ++ foundSrc R π) :
    σ ∈ elemsFin w R π rd := by
  unfold elemsFin
  simp only [List.mem_append] at h ⊢
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ((finSrcOk_member (w := w) π rd).sub R σ h))))
  · exact Or.inl (Or.inl (Or.inr ((finSrcOk_picked π).sub R σ h)))
  · exact Or.inl (Or.inr ((finSrcOk_end π).sub R σ h))
  · exact Or.inr ((finSrcOk_find π).sub R σ h)

end Lemma.Link.QueryWorld
