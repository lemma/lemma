module
public import Proofs.ProvenanceTheorem
public import Proofs.FinalIsFinal
public import Proofs.PassedTidy
public import Proofs.Stability

/-! The sources of an outcome: the sources of every violation of an answer are
all final or all `present`, have no duplicates and, but for those that fail at the place, come in the
order of first read; and the `present` case of theorem 10 gives the sources that `junction` fixes. -/

@[expose] public section

namespace Lemma.Ir

theorem Expr.selects_sublist (e : Expr) (ss : List Source) : (e.Selects ss).Sublist ss := by
  cases e <;> simp only [Expr.Selects, Sources.needed, Sources.mayYet] <;>
    (try split_ifs) <;> first | exact List.Sublist.refl _ | exact List.filter_sublist

/-- The sources of every violation of an answer are all final or all `present`. -/
theorem sourcesPure (c : Ctx) {es : List Entry} (h : IsAnswer c es) : SourcesPure es := by
  intro e he
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  exact h.pure i e hi

/-- The sources of every violation of an answer have no duplicates, and those that do not fail at the
place are in the order of first read. -/
theorem sourcesTidy (c : Ctx) {es : List Entry} (h : IsAnswer c es) : SourcesTidy c es := by
  intro i e hi
  refine ⟨h.tidy i e hi, ?_⟩
  have hp := provenance c es h i e hi
  exact hp.2.2.1.trans (Expr.selects_sublist _ _)

/-- Theorem 10: a final source is final, and the sources of the `present` case are those that
`junction` fixes. -/
theorem finalIsFinal (c : Ctx) {es : List Entry} (h : IsAnswer c es) : FinalIsFinal es := by
  intro i e hi M r hr o hMo s hs hf
  rcases finalIsFinal_cases c h i e hi r hr o hMo s hs hf with h1 | ⟨b, hb, h2 | ⟨h2, s', hs', hs'f⟩⟩
  · exact Or.inl h1
  · exact Or.inr ⟨b, hb, Or.inl h2⟩
  · refine Or.inr ⟨b, hb, Or.inr ⟨h2, ⟨s', hs', hs'f⟩, ?_⟩⟩
    have hp := (provenance c es h i e hi).2.2.2.1
    have hnf : ∀ x ∈ e.outcome.sources, ¬ Fails c M e x := by
      intro x _ hx
      have hc := hx.2.1
      cases hex : e.place.expr <;> simp_all [Expr.Absorbing, Expr.CanRaise]
    have hnv : e.outcome.NoValue := by
      intro v hv
      rw [hv] at hs'
      simp [Outcome.sources] at hs'
    rw [hp hnf (Or.inl hnv)]
    cases hex : e.place.expr <;> simp_all [Expr.Absorbing, Expr.Selects] <;> rfl

end Lemma.Ir
