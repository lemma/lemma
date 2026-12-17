module
public import Proofs.TotalExists
public import Proofs.FiniteAnswers

/-! Termination and type safety over finite input. The constructions use the
same dependency order for root evaluation, sweeping and total answers. -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {es fs : List Entry}

theorem StructuralSetup.evaluate (h : StructuralSetup c A) :
    ∃ es, Execution.Evaluation c es := by
  obtain ⟨G, hG, -, -⟩ := h.assignment
  exact hG.evaluate

theorem Execution.Evaluation.in_sweep (h : Execution.Evaluation c es) (g : Execution.Sweep c fs) :
    es ⊆ fs :=
  h.subset g.1 fun π hr => g.2.1 π (.root hr)

theorem Execution.Total.typed (h : Execution.Total c es) (setup : StructuralSetup c A)
    {e : Entry} (he : e ∈ es) :
    ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
      Occ c.prog A d Γ ns e.place.expr a ∧
      FrameTyFor .structural c.prog A e.place.frame Γ ns ∧
      (∀ T, Typed c.prog Γ e.place.expr T →
        OutcomeTyFor .structural c.prog A e.place.frame T a.length e.outcome) ∧
      ((∀ m u, e.place.expr ≠ .sizeOf m u) → ∃ T, Typed c.prog Γ e.place.expr T) := by
  have hc : ∀ π, PlacedIn c es π → HasEntry es π := fun π hp => h.2.1 π hp.placed
  exact typeSoundnessFor (mode := .structural) (L := ⟨0,0⟩) setup h.1
    (fun _ x hx => .inl ((h.2.2 x (List.mem_of_getElem? hx)).placedIn hc)) e he

end Lemma.Ir
