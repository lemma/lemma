module
public import Proofs.TotalExists
public import Proofs.FiniteAnswers

/-! Termination and type safety over finite input. The constructions use the
same dependency order for root evaluation, sweeping and total answers. -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {es fs : List Entry}

theorem StructuralSetup.evaluate (h : StructuralSetup c A) :
    ∃ es, EvalLaw c es := by
  obtain ⟨G, hG, -, -⟩ := h.assignment
  exact hG.evaluate

theorem EvalLaw.in_sweep (h : EvalLaw c es) (g : SweepLaw c fs) :
    es ⊆ fs :=
  h.subset g.1 fun π hr => g.2.1 π (.root hr)

theorem TotalLaw.typed (h : TotalLaw c es) (setup : StructuralSetup c A)
    {e : Entry} (he : e ∈ es) :
    ∃ (d : Nat) (Γ : Scope) (a : Ann),
      Occ c.prog A d Γ e.place.expr a ∧
      FrameTy c.prog A e.place.frame Γ ∧
      (∀ T, Typed c.prog Γ e.place.expr T →
        OutcomeTy c.prog A e.place.frame T e.outcome) ∧
      ((∀ m u, e.place.expr ≠ .sizeOf m u) → ∃ T, Typed c.prog Γ e.place.expr T) := by
  have hc : ∀ π, PlacedIn c es π → HasEntry es π := fun π hp => h.2.1 π hp.placed
  exact typeSoundnessFor setup h.1
    (fun _ x hx => .inl ((h.2.2 x (List.mem_of_getElem? hx)).placedIn hc)) e he

end Lemma.Ir
