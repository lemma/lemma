module
public import Proofs.Plan.ListFallback
public import Proofs.Plan.WidthInputs

/-! The list check of the Rust (`ListsRefines`). -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Link

namespace Lemma.Proofs

/-- The list check of the Rust returns, true exactly when no list is missing. -/
theorem listsRefines_holds : ListsRefines := by
  intro d P A rep hp ha accepted
  have inputs : PlanInputs d.program d.annotations P A :=
    ⟨rep.1, rep.2.1, rep.2.2.1, rep.2.2.2.1, hp, ha⟩
  obtain ⟨r, run, -⟩ := spec_imp_exists (RoomUnit.missing_list_fallback_spec inputs.budget
    accepted.hshaped accepted.hscope accepted.htyped)
  have iff := RoomUnit.missing_list_fallback_iff inputs.budget accepted.hshaped accepted.hscope
    accepted.htyped
  rw [run, ok.injEq] at iff
  exact ⟨r, run, iff⟩

end Lemma.Proofs
