module
public import Proofs.Plan.ListFallback
public import Proofs.Plan.WidthInputs

/-! The list check of the Rust (`ListsRefines`). -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Link

namespace Lemma.Proofs

/-- The list check of the Rust returns, true exactly when no list is missing. -/
theorem listsRefines_of (hr : RoomRefines) : ListsRefines := by
  intro d P A rep hp ha accepted
  obtain ⟨r, checked, room⟩ := hr d.program d.annotations P A rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp ha
  unfold plan.input_lists.missing_list_fallback
  rw [checked]
  cases r with
  | Err s =>
    refine ⟨.Err s, ?_, room⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have inputs : PlanInputs d.program d.annotations P A :=
      ⟨rep.1, rep.2.1, rep.2.2.1, rep.2.2.2.1, room.1, room.2.1, room.2.2⟩
    obtain ⟨found, run, -⟩ := spec_imp_exists (RoomUnit.find_missing_spec inputs
      accepted.hshaped accepted.hscope accepted.htyped)
    have iff := RoomUnit.find_missing_iff inputs accepted.hshaped accepted.hscope accepted.htyped
    rw [run, ok.injEq] at iff
    refine ⟨.Ok found, ?_, iff⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch, run]

end Lemma.Proofs
