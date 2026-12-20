module
public import Specification.Link.Plan
public import Proofs.Encode.New
public import Proofs.PlanRoom

/-! Workspace bounds for the planner computations used by request admission. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

/-- Space for a fresh table entry and for the final fuel iteration. -/
structure PlanWorkspace (rp : ir.program.Program) (ra : ir.annotations.Annotations) : Prop where
  members : (rp.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max
  annotations : ra.members.val.length + 1 ≤ Usize.max
  fuel : rp.definitions.val.length < Usize.max
  tables : (rp.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max
  rows : (rp.definitions.val.map fun D => (D.tables.val.map fun t => t.rows.val.length).sum).sum + 1 ≤
    Usize.max

theorem PlanInputs.workspace {rp ra P A} (h : PlanInputs rp ra P A) : PlanWorkspace rp ra := by
  obtain ⟨hp, -, -, -, hP, -, hR⟩ := h
  have items := hP.items
  have large := (Program.largest_spec hP.2.2.1).1
  unfold DataRoom at hR
  refine ⟨Encode.members_room hp hP, by omega, ?_, Encode.tables_room hp hP, Encode.rows_room hp hP⟩
  rw [hp.1.length_eq]
  omega

end Lemma.Link
