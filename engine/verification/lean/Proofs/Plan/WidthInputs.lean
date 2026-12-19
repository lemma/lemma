module
public import Specification.Link.Plan
public import Proofs.Encode.New

/-! Workspace bounds for the planner computations used by request admission. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

/-- The planner walks a program of the 64-bit target that fits the data format. -/
def Walkable (P : Program) := Platform64 ∧ P.Encodable

/-- Space for a fresh table entry and for the final fuel iteration. -/
structure PlanWorkspace (rp : ir.program.Program) (ra : ir.annotations.Annotations) : Prop where
  members : (rp.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max
  annotations : ra.members.val.length + 1 ≤ Usize.max
  fuel : rp.definitions.val.length < Usize.max
  tables : (rp.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max
  rows : (rp.definitions.val.map fun D => (D.tables.val.map fun t => t.rows.val.length).sum).sum + 1 ≤
    Usize.max
  search : TableSpec.SearchRoom rp
  sites : Platform64 ∨ TableSpec.prefixCount rp rp.definitions.val.length +
    (rp.definitions.val.map fun D => D.members.val.length).sum + 1 < Usize.max

def BudgetInputs (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) : Prop :=
  ProgramRep rp P ∧ WfProgram rp ∧ AnnRep ra P A ∧ WfAnnotations ra ∧
  Walkable P ∧ Annotations.Representable P A ∧ PlanWorkspace rp ra

theorem PlanInputs.budget {rp ra P A} (h : PlanInputs rp ra P A) : BudgetInputs rp ra P A := by
  obtain ⟨hp, hw, ha, hwf, hP, hA⟩ := h
  refine ⟨hp, hw, ha, hwf, ⟨hP.1, hP.2⟩, hA, Encode.members_room hp hP,
    Encode.ann_members_room hwf hP.1, ?_, Encode.tables_room hp hP, Encode.rows_room hp hP,
    Or.inl ?_, Or.inl hP.1⟩
  all_goals have h64 : System.Platform.numBits = 64 := hP.1
  · have hn := hP.2.2.1.1
    unfold nameLimit at hn
    rw [hp.1.length_eq]
    simp [Usize.max, Usize.numBits, UScalarTy.numBits, h64]
    omega
  · simp [Usize.max, Usize.numBits, UScalarTy.numBits, h64]

end Lemma.Link
