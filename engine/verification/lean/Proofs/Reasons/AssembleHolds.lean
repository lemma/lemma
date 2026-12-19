module
public import Specification.Link.Plan
public import Proofs.Plan.ReportsShared
public import Proofs.Plan.ReportsSpotsTop
public import Proofs.Plan.ReportsTyped

/-! `plan::holds`: the premises of one kind at one spot, from the decisions of the Rust. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The decisions that the assembly uses. -/
structure Hyps : Prop where
  occ : Produce.occurrences
  defOcc : Produce.definitionOccurrences
  scopeOk : Decide.scopeOk
  namesDistinct : Decide.namesDistinct
  acyclic : Decide.acyclic
  ranked : Decide.ranked
  shapeOk : Decide.shapeOk
  measureOk : Decide.measureOk
  programRootOk : Decide.programRootOk
  sizeOk : Decide.sizeOk
  facts : Decide.facts

theorem hyps_of (h : Decisions) : Hyps := by
  obtain ⟨h1, h2, -, -, -, h6, h7, h8, h9, -, -, -, -, -, h15, h16, h17, -, h19, h20⟩ := h
  exact ⟨h1, h2, h6, h7, h8, h9, h16, h15, h17, h19, h20⟩

/-- The order in which a decision of one kind may need the premises of earlier kinds (the decisions
`Decide.ranked`, `Decide.memberOk` and `Decide.sizeOk` are made on expressions whose
scope, or typing, holds). -/
def rejectionOrder : List Rejection := [.scope, .ranking, .typing]

/-- A kind comes before another in the order of `rejectionOrder`. -/
def KindBefore (k' k : Rejection) : Prop :=
  ∃ i j : Nat, rejectionOrder[i]? = some k' ∧ rejectionOrder[j]? = some k ∧ i < j

/-- What the checks of a spot are given. -/
structure Env (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (sh : plan.Shared) : Prop where
  hy : Hyps
  hin : PlanInputs rp ra P A
  hA : AnnRepAll ra A
  hsh : SharedRep rp ra P A sh

/-- The kinds of the Rust are those of the Lean. -/
theorem holds_program_spec {rp ra P A sh} (E : Env rp ra P A sh)
    (k : plan.reports.Rejection) :
    ∃ b, plan.holds_program rp sh k = ok b ∧
      (b = true ↔ Spot.Holds P A (rejectionIr k) Spot.program) := by
  have hrep := E.hin.2.2.2.2.1
  cases k with
  | Scope =>
    simp only [plan.holds_program]
    obtain ⟨b, hb, hbi⟩ := E.hy.acyclic rp ra P A (alloc.vec.Vec.deref sh.facts.applications) E.hin
      (by simpa using E.hsh.apps)
    exact ⟨b, hb, by simpa [rejectionIr, Spot.Holds] using hbi⟩
  | Ranking =>
    simp only [plan.holds_program]
    exact ⟨true, rfl, by simp [rejectionIr, Spot.Holds]⟩
  | Typing =>
    simp only [plan.holds_program]
    obtain ⟨b, hb, hbi⟩ := E.hy.programRootOk rp ra P A E.hin
    exact ⟨b, hb, by simpa [rejectionIr, Spot.Holds] using hbi⟩

end Lemma.Link
