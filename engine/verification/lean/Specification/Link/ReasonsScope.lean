module
public import Specification.Link.Plan

/-! `plan::reasons::scope_reasons`: at one spot, every report of the kind scope that `Reports` holds,
each once, appended to the reports that come in. The Rust function returns at once where
the premise of the scope holds at the spot (`plan::holds`), so the statement takes that decision as
given: it ends and decides `Spot.Holds` of the kind scope. The occurrences that the shared checks hold
are those of every definition (`Shared::new`), and the facts decide `Program.Sealed` of every definition (`Facts::new`), which `ApplicationOpen` reads. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The new reports stand for exactly the reports of `Reports P A` of the kind scope at the spot, in
the order of the reports (`Report.Before`), so no two stand for one report. -/
def Decide.reasonsScope : Prop :=
  ∀ (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (sh : plan.Shared) (P : Program) (A : Annotations) (spot : plan.reports.Spot)
    (s : Spot) (out : alloc.vec.Vec plan.reports.Report),
    PlanInputs rp ra P A →
    SealedRep sh.facts.sealed.val P A → ReportIndexes rp ra P A sh → SpotRep spot s → out.val.length ≤ Usize.max / 2 →
    DirectDecision (plan.holds plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer
      () rp ra sh spot plan.reports.Rejection.Scope) (Spot.Holds P A .scope s) →
    ∃ out', plan.reasons.scope_reasons
      plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer rp ra sh spot out () =
        .ok (.Ok out',()) ∧
      ∃ new : List plan.reports.Report, out'.val = out.val ++ new ∧
        (∀ r ∈ new, ∃ x ∈ Reports P A, ReportRep r x ∧ x.kind = .scope ∧ x.spot = s) ∧
        (∀ x ∈ Reports P A, x.kind = .scope → x.spot = s → ∃ r ∈ new, ReportRep r x) ∧
        new.Pairwise (fun r r' => ∀ x x', ReportRep r x → ReportRep r' x' → Report.Before P A x x')

end Lemma.Link
