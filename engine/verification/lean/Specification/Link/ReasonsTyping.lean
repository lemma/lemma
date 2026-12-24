module
public import Specification.Link.Plan

/-! The reasons of the kind typing (`engine/src/core/plan/typing_reasons.rs`, `plan::reasons::typing_reasons`):
at one spot, every reason that `Spot.Fails` gives of the kind `typing`, filtered and flagged as
`Reports` says. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `plan::reasons::typing_reasons` ends, and appends exactly the reports of `Reports P A` of the
kind typing at the spot: every report that it appends stands for a report of `Reports P A` of that
kind and spot, every such report is stood for by one that it appends, and those that it appends are
in the order of the reports (`Report.Before`), so no two stand for the same report. The shared data of the checks are those of `Shared::new`. The reasons that walk an
expression alone (`Reason.WalksExpression`) are those of a spot whose evidence fits the expression
(`Spot.RootFits`, a filter of `Reports`). -/
def Decide.reasonsTyping : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations), PlanRep d P A →
    P.Fits → Annotations.Fits P A → DataRoom d.program d.annotations →
    ∀ (sh : plan.Shared), plan.Shared.new d.program d.annotations = .ok sh →
    ∀ (s : plan.reports.Spot) (spot : Spot), SpotRep s spot →
    ∀ (out : alloc.vec.Vec plan.reports.Report), out.val.length ≤ Usize.max / 2 →
    ∃ out', plan.reasons.typing_reasons
      plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer
      d.program d.annotations sh s out () = .ok (.Ok out',()) ∧
      ∃ new, out'.val = out.val ++ new ∧
        (∀ r ∈ new, ∃ x ∈ Reports P A, x.kind = .typing ∧ x.spot = spot ∧ ReportRep r x) ∧
        (∀ x ∈ Reports P A, x.kind = .typing → x.spot = spot → ∃ r ∈ new, ReportRep r x) ∧
        new.Pairwise (fun r r' => ∀ x x', ReportRep r x → ReportRep r' x' → Report.Before P A x x')

end Lemma.Link
