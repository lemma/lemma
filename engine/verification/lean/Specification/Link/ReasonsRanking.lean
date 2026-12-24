module
public import Specification.Link.Plan

/-! The reasons of the kind ranking (`engine/src/core/plan/ranking_reasons.rs`, `plan::reasons::ranking_reasons`):
at a spot, the reports of `Reports P A` of the kind `ranking` (`Spot.Fails`, `Spot.Secondary`,
`Ranked.FailsAt`, `Ranked.SecondaryAt`), appended to the reports found so far. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The spot is one of the program: a member or a size of a definition that it has (the checks of
the Rust index the definition of the spot: `definitions[d]` panics for a `d` out of range, so the
statement is of the spots the assembly enumerates). -/
def Spot.InProgram (P : Program) : Spot → Prop
  | .member d _ => d < P.definitions.length
  | .size d _ _ => d < P.definitions.length
  | _ => True

/-- `Decide.reasonsRanking`: for the plan data, a spot of the program and the reports found so far,
`ranking_reasons` ends and appends reports that stand for exactly the reports of `Reports P A` of the
kind ranking at the spot, each once, in the order of the reports (`Report.Before`). A `rank` report is made only where the evidence fits the root
expression of the spot (`Spot.RootFits`: `Reason.WalksExpression`), which is also where the typer that
the walk runs on the operands is bounded (`Annotations.Fits`); there is no premise on the
expressions. The caller bounds the reports found so far (a quarter of the indices, so that no `push` overflows). -/
def Decide.reasonsRanking : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations), PlanRep d P A →
    P.Fits → Annotations.Fits P A → DataRoom d.program d.annotations →
    ∀ (sh : plan.Shared), ReportIndexes d.program d.annotations P A sh →
    ∀ (spot : plan.reports.Spot) (s : Spot) (out : alloc.vec.Vec plan.reports.Report),
      SpotRep spot s → Spot.InProgram P s → out.val.length ≤ Usize.max / 2 →
      ∃ out', plan.reasons.ranking_reasons
        plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer d.program d.annotations sh spot out () =
          .ok (.Ok out',()) ∧
        ∃ new : List plan.reports.Report, out'.val = out.val ++ new ∧
          (∀ r ∈ new, ∃ x ∈ Reports P A, x.spot = s ∧ x.kind = .ranking ∧ ReportRep r x) ∧
          (∀ x ∈ Reports P A, x.spot = s → x.kind = .ranking → ∃ r ∈ new, ReportRep r x) ∧
          new.Pairwise (fun r r' => ∀ x x', ReportRep r x → ReportRep r' x' → Report.Before P A x x')

end Lemma.Link
