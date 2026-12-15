module
public import Specification.Link.Plan

/-! The reasons of the kind ranking (`engine/src/core/plan/ranking_reasons.rs`, `plan::reasons::ranking_reasons`):
at a spot, the reports of `Reports P A L` of the kind `ranking` (`Spot.Fails`, `Spot.Secondary`,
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
`ranking_reasons` ends and appends reports that stand for exactly the reports of `Reports P A L` of the
kind ranking at the spot, each once. A `rank` report is made only where the evidence fits the root
expression of the spot (`Spot.RootFits`: `Reason.WalksExpression`), which is also where the typer that
the walk runs on the operands is bounded (`Annotations.Representable`); there is no premise on the
expressions. The caller bounds the reports found so far (`2^40`, so that no `push` overflows). -/
def Decide.reasonsRanking : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared) (spot : plan.reports.Spot) (s : Spot)
      (out : alloc.vec.Vec plan.reports.Report),
      List.Forall₂
        (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
          List.Forall₂ (OccurrenceRep d.program d.annotations) v.val (p.1.occs A p.2 0))
        sh.occs.val P.definitions.zipIdx →
      SpotRep spot s → Spot.InProgram P s → out.val.length < 2 ^ 40 →
      ∃ out', plan.reasons.ranking_reasons d.program d.annotations sh spot out = .ok out' ∧
        ∃ new : List plan.reports.Report, out'.val = out.val ++ new ∧
          (∀ r ∈ new, ∃ x ∈ Reports P A L, x.spot = s ∧ x.kind = .ranking ∧ ReportRep r x) ∧
          (∀ x ∈ Reports P A L, x.spot = s → x.kind = .ranking → ∃ r ∈ new, ReportRep r x) ∧
          new.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x)

end Lemma.Link
