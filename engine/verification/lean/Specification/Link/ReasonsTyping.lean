module
public import Specification.Link.Plan

/-! The reasons of the kind typing (`engine/src/core/plan/typing_reasons.rs`, `plan::reasons::typing_reasons`):
at one spot, every reason that `Spot.Fails` gives of the kind `typing`, filtered and flagged as
`Reports` says. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `plan::reasons::typing_reasons` ends, and appends exactly the reports of `Reports P A L` of the
kind typing at the spot: every report that it appends stands for a report of `Reports P A L` of that
kind and spot, every such report is stood for by one that it appends, and no two that it appends stand
for the same report. The shared data of the checks are those of `Shared::new`. The reasons that walk an
expression alone (`Reason.WalksExpression`) are those of a spot whose evidence fits the expression
(`Spot.RootFits`, a filter of `Reports`). -/
def Decide.reasonsTyping : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared), plan.Shared.new d.program d.annotations d.limits = .ok sh →
    ∀ (s : plan.reports.Spot) (spot : Spot), SpotRep s spot →
    ∀ (out : alloc.vec.Vec plan.reports.Report), out.val.length < 2 ^ 63 →
    ∃ out', plan.reasons.typing_reasons d.program d.annotations sh s out = .ok out' ∧
      ∃ new, out'.val = out.val ++ new ∧
        (∀ r ∈ new, ∃ x ∈ Reports P A L, x.kind = .typing ∧ x.spot = spot ∧ ReportRep r x) ∧
        (∀ x ∈ Reports P A L, x.kind = .typing → x.spot = spot → ∃ r ∈ new, ReportRep r x) ∧
        new.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x)

end Lemma.Link
