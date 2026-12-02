module
public import Specification.Link.Plan
public import Specification.Link.ReasonsShared

/-! The reasons of the kinds size and steps: `plan::size_reasons::size_reports` and
`plan::steps_reasons::steps_reports` against `Reports` (`Specification/Ir/Reports.lean`).

For the plan data, the spot and any incoming vector of reports, the function ends and its result is
the incoming reports and then `new`, which stands for exactly the reports of `Reports P A L` of its
kind at the spot: every report of `new` stands for one of them, every one of them is stood for by one
of `new`, and no two of `new` stand for the same. A `Vec` of the Rust holds at most `Usize.max`
items, so the incoming reports and those of the kind at the spot are no more than that. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `size_reasons` gives the reports of the kind size at the spot, and no others. -/
def Decide.reasonsSize : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared), SharedOccsFrames d.program d.annotations P A L sh →
    ∀ (s : plan.reports.Spot) (x : Spot), SpotRep s x →
    ∀ out : alloc.vec.Vec plan.reports.Report,
      (∀ ys : List Report, ys.Nodup →
        (∀ y ∈ ys, y ∈ Reports P A L ∧ y.kind = .size ∧ y.spot = x) →
        out.val.length + ys.length ≤ Usize.max) →
      ∃ out' new, plan.reasons.size_reasons d.program d.annotations sh s out = .ok out' ∧
        out'.val = out.val ++ new ∧
        (∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = .size ∧ y.spot = x ∧ ReportRep r y) ∧
        (∀ y ∈ Reports P A L, y.kind = .size → y.spot = x → ∃ r ∈ new, ReportRep r y) ∧
        new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y)

/-- `steps_reasons` gives the reports of the kind steps at the spot, and no others. -/
def Decide.reasonsSteps : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared), SharedOccsFrames d.program d.annotations P A L sh →
    ∀ (s : plan.reports.Spot) (x : Spot), SpotRep s x →
    ∀ out : alloc.vec.Vec plan.reports.Report,
      (∀ ys : List Report, ys.Nodup →
        (∀ y ∈ ys, y ∈ Reports P A L ∧ y.kind = .steps ∧ y.spot = x) →
        out.val.length + ys.length ≤ Usize.max) →
      ∃ out' new, plan.reasons.steps_reasons d.program d.limits sh s out = .ok out' ∧
        out'.val = out.val ++ new ∧
        (∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = .steps ∧ y.spot = x ∧ ReportRep r y) ∧
        (∀ y ∈ Reports P A L, y.kind = .steps → y.spot = x → ∃ r ∈ new, ReportRep r y) ∧
        new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y)

end Lemma.Link
