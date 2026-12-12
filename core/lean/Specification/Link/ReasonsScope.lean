module
public import Specification.Link.Plan

/-! `plan::reasons::scope_reasons`: at one spot, every report of the kind scope that `Reports` holds,
each once, appended to the reports that come in. The Rust function returns at once where
the premise of the scope holds at the spot (`plan::holds`), so the statement takes that decision as
given: it ends and decides `Spot.Holds` of the kind scope. The occurrences that the shared checks hold
are those of every definition with no frames (`Shared::new`), which the count of occurrences reads,
and the facts decide `Program.Sealed` of every definition (`Facts::new`), which `ApplicationOpen` reads. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The new reports stand for exactly the reports of `Reports P A L` of the kind scope at the spot, and
no two stand for one report. -/
def Decide.reasonsScope : Prop :=
  ∀ (rp : ir.program.Program) (ra : ir.annotations.Annotations) (rl : plan.reports.Limits)
    (sh : plan.Shared) (P : Program) (A : Annotations) (L : Limits) (spot : plan.reports.Spot)
    (s : Spot) (out : alloc.vec.Vec plan.reports.Report),
    PlanInputs rp ra P A → LimitsRep rl L →
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx →
    SealedRep sh.facts.sealed.val P A → SpotRep spot s → out.val.length ≤ 2 ^ 62 →
    (∃ b, plan.holds rp ra rl sh spot plan.reports.Rejection.Scope = .ok b ∧
      (b = true ↔ Spot.Holds P A L .scope s)) →
    ∃ out', plan.reasons.scope_reasons rp ra rl sh spot out = .ok out' ∧
      ∃ new : List plan.reports.Report, out'.val = out.val ++ new ∧
        (∀ r ∈ new, ∃ x ∈ Reports P A L, ReportRep r x ∧ x.kind = .scope ∧ x.spot = s) ∧
        (∀ x ∈ Reports P A L, x.kind = .scope → x.spot = s → ∃ r ∈ new, ReportRep r x) ∧
        new.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x)

end Lemma.Link
