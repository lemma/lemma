module
public import Proofs.Reasons.TypingBase
public import Proofs.Plan.ReportsShared
public import Proofs.Plan.PremisesRequest

/-! What the reasons of the typing read of `Shared`: the occurrences of every definition and the facts of the applications (`all_applications_bind`, `request_makes`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The shared data of the checks stand for the Lean data. -/
structure TypingShared (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (sh : plan.Shared) : Prop where
  occs : List.Forall₂
    (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2)) sh.occs.val P.definitions.zipIdx
  facts : PremFactsOk rp ra P A sh.facts

/-- `Shared::new` ends, and its result stands for the Lean data. -/
theorem typing_shared_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations)
    (hin : PlanInputs rp ra P A) (sh : plan.Shared)
    (hsh : plan.Shared.new rp ra = .ok sh) : TypingShared rp ra P A sh := by
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5⟩ := PremFacts_lean Produce.applications_proof hin
  have hFO : PremFactsOk rp ra P A F := ⟨hF1, hF2, hF3, hF4, hF5⟩
  obtain ⟨sh', hr, hFe, hocr⟩ := shared_occs rp ra P A hin hin.budget
    Produce.definitionOccurrences_proof F hF
  rw [hsh] at hr
  obtain rfl := Result.ok_injective hr
  subst hFe
  exact ⟨occsRep_zipIdx hocr, hFO⟩

end Lemma.Link
