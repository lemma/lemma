module
public import Proofs.FiniteRequest
public import Proofs.EvidenceOfPlan

@[expose] public section

namespace Lemma.Ir

/-- Conditions for descending through the reads of a single finite request.
The fallback policy on lists is independent of the order of reads. -/
structure StructuralSetup (c : Ctx) (A : Annotations) : Prop where
  shaped : Shaped c.prog A
  scope : Scoped c.prog A
  ranked : RankedProgram c.prog A
  typed : WellTyped c.prog A
  ann : c.ann = A
  intake : c.FiniteIntake

theorem Setup.structural {c : Ctx} {A : Annotations} {L : Limits}
    (h : Setup c A L) : StructuralSetup c A := by
  have P := h.planned.haccepted
  exact ⟨P.hshaped,P.hscope,P.hranked,P.htyped,h.ann,finiteIntake_iff.mpr ⟨_,h.intake⟩⟩

theorem StructuralSetup.agrees {c : Ctx} {A : Annotations} (h : StructuralSetup c A) :
    c.evidence.Agrees c.prog A := by
  unfold Ctx.evidence
  rw [h.ann]
  exact Evidence.ofPlan_agrees h.shaped h.scope

end Lemma.Ir
