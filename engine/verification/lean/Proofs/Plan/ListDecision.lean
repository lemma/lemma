module
public import Proofs.Plan.ListFallback
public import Proofs.Plan.Decisions

/-! Admission uses the list check only after the program passes planning. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Link

namespace Lemma.Proofs

theorem list_admission {d : PlanData} {P : Program} {A : Annotations}
    (rep : PlanRep d P A) (hp : P.Representable)
    (ha : Annotations.Representable P A)
    (accepted : plan.plan d.program d.annotations = ok (.Ok ())) :
    ∃ r, plan.input_lists.missing_list_fallback d.program d.annotations = ok r ∧
      (r = none ↔ ListsNeverMissing P A) ∧
      ∀ i l, r = some (i,l) → MissingAt P i.val (P.InputMember A i.val) l.val := by
  obtain ⟨r,call,post⟩ := planRefines d P A rep hp ha
  rw [accepted] at call
  obtain rfl := Result.ok_injective call
  have typed := post.1.toAccepted
  have inputs : PlanInputs d.program d.annotations P A :=
    ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,hp,ha⟩
  obtain ⟨decision,run,okAt⟩ := spec_imp_exists (RoomUnit.missing_list_fallback_spec
    inputs.budget typed.hshaped typed.hscope typed.htyped)
  have iff := RoomUnit.missing_list_fallback_iff inputs.budget typed.hshaped typed.hscope typed.htyped
  rw [run,ok.injEq] at iff
  refine ⟨decision,run,iff,?_⟩
  rintro i l rfl
  exact okAt

end Lemma.Proofs
