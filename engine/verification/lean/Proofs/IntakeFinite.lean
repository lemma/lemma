module
public import Proofs.Encode.IntakeTop
public import Proofs.StructuralAnswers

/-! The validation flag returned by the extracted intake loop characterizes
finite valid requests independently of the final comparison with the row budget. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem finite_intake_loop {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (shape : Shaped c.prog c.ann) (scope : Scoped c.prog c.ann) :
    ∃ b total, eval.intake.intake_loop ctx.program ctx.annotations ctx.tables
      ctx.request.values ctx.request.entries ctx.request.first heap ctx.request.entries
      true 0#u128 0#usize = ok (heap,b,total) ∧ (b = true ↔ c.FiniteIntake) ∧
      (b = true → ∀ rows, c.Intake rows ↔ total.val ≤ rows) := by
  obtain ⟨hprog,_,hreq⟩ := hrep
  obtain ⟨hwp,_,hwh,_,hwt⟩ := hwf
  have hca : CtxAgree ctx c.prog c.ann :=
    ⟨hprog,hwt,shape,scope.1,partsBelow_of_wf hwp.1⟩
  obtain ⟨⟨w,b,total⟩,call,same,good,bad⟩ := spec_imp_exists
    (intake_loop_spec ctx.program ctx.annotations ctx.tables ctx.request.values
      ctx.request.entries ctx.request.first heap hwh hca hreq)
  change w = heap at same
  subst w
  refine ⟨b,total,call,?_,?_⟩
  · rw [finiteIntake_iff]
    constructor
    · intro yes
      obtain ⟨all,sum⟩ := good yes
      exact ⟨total.val,(intake_iff (P := c.prog) (A := c.ann) hwh hreq total.val).mp
        ⟨all,le_of_eq sum.symm⟩⟩
    · rintro ⟨n,h⟩
      have all := ((intake_iff (P := c.prog) (A := c.ann) hwh hreq n).mpr h).1
      exact Bool.eq_true_of_not_eq_false (fun no => bad no all)
  · intro yes rows
    obtain ⟨all,sum⟩ := good yes
    exact (intake_iff (P := c.prog) (A := c.ann) hwh hreq rows).symm.trans
      ⟨fun h => sum.le.trans h.2,fun le => ⟨all,sum.ge.trans le⟩⟩

end Lemma.Link.Encode
