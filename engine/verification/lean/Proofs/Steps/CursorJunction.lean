module
public import Proofs.Steps.CursorElemsRule
public import Proofs.Steps.ListsCQuant

/-! Quantifier cursor replay on the shared row scan. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Cursor

open Lemma.Ir Lemma.Link.Lists

theorem quantifier_cursor {ctx : eval.context.Ctx} {heap0 heap1 heap : eval.heap.Heap} {c : Ctx}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (place : eval.outcome.Place) (body : eval.steps_lists.Body) (absorbing : Bool)
    (Φ : Frame) (op le e : Expr) (q : eval.outcome.Place) (k : Usize)
    (hE0 : StepEnv ctx heap0 c memo0 es0) (hE : StepEnv ctx heap c memo es)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (hl : ExprRep ctx.program.exprs.nodes.val body.l.val le)
    (he : ExprRep ctx.program.exprs.nodes.val body.expr.val e)
    (hrun : eval.steps_lists.step_quantifier heap0 memo0 place body absorbing 0#usize =
      ok (.Need q k, heap1))
    (hext : HeapExtends heap1 heap) (hpre : memo0.entries.val <+: memo.entries.val) :
    eval.steps_lists.step_quantifier heap memo place body absorbing k =
      eval.steps_lists.step_quantifier heap memo place body absorbing 0#usize := by
  unfold eval.steps_lists.step_quantifier eval.steps_lists.try_step_quantifier at hrun ⊢
  obtain ⟨⟨answer,finalHeap,state⟩,run,eq⟩ := Lemma.Link.s1_bind_ok_inv hrun
  cases answer with
  | Err => simp [uncurry] at eq
  | Ok answer =>
  cases ok_injective eq
  obtain ⟨⟨result,h,u⟩,read,done⟩ := Lemma.Link.s1_bind_ok_inv run
  cases result with
  | Err =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at done
  | Ok bodies =>
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at done
  cases bodies with
  | Return step =>
    cases ok_injective done
    rw [bodies_cursor place body (some absorbing) Φ op le e q k hE0 hE hΦ hop hl he read hext hpre]
  | Ready ts rs os =>
    simp only [plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsQuantifierBuffer.decide] at done
    obtain ⟨⟨_,_,_⟩,decideAnswer,done⟩ := Lemma.Link.s1_bind_ok_inv done
    obtain ⟨⟨_,_⟩,_,eq⟩ := Lemma.Link.s1_bind_ok_inv decideAnswer
    cases ok_injective eq
    simp [uncurry] at done

end Lemma.Link.Cursor
