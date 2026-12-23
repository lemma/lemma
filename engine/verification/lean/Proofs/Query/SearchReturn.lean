module
public import Proofs.Query.SearchChecked
public import Proofs.Query.DirectDispatch
public import Proofs.Query.RustSearchRule
public import Proofs.Query.OperatorResult

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval QuerySearch QueryAStep Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}
variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {heap : eval.heap.Heap}
  {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
  {mode : eval.query.astep.Mode} {fixedR : List eval.outcome.Entry} {F : List Entry}

/-- A completed search supplies the ordinary step directly. A refused reservation
    exits with the history of the first denied request. -/
theorem checked_search_return (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hk : Searched π.expr) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hm : modeOf' mode = modeOf π.expr) (hps : SufficientAt w R π)
    (hpin : PinnedF w R (modeOf π.expr) F)
    (more : alloc.vec.Vec eval.outcome.Place)
    (paid : Passed m prior) (src : Slice outcome.Entry)
    (run : try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host)
      heap look place mode src more state ⦃ MatchedSearch m live prior P.loop look place more mode src ⦄) :
    (do
      let (r,dst,out,next) ← try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host)
        heap look place mode src more state
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue g =>
        let a ← g.into_result
        ok (.Ok a,dst,out,next)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AResult (core.convert.FromSame query.table.Halt) residual
        ok (err,dst,out,next) : Result (OperatorReturn M)) ⦃ OperatorEnded m live prior
          (fun r => QueryLists.searchAnswer look.ctx heap look.reps place more mode src = ok r ∧
            AStepPost look.ctx.program.exprs.nodes.val w A heap ps π more r) ⦄ := by
  refine spec_bind run ?_
  rintro ⟨r,dst,out,next⟩ result
  simp only [Std.uncurry_apply_pair]
  obtain ⟨xs,ax,⟨alive,grants,matchCall,_,post⟩ | ⟨reason,no,stop,_⟩⟩ := result
  case inr =>
    subst r
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    exact OperatorEnded.refused ax paid stop
  have finish := search_rule_spec_of_post P hk hnp hm hps hpin more
    (call := ok (r,dst,out)) ((spec_ok _).mpr post)
  simp only [bind_ok,Std.uncurry_apply_pair] at finish
  have plain : QueryLists.directSearch heap look place mode src more = ok (r,dst,out) := by
    unfold QueryLists.directSearch
    change try_search _ _ heap look place mode src more () = _ at matchCall
    rw [matchCall,bind_ok]
    rfl
  obtain ⟨ctx,rr⟩ := look
  cases r with
  | Err err =>
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok] at finish ⊢
    refine ⟨xs,ax,.inl ⟨alive,grants,?_,finish⟩⟩
    simp only [QueryLists.searchAnswer,plain,uncurry,bind_ok,QueryWorld.branch_err',
      QueryWorld.from_residual_err']
  | Ok g =>
    obtain ⟨answer,result,_⟩ := spec_imp_exists (gathered_into_result_spec g)
    simp only [QueryWorld.branch_ok',bind_ok,result,spec_ok] at finish ⊢
    refine ⟨xs,ax,.inl ⟨alive,grants,?_,finish⟩⟩
    simp only [QueryLists.searchAnswer,plain,uncurry,bind_ok,QueryWorld.branch_ok',result]

end Lemma.Ir.Execution
