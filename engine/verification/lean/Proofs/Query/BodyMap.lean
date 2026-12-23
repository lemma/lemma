module
public import Proofs.Query.SearchChecked
public import Proofs.Query.RustLists1BodySpec
public import Proofs.Query.BodyPrefix

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride cell header thunk flag item : Usize}
    {bound : Nat} {h : heap.Heap} {w : Late.World} {A : Annotations} {a : lists.At}
    {R : Place → ARec} {seen rs : List Place} {Φ : Ir.Frame} {x l e : Expr} {vI eI : Usize}
    {v : Value} {ts : List Thunk} {g : Gathered} {Ag : ARep} {any : Bool}
    {T : Outcome → Prop}

open Lemma.Link.QueryDecide

variable {look : Look} {loc : outcome.Place} {more : MorePlaces}

/-- A map forwards the search result and its pending places without a second scan. -/
theorem checked_body_map (P : RepsAt w A look h seen R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val h loc ⟨Φ,.map l e⟩)
    (hρl : (⟨Φ,l⟩ : Place) ∈ seen)
    (hnt : ¬ Late.MayBePresent w ⟨Φ,l⟩) (hch : ¬ w.Changes ⟨Φ,l⟩)
    (paid : Passed m prior) (src : Slice outcome.Entry)
    (run : try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host)
      h look loc .Pass src more state ⦃ MatchedSearch m live prior
        (map_searchAt P Q).loop look loc more .Pass src ⦄)
    {answer : Result OperatorAnswer}
    (error : ∀ reason dst out, directSearch h look loc .Pass src more = ok (.Err reason,dst,out) →
      answer = ok (.Err reason,dst,out))
    (success : ∀ g dst out a, directSearch h look loc .Pass src more = ok (.Ok g,dst,out) →
      g.into_result = ok a → answer = ok (.Ok a,dst,out)) :
    (do
      let (r,dst,out,next) ← try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host)
        h look loc .Pass src more state
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue g =>
        let a ← g.into_result
        ok (.Ok a,dst,out,next)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AResult (core.convert.FromSame query.table.Halt) residual
        ok (err,dst,out,next) : Result (OperatorReturn M)) ⦃ OperatorEnded m live prior
          (fun r => answer = ok r ∧ BodyPost look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,.map l e⟩ more r) ⦄ := by
  refine spec_bind run ?_
  rintro ⟨r,dst,out,next⟩ result
  simp only [Std.uncurry_apply_pair]
  obtain ⟨xs,ax,⟨alive,grants,replay,_,post⟩ | ⟨reason,no,stop,_⟩⟩ := result
  case inr =>
    subst r
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    exact OperatorEnded.refused ax paid stop
  have call : directSearch h look loc .Pass src more = ok (r,dst,out) := by
    unfold directSearch
    change try_search _ _ h look loc .Pass src more () = _ at replay
    rw [replay,bind_ok]
    rfl
  have finish := map_batch P Q hρl hnt hch post
  cases r with
  | Err err =>
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    exact ⟨xs,ax,.inl ⟨alive,grants,error _ _ _ call,finish⟩⟩
  | Ok g =>
    simp only [QueryWorld.branch_ok',bind_ok]
    obtain ⟨a,into,post⟩ := spec_imp_exists (batch_success finish)
    rw [into,bind_ok,spec_ok]
    exact ⟨xs,ax,.inl ⟨alive,grants,success _ _ _ _ call into,post⟩⟩

end Lemma.Ir.Execution
