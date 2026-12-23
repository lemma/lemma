module
public import Proofs.Query.BodyBatch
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

theorem checked_body_finish {look : Look} {loc : outcome.Place} {lI : Usize}
    {val : query.table.Rep} {more : MorePlaces}
    (host : storage.Storage M)
    (P : RepsAt w A look h seen R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val h loc ⟨Φ,x⟩)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l) (hX : ListBody x l e)
    (hval : RepRep look.ctx.program.exprs.nodes.val h val (R ⟨Φ,l⟩).rep)
    (hρl : (⟨Φ,l⟩ : Place) ∈ seen)
    (hnt : ¬ Late.MayBePresent w ⟨Φ,l⟩) (hch : ¬ w.Changes ⟨Φ,l⟩)
    (hpu : ∀ o o', Late.MayOut w ⟨Φ,l⟩ o → Late.MayOut w ⟨Φ,l⟩ o' → o = o')
    (init : BatchReady look.ctx.program.exprs.nodes.val w h ⟨Φ,l⟩ g)
    (hc : h.cells.val.length ≤ heapRoom)
    (here : live state prior) (paid : Passed m prior)
    (row : ∀ id v ts Ag any,
      ListAt w A ⟨look.ctx,look,loc,{loc with expr := lI}⟩ h seen R Φ x l id v ts →
      GatheredRep look.ctx.program.exprs.nodes.val h g Ag [] any →
      Exact (Clo (Union (fun _ => False) (NoneOut w ⟨Φ,l⟩))) Ag → Ag.size = 0 →
      lists.over_list (steps_lists.FindBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ id g more state ⦃ BodyEnded m live prior
        (fun r => Lemma.Size.directOver h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ id g more = ok r ∧
          OverPost look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ []
          (Union (fun _ => False) (NoneOut w ⟨Φ,l⟩)) more r) ⦄)
    {answer : Result OperatorAnswer}
    (error : ∀ vs reason dst out acc, val.lists = ok vs →
      Lemma.Size.directBatch h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ vs g more =
        ok (.Err reason,dst,acc,out) → answer = ok (.Err reason,dst,out))
    (success : ∀ vs dst out acc a, val.lists = ok vs →
      Lemma.Size.directBatch h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ vs g more =
        ok (.Ok (),dst,acc,out) → acc.into_result = ok a → answer = ok (.Ok a,dst,out)) :
    (do
      let vs ← val.lists
      let (r,dst,g1,out,next) ← lists.over_lists (steps_lists.FindBuffer.Blanket host) (SearchBuffer.Blanket host)
          (SearchStep.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
          (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
          h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ vs g more state
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← g1.into_result
        ok (.Ok a,dst,out,next)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AResult (core.convert.FromSame query.table.Halt) residual
        ok (err,dst,out,next) : Result (OperatorReturn M)) ⦃ OperatorEnded m live prior
        (fun r => answer = ok r ∧ BodyPost look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ more r) ⦄ := by
  obtain ⟨vs,hv,_⟩ := spec_imp_exists (lists_of_spec hval)
  have reads : g.reads.val.length ≤ heapRoom := by
    obtain ⟨_,rs,_,rep,_,_,_,len,_⟩ := init
    have := rep.2.1.1.length_eq
    have big : 1 ≤ heapRoom := by
      have : 4294967295 ≤ Usize.max := by scalar_tac
      omega
    omega
  rw [hv,bind_ok]
  refine spec_bind (checked_body_batch host P Q hl hX hval hρl hnt hch hpu init hv hc reads
    here paid row) ?_
  rintro ⟨r,dst,g1,out,next⟩ result
  simp only [Std.uncurry_apply_pair]
  obtain ⟨xs,ax,⟨alive,grants,call,done⟩ | ⟨reason,no,stop,_⟩⟩ := result
  case inr =>
    change r = .Err (.Stop reason) at no
    subst r
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    exact OperatorEnded.refused ax paid stop
  change BatchPost _ _ _ _ _ _ _ (r,dst,g1,out) at done
  cases r with
  | Err err =>
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
    obtain ⟨kept,ask,_⟩ := done
    exact ⟨xs,ax,.inl ⟨alive,grants,error _ _ _ _ _ hv call,kept,(fun e he => by cases he; exact ask err rfl),fun res he => by cases he⟩⟩
  | Ok u =>
    cases u
    simp only [QueryWorld.branch_ok',bind_ok]
    obtain ⟨a,into,post⟩ := spec_imp_exists (batch_success done)
    rw [into,bind_ok,spec_ok]
    exact ⟨xs,ax,.inl ⟨alive,grants,success _ _ _ _ _ hv call into,post⟩⟩

end Lemma.Ir.Execution
