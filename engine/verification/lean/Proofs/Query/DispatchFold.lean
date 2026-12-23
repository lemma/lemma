module
public import Proofs.Query.DispatchHost
public import Proofs.Query.FoldOperandWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word place dense witness entry : Usize}

theorem map_operator {P Q : OperatorAnswer → Prop} {r : OperatorReturn M}
    (map : ∀ a, P a → Q a) (post : OperatorEnded m live prior P r) :
    OperatorEnded m live prior Q r := by
  obtain ⟨r,h,more,next⟩ := r
  obtain ⟨xs,ax,⟨alive,paid,done⟩ | stop⟩ := post
  · exact ⟨xs,ax,.inl ⟨alive,paid,map _ done⟩⟩
  · exact ⟨xs,ax,.inr stop⟩

theorem keep_pending {P : FoldAnswer → Prop} {Q : OperatorAnswer → Prop}
    {r : core.result.Result AResult query.table.Halt} {h : heap.Heap}
    {more : alloc.vec.Vec outcome.Place}
    (post : StepEnded m live prior P (r,h,state))
    (map : P (r,h) → Q (r,h,more)) : OperatorEnded m live prior Q (r,h,more,state) := by
  obtain ⟨xs,ax,⟨alive,paid,done⟩ | stop⟩ := post
  · exact ⟨xs,ax,.inl ⟨alive,paid,map done⟩⟩
  · exact ⟨xs,ax,.inr stop⟩

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {π : Place} {N W L C U : Nat}
    {more : alloc.vec.Vec outcome.Place}

open Lemma.Link.HeapSpec

set_option maxHeartbeats 1500000 in
theorem StepAt.dispatch_fold (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    (b : DispatchHost host m live word place dense witness entry π)
    (fresh : FreshHost outcome.Place host m live place)
    (slots : SlotsAt outcome.Place host m live place)
    (limits : SearchLimits w.ctx π m.bits word place dense witness h.cells.val.length 0 0 N L U)
    (here : live state prior) (paid : Passed m prior)
    (hie : is_element ctx h loc = ok false) {πs : List Place}
    (hfo : foldOperands w.ctx π = some πs) :
    hostDispatch host ctx h rr loc more state ⦃ OperatorEnded m live prior
      (fun r => abstract_step ctx h rr loc more = ok r ∧
        AStepPost ctx.program.exprs.nodes.val w A h gv π more r) ⦄ := by
  obtain ⟨_,hx⟩ := H.place.rep
  obtain ⟨n,hn⟩ := ExprRep.node hx
  unfold hostDispatch try_abstract_step
  rw [hie,bind_ok]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [s1_node_index ctx loc _ hn,bind_ok]
  obtain ⟨next,⟨ops,call,rep,plain,run⟩ | ⟨reason,no,stop⟩⟩ :=
    H.checked_fold_node hfo hn fresh limits b.merge slots b.choices b.strict b.entries
      b.width here paid b.physical b.retains
  case inr =>
    simp only [no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    exact keep_pending stop False.elim
  have hng : ∀ l fb, π.expr ≠ .given l fb := by
    intro l fb eq
    simp [foldOperands, eq] at hfo
  have finish : (do
      let (r,dst,last) ← try_strict_fold (SearchBuffer.Blanket host) (SearchStep.Blanket host)
        ctx h rr loc ⟨ops,foldViolate π.expr⟩ next
      ok (r,dst,more,last) : Result (OperatorReturn M)) ⦃ OperatorEnded m live prior
        (fun r => abstract_step ctx h rr loc more = ok r ∧
        AStepPost ctx.program.exprs.nodes.val w A h gv π more r) ⦄ := by
    refine spec_bind run ?_
    rintro ⟨r,dst,last⟩ post
    simp only [Std.uncurry_apply_pair,spec_ok]
    refine keep_pending post fun done =>
      ⟨?_,astepPost_body hng (fold_answer H.reps H.place hfo rep more done.2)⟩
    have normal := done.1
    simp only [dispatch_eq,stepView,hie,Bool.false_eq_true,↓reduceIte,bind_ok,
      s1_node_index ctx loc _ hn,plain,Std.uncurry_apply_pair,plan.types.copied]
    obtain ⟨Φ,x⟩ := π
    cases hx <;> (rename (_[_]? = some _) => found; rw [found] at hn; cases hn) <;>
      unfold directFold <;> erw [normal] <;> simp only [Std.uncurry_apply_pair,bind_ok]
  simp only [call,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok']
  obtain ⟨Φ,x⟩ := π
  cases hx <;> (rename (_[_]? = some _) => found; rw [found] at hn; cases hn) <;>
    simp only [bind_ok] <;> exact finish

end Lemma.Size
