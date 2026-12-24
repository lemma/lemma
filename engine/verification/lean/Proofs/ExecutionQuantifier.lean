module
public import Proofs.ExecutionBodies

/-! Checked execution of any and all. A miss returns before the
prefix vectors are created. A completed prefix can reuse the ordinary
read loop because the memo contains every row frame in that prefix. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {limit : Nat} {es : List Entry} {memo : outcome.Memo} {place : outcome.Place}
    {a b : Usize} {Φ : Frame} {le be : Expr} {step : outcome.Stepped}

theorem StrictHost.quantifier {op : Expr} {absorb : Bool} {cursor : Usize} (c : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (program : WfExprs nodes) (stored : MemoReads nodes h memo es)
    (frame : FrameRep nodes h place.frame.val Φ) (src : ExprRep nodes a.val le)
    (code : ExprRep nodes b.val be) (oper : ExprRep nodes place.expr.val op)
    (room : HeapStepRoom h) (small : CellsSmall h)
    (sizes : ∀ q o, Memo.ofEntries es q = some o → o.listLen ≤ limit)
    (ordinary : steps_lists.step_quantifier h memo place {l := a,expr := b} absorb cursor = ok (step,out)) :
    ∃ writes, BodyWrites h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.try_step_quantifier (steps_lists.QuantifierBuffer.Blanket host)
        h memo place {l := a,expr := b} absorb cursor state =
        ok (.Ok step,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.try_step_quantifier (steps_lists.QuantifierBuffer.Blanket host)
        h memo place {l := a,expr := b} absorb cursor state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.step_quantifier steps_lists.try_step_quantifier at ordinary
  unfold steps_lists.try_step_quantifier
  obtain ⟨⟨res,retHeap,finalHost⟩,directRun,ordinary⟩ := (bind_eq_ok ..).mp ordinary
  cases res with
  | Err => simp [uncurry] at ordinary
  | Ok answer =>
  cases ok_injective ordinary
  obtain ⟨⟨rows,mid,u⟩,readAll,rest⟩ := (bind_eq_ok ..).mp directRun
  cases rows with
  | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
  | Ok rows =>
  obtain ⟨_,charge,next,call⟩ := c.bodies (absorb := some absorb)
    width here paid valid program stored frame src code oper room small sizes readAll
  rcases call with ⟨run,active,pass,post⟩ | ⟨reason,partialHeap,run,ext,wf,denied⟩
  case inr =>
    refine ⟨_,charge,next,.inr ⟨reason,partialHeap,?_,ext,wf,denied⟩⟩
    simp [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at rest ⊢
  cases rows with
  | Return step =>
    cases ok_injective rest
    exact ⟨_,charge,next,.inl ⟨rfl,active,pass⟩⟩
  | Ready thunks reads os =>
    obtain ⟨same,_,⟨xs,reps,_⟩,_⟩ := post
    subst mid
    obtain ⟨⟨info,restHost,restHeap⟩,applyDecision,done⟩ := (bind_eq_ok ..).mp rest
    obtain ⟨⟨decisionValue,finalHeap⟩,decideAnswer,eq⟩ := (bind_eq_ok ..).mp applyDecision
    cases ok_injective eq
    simp only [uncurry,bind_ok] at done
    cases ok_injective done
    have space := ListRoom.of_stepRoom room small
    obtain ⟨_,decision,last,outcome⟩ := c.toJunctionHost.result width active pass valid
      (by have := space.slack; omega) (by simpa only [deref_val] using reps) decideAnswer 0
    refine ⟨_,.append charge (.result decision),last,?_⟩
    rw [← List.append_assoc]
    rcases outcome with ⟨decide,paid4⟩ | ⟨reason,decide,denied⟩
    · exact .inl ⟨by simp [steps_lists.QuantifierBuffer.Blanket.decide,decide,uncurry],paid4⟩
    · exact .inr ⟨reason,h,by simp [steps_lists.QuantifierBuffer.Blanket.decide,decide,uncurry,
        core.convert.FromSame.from,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        heapExtends_refl _,valid,denied⟩

end Lemma.Ir.Execution
