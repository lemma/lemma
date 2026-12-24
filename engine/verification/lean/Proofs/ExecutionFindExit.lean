module
public import Proofs.ExecutionFindReads

/-! A true predicate selects its existing thunk. An unmatched list
reserves the predicate reads before raising the final match cause. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists Cursor

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {es : List Entry} {memo : outcome.Memo} {place src : outcome.Place}
    {e v n k : Usize} {Φ : Frame} {op le ce : Expr} {step : outcome.Stepped}
    {x : Value} {ts : List Thunk} {limit : Nat} {stop : steps_lists.FindStop}

inductive FindExit (h : heap.Heap) (v n : Usize) : steps_lists.FindStop → Usize → Prop where
  | exhausted {k : Usize} : ¬ k < n → FindExit h v n .Nothing k
  | selected {k j t : Usize} : cells.element h v j = ok (t,h) → j + 1#usize = ok k →
      k.val ≤ n.val → FindExit h v n (.Found j) k
  | failed {k j : Usize} {o : outcome.Outcome} : j + 1#usize = ok k → k.val ≤ n.val → FindExit h v n (.NoValue j o) k

theorem StrictHost.no_match {o : outcome.Outcome} (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h place.frame.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (run : outcomes.raise ctx h place.frame (.Match (alloc.vec.Vec.new Usize)) = ok (o,out)) :
    ∃ writes, FindWrites h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.FindBuffer.Blanket.no_match host state ctx h place.frame = ok (.Ok o,next,out) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.FindBuffer.Blanket.no_match host state ctx h place.frame =
        ok (.Err reason,next,partialHeap) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨_,cost,next,checked⟩ := b.raise_single width here paid env wf frame (by omega)
    (.noMatch (xs := []) (vs := alloc.vec.Vec.new Usize) .nil le_rfl) run
  refine ⟨_,.matchFailure cost,next,?_⟩
  have empty : (alloc.vec.Vec.new Usize).deref = Array.to_slice (Std.Array.empty Usize) := by
    apply Slice.ext
    simp [deref_val,alloc.vec.Vec.new,Std.Array.empty]
  rw [empty] at checked
  rcases checked with ⟨call,active,pass⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
  · exact .inl ⟨by simp [steps_lists.FindBuffer.Blanket.no_match,lift,call,uncurry],active,pass⟩
  · exact .inr ⟨reason,partialHeap,by simp [steps_lists.FindBuffer.Blanket.no_match,lift,call,uncurry],
      ext,wf',stop⟩

theorem StrictHost.find_exit (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h) (room : ListRoom h)
    (stored : MemoReads ctx.program.exprs.nodes.val h memo es)
    (frame : FrameRep ctx.program.exprs.nodes.val h place.frame.val Φ)
    (oper : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (code : ExprRep ctx.program.exprs.nodes.val e.val ce)
    (source : PlaceRep ctx.program.exprs.nodes.val h src ⟨Φ,le⟩)
    (hx : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (hts : x.asList? = some ts) (len : n.val = ts.length)
    (small : ts.length ≤ limit) (exit : FindExit h v n stop k)
    (ordinary : steps_lists.try_step_find_loop directFind stop ctx.program ctx.annotations
        ctx.tables ctx.request h memo place.frame place.expr e () src v n k = ok (.Ok step,out,())) :
    ∃ writes, FindWrites h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.try_step_find_loop (steps_lists.FindBuffer.Blanket host) stop ctx.program
        ctx.annotations ctx.tables ctx.request h memo place.frame place.expr e state src v n k =
        ok (.Ok step,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.try_step_find_loop (steps_lists.FindBuffer.Blanket host)
        stop ctx.program ctx.annotations ctx.tables ctx.request h memo place.frame place.expr e state
        src v n k = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  have program := wf.1.1
  unfold steps_lists.try_step_find_loop at ordinary ⊢
  obtain ⟨r,hb,rest⟩ := cursor_loop_ok _ _ _ ordinary
  simp only [steps_lists.try_step_find_loop.body] at hb
  cases exit
  case exhausted done =>
    simp only [done,ite_false] at hb
    obtain ⟨⟨res,mid,u⟩,direct,hb⟩ := (bind_eq_ok ..).mp hb
    cases res with
    | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hb; subst r; simp at rest
    | Ok reads =>
    obtain ⟨same,_,cost,s₁,checked⟩ := b.find_reads (p := place) width here paid valid room
      program stored frame oper code source hx hts (by omega) small direct
    subst mid
    rcases checked with ⟨read,active,pass⟩ | ⟨reason,read,denied⟩
    case inr =>
      refine ⟨_,cost,s₁,.inr ⟨reason,h,?_,heapExtends_refl _,valid,denied⟩⟩
      apply lc_loop_done
      simp [steps_lists.try_step_find_loop.body,done,read,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsFindBuffer.no_match] at hb
    obtain ⟨_,raised,hb⟩ := (bind_eq_ok ..).mp hb
    obtain ⟨⟨o,h₂⟩,raise,eq⟩ := (bind_eq_ok ..).mp raised
    cases ok_injective eq
    simp only [uncurry,bind_ok] at hb
    cases ok_injective hb
    rcases rest with ⟨_,bad,_⟩ | eq
    · cases bad
    cases eq
    obtain ⟨_,cost',next,result⟩ := b.no_match (place := place) (limit := limit) width active
      pass env wf frame (by have := room.slack; omega) raise
    refine ⟨_,.append cost cost',next,?_⟩
    rw [← List.append_assoc]
    rcases result with ⟨call,passed⟩ | ⟨reason,partialHeap,call,ext,wf',denied⟩
    · refine .inl ⟨?_,passed⟩
      apply lc_loop_done
      simp [steps_lists.try_step_find_loop.body,done,read,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,call]
    · refine .inr ⟨reason,partialHeap,?_,ext,wf',denied⟩
      apply lc_loop_done
      simp [steps_lists.try_step_find_loop.body,done,read,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  case' failed inc bound =>
    simp only [inc,bind_ok] at hb
  case' selected pick inc bound =>
    simp only [pick,bind_ok,uncurry] at hb
    obtain ⟨thunk,read,hb⟩ := (bind_eq_ok ..).mp hb
    cases thunk
    case' Ok value => simp only [inc,bind_ok] at hb
    case' Err q =>
      obtain ⟨hit,get,hb⟩ := (bind_eq_ok ..).mp hb
      cases hit
      case none =>
        cases ok_injective hb
        rcases rest with ⟨_,bad,_⟩ | eq
        · cases bad
        cases eq
        refine ⟨[],.bodies .none,state,.inl ⟨?_,by simpa using here,by simpa using paid⟩⟩
        apply lc_loop_done
        simp [steps_lists.try_step_find_loop.body,pick,read,get,uncurry]
      case' some o => simp only [inc,bind_ok] at hb
  all_goals
    obtain ⟨⟨res,mid,u⟩,direct,hb⟩ := (bind_eq_ok ..).mp hb
    cases res with
    | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hb; subst r; simp at rest
    | Ok reads =>
      obtain ⟨same,_,cost,s₁,checked⟩ := b.find_reads (p := place) width here paid valid room
        program stored frame oper code source hx hts (by omega) small direct
      subst mid
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at hb
      cases ok_injective hb
      rcases rest with ⟨_,bad,_⟩ | eq
      · cases bad
      cases eq
      refine ⟨_,cost,s₁,?_⟩
      rcases checked with ⟨run,paid'⟩ | ⟨reason,run,denied⟩
      · refine .inl ⟨?_,paid'⟩
        apply lc_loop_done
        simp_all only [steps_lists.try_step_find_loop.body,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
      · refine .inr ⟨reason,h,?_,heapExtends_refl _,valid,denied⟩
        apply lc_loop_done
        simp_all only [steps_lists.try_step_find_loop.body,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp

end Lemma.Ir.Execution
