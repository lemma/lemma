module
public import Proofs.ExecutionBodyPlace

/-! Advancing over a body in the memo leaves the heap unchanged.
On suspension, a partial row may remain in the heap. The checked
scan and the direct scan agree from every starting cursor. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {header stride cell word : Usize} {h : heap.Heap} {nodes : List ir.program.Node}
    {list : steps_lists.ListAt} {body : steps_lists.Body} {x : Value} {ts : List Thunk}
    {p : outcome.Place} {Φ : Frame} {op ce : Expr} {memo : outcome.Memo} {es : List Entry}

theorem Collector.body_scan {state : M} {prior : List Event}
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : ListRoom h) (program : WfExprs nodes)
    (stored : MemoReads nodes h memo es)
    (frame : FrameRep nodes h p.frame.val Φ) (oper : ExprRep nodes p.expr.val op)
    (code : ExprRep nodes body.expr.val ce)
    (hx : ValueRep nodes h list.v.val x) (hts : x.asList? = some ts) (len : list.n.val = ts.length)
    (absorb : Option Bool) (k : Usize) :
    ∃ r dst,
      steps_lists.body_stop_loop directMap h memo p list () body absorb k =
        ok (.Ok r,dst,()) ∧
      (∀ stop, r = .Ok stop → dst = h ∧ stop.val ≤ list.n.val ∧ (absorb = none → stop = list.n)) ∧
      ∃ writes, Collection (h.cells.val.length + 2) 0 8 writes ∧ ∃ next,
      (steps_lists.body_stop_loop (steps_lists.MapBuffer.Blanket host)
        h memo p list state body absorb k = ok (.Ok r,dst,next) ∧
          live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.body_stop_loop (steps_lists.MapBuffer.Blanket host)
        h memo p list state body absorb k = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  by_cases done : k ≥ list.n
  · refine ⟨.Ok list.n,h,?_,by intro stop eq; cases eq; exact ⟨rfl,le_rfl,fun _ => rfl⟩,
      [],.empty,state,.inl ⟨?_,by simpa using here,by simpa using paid⟩⟩
    all_goals
      unfold steps_lists.body_stop_loop
      apply lc_loop_done
      simp [steps_lists.body_stop_loop.body,done]
  have lt : k.val < ts.length := by scalar_tac
  obtain ⟨t,h₁,i,q,h₂,pick,inc,hi,bound,added,rep,stored₂,same⟩ :=
    lb_elem_place h memo es p list.v k body.expr Φ op ce x ts stored valid program room frame
      oper code hx hts (room.asList_len hx hts) lt
  have row := direct_body (p := p) pick inc bound
  obtain ⟨result,read,meaning⟩ := spec_imp_exists (s1_get_spec added.2.1 program stored₂ rep)
  obtain ⟨_,cost,mid,actual⟩ := b.body_place width here paid valid (by have := room.slack; omega) frame hx hts lt pick inc bound
  cases result with
  | none =>
    refine ⟨.Err (q,k),h₂,?_,(by simp),_,cost,mid,?_⟩
    · unfold steps_lists.body_stop_loop
      apply lc_loop_done
      simp [steps_lists.body_stop_loop.body,done,row,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,read]
    rcases actual with ⟨call,active,pass⟩ | ⟨reason,partialHeap,call,ext,wf,stop⟩
    · refine .inl ⟨?_,active,pass⟩
      unfold steps_lists.body_stop_loop
      apply lc_loop_done
      simp [steps_lists.body_stop_loop.body,done,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,read]
    · refine .inr ⟨reason,partialHeap,?_,ext,wf,stop⟩
      unfold steps_lists.body_stop_loop
      apply lc_loop_done
      simp [steps_lists.body_stop_loop.body,done,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | some value =>
    cases hit : Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ with
    | none => rw [hit] at meaning; exact meaning.elim
    | some o =>
    rw [hit] at meaning
    obtain ⟨_,eqHeap,_⟩ := same (by rw [hit]; simp)
    subst h₂
    by_cases stop : absorb.any o.IsBool = true
    · obtain ⟨flag,rfl⟩ : ∃ flag, absorb = some flag := by
        cases absorb with
        | none => cases stop
        | some b => exact ⟨b,rfl⟩
      have decision := s1_is_bool _ meaning flag
      simp only [Option.any] at stop
      refine ⟨.Ok i,h,?_,by intro last eq; cases eq; exact ⟨rfl,by omega,by simp⟩,
        _,cost,mid,?_⟩
      · unfold steps_lists.body_stop_loop
        apply lc_loop_done
        simp [steps_lists.body_stop_loop.body,done,row,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,read,decision,stop]
      rcases actual with ⟨call,active,pass⟩ | ⟨reason,partialHeap,call,ext,wf,denied⟩
      · refine .inl ⟨?_,active,pass⟩
        unfold steps_lists.body_stop_loop
        apply lc_loop_done
        simp [steps_lists.body_stop_loop.body,done,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,read,decision,stop]
      · refine .inr ⟨reason,partialHeap,?_,ext,wf,denied⟩
        unfold steps_lists.body_stop_loop
        apply lc_loop_done
        simp [steps_lists.body_stop_loop.body,done,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    have advance : steps_lists.body_stop_loop directMap h memo p list () body absorb k =
        steps_lists.body_stop_loop directMap h memo p list () body absorb i := by
      unfold steps_lists.body_stop_loop
      apply lc_loop_cont
      cases absorb with
      | none =>
        simp [steps_lists.body_stop_loop.body,done,row,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,read]
      | some flag =>
        simp only [Option.any] at stop
        simp [steps_lists.body_stop_loop.body,done,row,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,read,s1_is_bool _ meaning flag,stop]
    rcases actual with ⟨call,active,pass⟩ | ⟨reason,partialHeap,call,ext,wf,denied⟩
    · obtain ⟨r,dst,direct,shape,_,cost',next,rest⟩ := b.body_scan width active pass valid
        room program stored frame oper code hx hts len absorb i
      have later : steps_lists.body_stop_loop (steps_lists.MapBuffer.Blanket host)
          h memo p list state body absorb k =
          steps_lists.body_stop_loop (steps_lists.MapBuffer.Blanket host)
            h memo p list mid body absorb i := by
        unfold steps_lists.body_stop_loop
        apply lc_loop_cont
        cases absorb with
        | none =>
          simp [steps_lists.body_stop_loop.body,done,call,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch,read]
        | some flag =>
          simp only [Option.any] at stop
          simp [steps_lists.body_stop_loop.body,done,call,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch,read,s1_is_bool _ meaning flag,stop]
      refine ⟨r,dst,advance.trans direct,shape,_,.append cost cost',next,?_⟩
      rw [later,← List.append_assoc]
      exact rest
    · obtain ⟨r,dst,direct,shape,_⟩ := b.body_scan width here paid valid
        room program stored frame oper code hx hts len absorb i
      refine ⟨r,dst,advance.trans direct,shape,_,cost,mid,
        .inr ⟨reason,partialHeap,?_,ext,wf,denied⟩⟩
      unfold steps_lists.body_stop_loop
      apply lc_loop_done
      simp [steps_lists.body_stop_loop.body,done,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
termination_by list.n.val - k.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
