module
public import Proofs.ExecutionFoldBody

/-! Every completed row consumes the next position. A refusal at a
later position includes the earlier operand reads and calculations. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap}
    {ctx : context.Ctx} {f : Usize} {op : ir.syntax.Op} {vs : Slice Usize} {c : Ctx} {Φ : Frame}
    {made : Option primitives.Operand} {i acc stride : Usize} {answer : outcome.Outcome}

private theorem first_turn (trace : FoldTrace ctx h f op acc vs made i (some answer,out)) :
    FoldState ctx.program.exprs.nodes.val h op acc vs made i ∧
    ∃ move, foldIteration directFold ctx h f op acc vs () made i = ok move ∧
    match move with
    | .done ret => ret = (.Ok (some answer),out,())
    | .cont t => FoldTrace ctx h f op acc vs t.2.1 t.2.2 (some answer,out) := by
  cases trace with
  | stop step cost => exact ⟨cost,_,step,rfl⟩
  | more step cost tail => exact ⟨cost,_,step,tail⟩

abbrev runFold (host : storage.Storage M) (ctx : context.Ctx) (h : heap.Heap) (f : Usize)
    (op : ir.syntax.Op) (acc : Usize) (vs : Slice Usize) :=
  lists.try_fold_out_loop (lists.FoldBuffer.Blanket host)
    ctx.program ctx.annotations ctx.tables ctx.request h f op acc vs

private theorem terminal_turn {next : M} {r : FoldReply M}
    (call : foldIteration (lists.FoldBuffer.Blanket host) ctx h f op acc vs next made i =
      ok (.done r)) : runFold host ctx h f op acc vs next made i = ok r := by
  unfold runFold lists.try_fold_out_loop
  rw [loop.eq_1]
  unfold foldIteration at call
  simp [call]

private theorem next_turn {next : M} {j : Usize} {a : primitives.Operand}
    (call : foldIteration (lists.FoldBuffer.Blanket host) ctx h f op acc vs state made i =
      ok (.cont (next,some a,j))) :
    runFold host ctx h f op acc vs state made i = runFold host ctx h f op acc vs next (some a) j := by
  unfold runFold lists.try_fold_out_loop
  rw [loop.eq_1]
  unfold foldIteration at call
  simp [call]

theorem StrictHost.fold_loop (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ) (room : h.cells.val.length + 5 ≤ Usize.max)
    (terms : FreshHost (Usize × I64) host m live stride) (kind : FoldOperator op)
    (trace : FoldTrace ctx h f op acc vs made i (some answer,out)) :
    ∃ writes, FoldCost stride.val h.cells.val.length (vs.val.length - i.val) writes ∧ ∃ next,
      (runFold host ctx h f op acc vs state made i =
        ok (.Ok (some answer),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, runFold host ctx h f op acc vs state made i =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  generalize hn : vs.val.length - i.val = n
  induction n using Nat.strong_induction_on generalizing state prior made i with
  | ind n ih =>
  obtain ⟨stage,move,ordinary,rest⟩ := first_turn trace
  by_cases more : i < vs.len
  case neg =>
    rw [fold_exhausted ctx f more] at ordinary
    obtain ⟨r,finish,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    change r = (.Ok (some answer),out,()) at rest
    subst r
    obtain ⟨_,bill,next,call⟩ := b.finish_fold width here paid env wf frame room kind stage finish
    refine ⟨_,.last bill,next,?_⟩
    rcases call with ⟨okCall,pass⟩ | ⟨reason,partialHeap,fail,ext,wf',stop⟩
    · exact .inl ⟨terminal_turn (by rw [fold_exhausted ctx f more,okCall,bind_ok]),pass⟩
    · exact .inr ⟨reason,partialHeap,terminal_turn (by rw [fold_exhausted ctx f more,fail,bind_ok]),
        ext,wf',stop⟩
  have within : i.val < vs.val.length := by scalar_tac
  have get := slice_index_ok (v := vs) (u := i) (x := vs.val[i.val]) (List.getElem?_eq_getElem within)
  obtain ⟨ap,defined,failed,events,charge,compute⟩ := stage.ready kind within
  have direct := fold_direct compute
  have billed := charge stride.val
  obtain ⟨t,⟨call,alive,pass⟩ | ⟨reason,denied,size,bad⟩⟩ := compute
    (prior := prior) (state := state) (CopyTrace.checked_fresh b.magnitudes.fresh width)
    (CopyTrace.checked_fresh terms width) ⟨here,paid⟩
  case inr =>
    simp only [← fold_host] at denied
    have bill : FoldCost stride.val h.cells.val.length n (events stride.val) := by
      have positive : 0 < n := by omega
      have bill := FoldCost.prepend billed (FoldCost.last (count := n - 1)
        (bound := h.cells.val.length) FoldExit.empty)
      rwa [List.append_nil, Nat.sub_add_cancel positive] at bill
    refine ⟨_,bill,t,.inr ⟨reason,h,terminal_turn (fold_denied ctx f more get denied),
      heapExtends_refl _,wf.2.2.1,?_⟩⟩
    rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨size,fail⟩
  simp only [← fold_host] at call
  cases ap with
  | Undefined => contradiction
  | Done a =>
    rw [fold_continues ctx f more get direct] at ordinary
    obtain ⟨j,inc,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    have successor : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
    have fewer : vs.val.length - j.val + 1 = n := by omega
    obtain ⟨_,bill,next,ret⟩ := ih (vs.val.length - j.val) (by omega) alive pass
      (made := some a) (i := j) rest rfl
    have nextCall := fold_continues ctx f more get call
    rw [inc,bind_ok] at nextCall
    rw [← fewer]
    refine ⟨_,.prepend billed bill,next,?_⟩
    rw [next_turn nextCall,← List.append_assoc]
    exact ret
  | Fault cause =>
    cases failed cause rfl
    rw [fold_failed ctx f direct_limit more get direct] at ordinary
    obtain ⟨r,finish,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    change r = (.Ok (some answer),out,()) at rest
    subst r
    obtain ⟨_,bill,next,ret⟩ := b.finish_fold width alive pass env wf frame room kind stage finish
    have last := fold_failed ctx f (host_limit host) more get call
    have count : n - 1 + 1 = n := by omega
    refine ⟨_,count ▸ FoldCost.prepend billed (FoldCost.last (count := n - 1) bill),next,?_⟩
    rw [← List.append_assoc]
    rcases ret with ⟨okCall,passed⟩ | ⟨reason,partialHeap,fail,ext,wf',stop⟩
    · exact .inl ⟨terminal_turn (by rw [last,okCall,bind_ok]),passed⟩
    · exact .inr ⟨reason,partialHeap,terminal_turn (by rw [last,fail,bind_ok]),ext,wf',stop⟩

end Lemma.Ir.Execution
