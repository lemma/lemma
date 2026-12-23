module
public import Proofs.ExecutionRow
public import Proofs.Steps.ListsCQuant

/-! A list body needs the selected thunk and its frame. An index can
supply an instance value and a ready thunk before the frame write.
The next read uses the resulting host, including on a memo hit. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h dst out : heap.Heap} {nodes : List ir.program.Node}
    {value k t i e : Usize} {x : Value} {ts : List Thunk}
    {p q : outcome.Place} {Φ : Frame}

theorem Collector.selected_frame
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (slack : h.cells.val.length + 4 ≤ Usize.max)
    (frame : FrameRep nodes h p.frame.val Φ)
    (hx : ValueRep nodes h value.val x) (hts : x.asList? = some ts) (hk : k.val < ts.length)
    (pick : cells.element h value k = ok (t,dst))
    (bound : reads.element_place dst p.expr p.frame t i e = ok (q,out)) :
    ∃ writes, Collection (h.cells.val.length + 2) 0 8 writes ∧ ∃ next,
      ((∃ mid, cells.try_element (cells.RowBuffer.Blanket host) h value k state =
          ok (.Ok t,dst,mid) ∧ steps_lists.MapBuffer.Blanket.bind host mid dst p t i =
          ok (.Ok q.frame,next,out)) ∧ q.expr = e ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap,
        (cells.try_element (cells.RowBuffer.Blanket host) h value k state =
          ok (.Err reason,partialHeap,next) ∨
          ∃ mid, cells.try_element (cells.RowBuffer.Blanket host) h value k state =
            ok (.Ok t,dst,mid) ∧ steps_lists.MapBuffer.Blanket.bind host mid dst p t i =
            ok (.Err reason,next,partialHeap)) ∧
        HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  have elem := element_spec h value k x ts valid (by omega) hx hts hk
  rw [pick,spec_ok] at elem
  obtain ⟨added,_⟩ := elem
  dsimp only at added
  have selected := added.2.2.1
  have frm := heapExtends_frame added.1 frame
  obtain ⟨_,charge,mid,⟨call,active,pass⟩ | ⟨reason,partialHeap,call,ext,wf,stop⟩⟩ :=
    b.element (bound := h.cells.val.length + 2) (length := 0) width here paid valid
      (by omega) (by omega) hx hts hk pick
  case inr => exact ⟨_,charge,mid,.inr ⟨reason,partialHeap,.inl call,ext,wf,stop⟩⟩
  unfold reads.element_place at bound
  obtain ⟨⟨idx,h₂⟩,extended,eq⟩ := (bind_eq_ok ..).mp bound
  cases ok_injective eq
  obtain ⟨inst,owner,instanceAt,ownerAt,_⟩ := frame_instance_owner (frame := p.frame)
    (I := Φ.instance) (bl := Φ.bound) (ol := Φ.owner) (heap := dst) (nodes := nodes)
      (by cases Φ; exact frm)
  simp only [cells.frame_extend,cells.frame_parts,instanceAt,ownerAt,uncurry,bind_ok] at extended
  obtain ⟨_,second,s2,⟨bindRun,active2,pass2⟩ | ⟨reason,bindRun,stop⟩⟩ :=
    b.single (bound := h.cells.val.length + 2) (length := 0) width active pass (by trivial)
      (by omega) (by omega) extended
  · refine ⟨_,.append charge second,s2,.inl ⟨⟨mid,call,?_⟩,rfl,
      by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩⟩
    simp [steps_lists.MapBuffer.Blanket.bind,cells.frame_parts,instanceAt,ownerAt,
      heap.Heap.try_extended,bindRun,uncurry]
  · refine ⟨_,.append charge second,s2,.inr ⟨reason,dst,.inr ⟨mid,call,?_⟩,
      added.1,added.2.1,by rwa [← List.append_assoc]⟩⟩
    simp [steps_lists.MapBuffer.Blanket.bind,cells.frame_parts,instanceAt,ownerAt,
      heap.Heap.try_extended,bindRun,uncurry]

theorem Collector.body_place
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (slack : h.cells.val.length + 4 ≤ Usize.max)
    (frame : FrameRep nodes h p.frame.val Φ)
    (hx : ValueRep nodes h value.val x) (hts : x.asList? = some ts) (hk : k.val < ts.length)
    (pick : cells.element h value k = ok (t,dst))
    (inc : k + 1#usize = ok i)
    (bound : reads.element_place dst p.expr p.frame t i e = ok (q,out)) :
    ∃ writes, Collection (h.cells.val.length + 2) 0 8 writes ∧ ∃ next,
      (steps_lists.body_place (steps_lists.MapBuffer.Blanket host) h p value k e state =
        ok (.Ok (q,i),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.body_place (steps_lists.MapBuffer.Blanket host)
        h p value k e state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨xs,charge,next,result⟩ :=
    b.selected_frame width here paid valid slack frame hx hts hk pick bound
  refine ⟨xs,charge,next,?_⟩
  rcases result with ⟨⟨mid,call,bindRun⟩,eq,active,granted⟩ | ⟨reason,partialHeap,failed,rest⟩
  · refine .inl ⟨?_,active,granted⟩
    subst e
    simp [steps_lists.body_place,call,uncurry,inc,core.result.Result.Insts.CoreOpsTry.branch,bindRun]
  · refine .inr ⟨reason,partialHeap,?_,rest⟩
    rcases failed with call | ⟨mid,call,bindRun⟩
    · simp [steps_lists.body_place,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · simp [steps_lists.body_place,call,uncurry,inc,core.result.Result.Insts.CoreOpsTry.branch,
        bindRun,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Ir.Execution
