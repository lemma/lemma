module
public import Proofs.ExecutionThunks

/-! The temporary vector, every pending thunk, and the final permanent
range all use the same host state and allocation history. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h out : heap.Heap} {nodes : List ir.program.Node} {p : outcome.Place}
    {es : Slice Usize} {xs : List Expr} {Φ : Frame} {result : outcome.Stepped}

theorem Collector.complete {T : Type} {region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T)}
    {size length bound : Nat}
    (b : Collector T host m live region cell word header stride size)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {ops : heap.Payload T} {count id : Usize} {d : heap.Draft}
    (room : h.cells.val.length + 2 ≤ Usize.max) (le : h.cells.val.length ≤ bound)
    (few : (region h).val.length ≤ h.cells.val.length) (len : count.val = length)
    (law : PayloadLaw ops region d count (region h)) (ordinary : h.intern d = ok (id,out)) :
    ∃ writes, Collection bound length size writes ∧ ∃ next,
      (h.try_payload ops host d count state = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_payload ops host d count state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨g,cap,a,t,chunks,physical⟩ := b.payload law here paid room
  exact ⟨_,.finish (d := d) (cap := cap) (a := a) (b := t) (g := g)
    b.cellSize b.wordSize b.headerSize b.itemSize le few len,
    payload_same law width here paid (by omega) ordinary chunks physical⟩

theorem list_step (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (prog : WfExprs nodes) (frame : FrameRep nodes h p.frame.val Φ)
    (elements : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) xs)
    (space : h.cells.val.length + es.val.length + 2 ≤ Usize.max)
    (size : es.val.length ≤ stepRoom)
    (ordinary : steps.step_list h p es = ok (result,out)) :
    ∃ writes, Collection (h.cells.val.length + es.val.length) es.val.length 8 writes ∧ ∃ next,
      (steps.try_step_list (steps.ListBuffer.Blanket host) h p es state =
        ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.try_step_list (steps.ListBuffer.Blanket host) h p es state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨start,⟨beginList,alive,paid'⟩ | ⟨reason,beginList,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.fresh width ⟨here,paid⟩ es.len
  all_goals change plan.premises.TableBuffer.Blanket.fresh Usize host state es.len = _ at beginList
  case inr =>
    refine ⟨_,.start b.itemSize,start,.inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
    · simp [steps.try_step_list,beginList,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [Slice.len_val] at denied
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  obtain ⟨_,loopRun,dst,thunks,rfl,grew,rep⟩ :=
    spec_imp_exists (step_list_loop_spec h p es xs Φ prog (by omega) frame elements h
      (alloc.vec.Vec.new Usize) 0#usize (by simp) ((Grew.refl valid).mono (by simp)) (by simp [ids]))
  rw [Slice.len_val] at alive paid'
  obtain ⟨written,cost,mid,⟨checked,live',pass'⟩ | ⟨reason,partialHeap,checked,extended,wf,stop⟩⟩ :=
    collect_thunks b width alive paid' prog frame elements space (Grew.refl valid) rfl loopRun
  case inr =>
    refine ⟨_,.append (.start b.itemSize) cost,mid,
      .inr ⟨reason,partialHeap,?_,extended,wf,by rwa [← List.append_assoc]⟩⟩
    simp [steps.try_step_list,beginList,steps.list_thunks,checked,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have len : thunks.val.length = es.val.length := by
    have := rep.length_eq
    have eq := elements.length_eq
    simp only [ids,List.length_map] at this eq
    exact this.trans eq.symm
  have room : dst.cells.val.length + 2 ≤ Usize.max := by have := grew.2.2.1; omega
  obtain ⟨⟨id,heap⟩,value,_⟩ := spec_imp_exists
    (value_list_spec dst thunks _ grew.2.1 room (by omega) rep)
  unfold cells.value_list at value
  simp only [steps.step_list,steps.try_step_list,steps.list_thunks,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer,
    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer,
    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.list,loopRun,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry,value] at ordinary
  cases ok_injective ordinary
  obtain ⟨last,bill,next,run⟩ :=
    b.complete width live' pass' room grew.2.2.1 grew.2.1.inv.few.1
      (length := es.val.length) (by simp [deref_val,len]) (list_payload thunks.deref) value
  refine ⟨_,.append (.append (.start b.itemSize) cost) bill,next,?_⟩
  rw [← List.append_assoc,← List.append_assoc]
  rcases run with ⟨finish,pass⟩ | ⟨reason,finish,stop⟩
  · exact .inl ⟨by
      simp [steps.try_step_list,beginList,steps.list_thunks,checked,steps.ListBuffer.Blanket.list,
        heap.Heap.try_list,finish,uncurry,core.result.Result.Insts.CoreOpsTry.branch],pass⟩
  · exact .inr ⟨reason,dst,by
      simp [steps.try_step_list,beginList,steps.list_thunks,checked,steps.ListBuffer.Blanket.list,
        heap.Heap.try_list,finish,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],grew.1,grew.2.1,stop⟩

end Lemma.Ir.Execution
