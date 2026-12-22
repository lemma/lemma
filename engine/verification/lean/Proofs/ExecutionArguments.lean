module
public import Proofs.ExecutionList
public import Proofs.Apply.Cells

/-! An argument keeps the label and the pending thunk in the caller’s frame.
The binders on the application path are visited without temporary storage. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists Apply Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h first out : heap.Heap} {nodes : List ir.program.Node}
    {es : Slice ir.program.Argument} {xs : List (Nat × Expr)} {i f : Usize} {Φ : Frame}
    {ts final : alloc.vec.Vec heap.Arg}

theorem collect_positions {h : heap.Heap} {f p last : Usize} {Φ : Frame} {k : Key}
    {state : M} {prior : List Event} {bound length : Nat}
    (b : Collector heap.Arg host m live heap.Heap.args cell word header stride 16)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hI : GvInternAt nodes) (valid : WfHeap nodes h)
    (frame : FrameRep nodes h f.val Φ) (path : PathRep h p.val k)
    (space : bound + 2 ≤ Usize.max) (le : h.cells.val.length + Φ.positions.length ≤ bound)
    (ordinary : steps.apply_positions_loop directApplication f h p () = ok (.Ok last,out,())) :
    ∃ writes, Collection bound length 16 writes ∧ ∃ next,
      (steps.apply_positions_loop (steps.ApplicationBuffer.Blanket host) f h p state =
        ok (.Ok last,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.apply_positions_loop (steps.ApplicationBuffer.Blanket host)
        f h p state = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  unfold steps.apply_positions_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  cases frame with
  | root hc _ _ =>
    simp only [steps.apply_positions_loop.body,given_index_cell h f _ hc,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | @cons _ _ parent _ a I bl ol t n e hc _ _ _ hn _ hp =>
    simp only [Frame.positions,Frame.bound,List.length_map,List.length_cons] at le
    have smaller : parent.val < f.val := valid.2.1 _ _ hc parent.val (by simp [cellParts])
    obtain ⟨⟨q,dst⟩,push,grew,repr⟩ := spec_imp_exists
      (path_push_grew hI valid (by omega) path (s := .Position a.position)
        (g := .position n) (by simpa [SegRep] using hn))
    simp only [steps.apply_positions_loop.body,given_index_cell h f _ hc,bind_ok,
      plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.extend,push,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
      b.single (d := .PathPush p (.Position a.position)) (bound := bound) (length := length)
        width here paid trivial (by omega) (by omega) push
    · have nextFrame := heapExtends_frame grew.1 hp
      obtain ⟨later,cost,next,ok⟩ := collect_positions (length := length)
        b width active pass hI grew.2.1 nextFrame repr space (by
          simp only [Frame.positions,Frame.bound,List.length_map]
          have := grew.2.2.1; dsimp only at this
          omega) ordinary
      refine ⟨_,.append charge cost,next,?_⟩
      rw [← List.append_assoc]
      simp only [steps.apply_positions_loop.body,given_index_cell h f _ hc,bind_ok,
        steps.ApplicationBuffer.Blanket.extend,
        heap.Heap.try_path_push,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      rcases ok with success | ⟨reason,partialHeap,run,ext,wf,denied⟩
      · exact .inl success
      · exact .inr ⟨reason,partialHeap,run,heapExtends_trans grew.1 ext,wf,denied⟩
    · refine ⟨writes,charge,mid,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
      simp [steps.apply_positions_loop.body,given_index_cell h f _ hc,
        steps.ApplicationBuffer.Blanket.extend,heap.Heap.try_path_push,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
termination_by f.val
decreasing_by assumption

theorem collect_arguments {state : M} {prior : List Event} {i : Usize} {ts : alloc.vec.Vec heap.Arg}
    {h : heap.Heap} (b : Collector heap.Arg host m live heap.Heap.args cell word header stride 16)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (prog : WfExprs nodes) (frame : FrameRep nodes first f.val Φ)
    (elements : ArgsRep nodes es.val xs)
    (space : first.cells.val.length + es.val.length + 2 ≤ Usize.max)
    (grew : Grew nodes first h i.val) (len : ts.val.length = i.val)
    (ordinary : steps.application_args_loop directApplication h f es ts () i = ok (.Ok final,out,())) :
    ∃ writes, Collection (first.cells.val.length + es.val.length) es.val.length 16 writes ∧ ∃ next,
      (steps.application_args_loop (steps.ApplicationBuffer.Blanket host) h f es ts state i =
        ok (.Ok final,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.application_args_loop (steps.ApplicationBuffer.Blanket host) h f es ts state i =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends first partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps.application_args_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [steps.application_args_loop.body] at ordinary
  simp only [steps.application_args_loop.body]
  by_cases done : i ≥ es.len
  · simp only [done,ite_true,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  simp only [done,ite_false] at ordinary ⊢
  have lt : i.val < es.val.length := by scalar_tac
  have sizes : es.val.length = xs.length := (argsRep_forall₂ elements).length_eq
  have lx : i.val < xs.length := lt.trans_eq sizes
  have expr : ExprRep nodes es.val[i.val].expr.val xs[i.val].2 :=
    ((List.forall₂_iff_get.mp (argsRep_forall₂ elements)).2 i.val lt lx).2
  have room : h.cells.val.length + 2 ≤ Usize.max := by have := grew.2.2.1; omega
  obtain ⟨⟨id,dst⟩,pending,added,_⟩ := spec_imp_exists (thunk_pending_spec h es.val[i.val].expr f
    xs[i.val].2 Φ grew.2.1 prog room expr (heapExtends_frame grew.1 frame))
  have pick := typ_slice_index es i _ (List.getElem?_eq_getElem lt)
  simp only [pick,bind_ok,directApplication,plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.pending,pending,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  obtain ⟨r,body,rest⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨row,push,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
  cases ok_injective body
  have hj : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
  obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    b.thunk (length := es.val.length) (bound := first.cells.val.length + es.val.length)
      width here paid room (by have := grew.2.2.1; omega) pending
  · have length : row.val.length = j.val := by simp [Replay.vec_push_ok_val push,hj,len]
    have more : Grew nodes first dst j.val := by rw [hj]; exact grew.trans added
    obtain ⟨later,cost,next,ok⟩ :=
      collect_arguments b width active pass prog frame elements space more length rest
    refine ⟨_,.append charge cost,next,?_⟩
    rw [← List.append_assoc]
    simpa only [steps.application_args_loop,steps.application_args_loop.body,steps.ApplicationBuffer.Blanket,steps.ListBuffer.Blanket,steps.ListBuffer.Blanket.pending,call,pick,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,uncurry,push,inc] using ok
  · refine ⟨writes,charge,mid,.inr ⟨reason,h,?_,grew.1,grew.2.1,stop⟩⟩
    simp [steps.ListBuffer.Blanket.pending,call,pick,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
termination_by es.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
