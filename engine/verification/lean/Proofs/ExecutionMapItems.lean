module
public import Proofs.ExecutionRow

public import Proofs.Steps.ListsStepMap

/-! Each successful row keeps its own one-based position and creates a
lazy body in the enclosing frame. An unfinished row can leave the table
element, frame or thunk in the heap. Earlier IDs remain valid. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h first out : heap.Heap} {nodes : List ir.program.Node}
    {value k id : Usize} {x : Value} {ts : List Thunk}

theorem Collector.map_items {state : M} {prior : List Event} {h : heap.Heap}
    {length bound : Nat} {n i : Usize} {items final : alloc.vec.Vec Usize}
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {place : outcome.Place} {body : Usize} {Φ : Frame} {op be : Expr}
    (valid : WfExprs nodes) (frame : FrameRep nodes first place.frame.val Φ)
    (oper : ExprRep nodes place.expr.val op) (code : ExprRep nodes body.val be)
    (hx : ValueRep nodes first value.val x) (hts : x.asList? = some ts) (len : n.val = ts.length)
    (space : bound + 2 < Usize.max) (le : first.cells.val.length + 4 * ts.length ≤ bound)
    (grew : Grew nodes first h (4 * i.val))
    (ordinary : steps_lists.map_items_loop directMap h place body value n items () i = ok (.Ok final,out,())) :
    ∃ writes, Collection bound length 8 writes ∧ ∃ next,
      (steps_lists.map_items_loop (steps_lists.MapBuffer.Blanket host) h place body value n items state i =
        ok (.Ok final,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.map_items_loop (steps_lists.MapBuffer.Blanket host)
        h place body value n items state i = ok (.Err reason,partialHeap,next) ∧
        HeapExtends first partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.map_items_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [steps_lists.map_items_loop.body] at ordinary
  simp only [steps_lists.map_items_loop.body]
  by_cases done : i ≥ n
  · simp only [done,ite_true,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  simp only [done,ite_false] at ordinary ⊢
  have lt : i.val < ts.length := by scalar_tac
  have old := grew.2.2.1
  have room : h.cells.val.length + 2 < Usize.max := by omega
  have operand := heapExtends_value grew.1 hx
  obtain ⟨⟨id,dst⟩,pick,added,th⟩ :=
    spec_imp_exists (element_spec h value i x ts grew.2.1 room operand hts lt)
  dsimp only at added th
  obtain ⟨j,inc,plus⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using plus
  have frm := heapExtends_frame (heapExtends_trans grew.1 added.1) frame
  have selected := added.2.2.1
  obtain ⟨⟨f,h2⟩,extended,g2,rep⟩ := spec_imp_exists (frame_extend_spec dst
    place.frame place.expr id j Φ op ts[i.val] (i.val + 1) added.2.1 valid
    (by omega) frm oper th (hj ▸ WordRep.of_val j))
  dsimp only at g2 rep
  have bound2 := g2.2.2.1
  obtain ⟨⟨t,h3⟩,pending,g3,rep3⟩ := spec_imp_exists (thunk_pending_spec h2 body f be
    (Φ.extend op ts[i.val] (i.val + 1)) g2.2.1 valid (by omega) code rep)
  dsimp only at g3
  simp only [direct_element pick,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    inc,plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer.bind,extended,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.pending,pending] at ordinary
  obtain ⟨r,bodyRun,rest⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨row,push,bodyRun⟩ := (bind_eq_ok ..).mp bodyRun
  cases ok_injective bodyRun
  obtain ⟨_,charge,mid,⟨call,active,pass⟩ | ⟨reason,partialHeap,call,ext,wf,stop⟩⟩ :=
    b.element (bound := bound) (length := length) width here paid grew.2.1 room
      (by omega) operand hts lt pick
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,partialHeap,?_,heapExtends_trans grew.1 ext,wf,stop⟩⟩
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨inst,owner,instanceAt,ownerAt,_⟩ := frame_instance_owner (frame := place.frame)
    (I := Φ.instance) (bl := Φ.bound) (ol := Φ.owner) (heap := dst) (nodes := nodes)
      (by cases Φ; exact frm)
  simp only [cells.frame_extend,cells.frame_parts,instanceAt,ownerAt,uncurry,bind_ok] at extended
  obtain ⟨_,second,s2,⟨bindRun,active2,pass2⟩ | ⟨reason,bindRun,stop⟩⟩ :=
    b.single (bound := bound) (length := length) width active pass (by trivial)
      (by omega) (by omega) extended
  all_goals simp only [call,uncurry,bind_ok,inc,core.result.Result.Insts.CoreOpsTry.branch,
    steps_lists.MapBuffer.Blanket.bind,cells.frame_parts,instanceAt,ownerAt,
    heap.Heap.try_extended,bindRun]
  case inr =>
    refine ⟨_,.append charge second,s2,
      .inr ⟨reason,dst,?_,heapExtends_trans grew.1 added.1,added.2.1,by rwa [← List.append_assoc]⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨_,third,s3,⟨make,active3,pass3⟩ | ⟨reason,make,stop⟩⟩ :=
    b.thunk (bound := bound) (length := length) width active2 pass2 (by omega) (by omega) pending
  all_goals simp only [steps.ListBuffer.Blanket.pending,make,uncurry,bind_ok]
  case inr =>
    refine ⟨_,.append (.append charge second) third,s3,.inr ⟨reason,h2,?_,
      heapExtends_trans (heapExtends_trans grew.1 added.1) g2.1,g2.2.1,
      by rwa [← List.append_assoc,← List.append_assoc]⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have more : Grew nodes first h3 (4 * j.val) :=
    (grew.trans (added.trans (g2.trans g3))).mono (by omega)
  obtain ⟨_,cost,next,ok⟩ := b.map_items (length := length) width active3 pass3
    valid frame oper code hx hts len space le more rest
  refine ⟨_,.append (.append (.append charge second) third) cost,next,?_⟩
  rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
  simpa only [steps_lists.map_items_loop,steps_lists.map_items_loop.body,call,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,uncurry,push,inc,steps.ListBuffer.Blanket.pending,
    steps_lists.MapBuffer.Blanket.bind,cells.frame_parts,instanceAt,ownerAt,
    heap.Heap.try_extended,bindRun,make] using ok
termination_by n.val - i.val
decreasing_by omega

end Lemma.Ir.Execution
