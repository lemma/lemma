module
public import Proofs.ExecutionCollect
public import Proofs.Steps.ListsStepList
public import Proofs.Steps.Replay

/-! Every completed iteration appends one pending id. The checked
loop may retain the valid heap prefix at its first denied allocation. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h first out : heap.Heap} {nodes : List ir.program.Node}
    {es : Slice Usize} {xs : List Expr} {i f : Usize} {Φ : Frame}
    {ts final : alloc.vec.Vec Usize}

abbrev directList := plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer

theorem Collector.single {T : Type} {region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T)}
    {size length bound : Nat}
    (b : Collector T host m live region cell word header stride size)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {d : heap.Draft} {id : Usize}
    (bare : BareDraft h d)
     (room : h.cells.val.length + 2 ≤ Usize.max)
    (le : h.cells.val.length ≤ bound)
    (ordinary : h.intern d = ok (id,out)) :
    ∃ writes, Collection bound length size writes ∧ ∃ next,
      (h.try_bare host d state = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_bare host d state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨g,cap,physical⟩ := b.bare d here paid room
  have observed := physical.cells
  have slots := physical.slots
  simp only [List.append_nil] at observed slots
  refine ⟨_,.bare (d := d) (g := g) (cap := cap) b.cellSize b.wordSize le,?_⟩
  exact bare_same (g := g) (cell := cell) (word := word) (capacity := cap)
    (d := d) width here paid bare ordinary slots
    (fun miss => observed miss state here)

/-- The nonrecursive storage decision for one element. Thunks contain
just the expression index and the current frame. -/
theorem Collector.thunk {T : Type} {region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T)}
    {size length bound : Nat}
    (b : Collector T host m live region cell word header stride size)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {e id : Usize} (room : h.cells.val.length + 2 ≤ Usize.max)
    (le : h.cells.val.length ≤ bound)
    (ordinary : cells.thunk_pending h e f = ok (id,out)) :
    ∃ writes, Collection bound length size writes ∧ ∃ next,
      (h.try_pending host e f state = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_pending host e f state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  exact b.single (d := .Pending e f) width here paid trivial room le ordinary

theorem collect_thunks {state : M} {prior : List Event} {i : Usize} {ts : alloc.vec.Vec Usize}
    {h : heap.Heap} (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (prog : WfExprs nodes) (frame : FrameRep nodes first f.val Φ)
    (elements : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) xs)
    (space : first.cells.val.length + es.val.length + 2 ≤ Usize.max)
    (grew : Grew nodes first h i.val) (len : ts.val.length = i.val)
    (ordinary : steps.list_thunks_loop directList h f es ts () i = ok (.Ok final,out,())) :
    ∃ writes, Collection (first.cells.val.length + es.val.length) es.val.length 8 writes ∧ ∃ next,
      (steps.list_thunks_loop (steps.ListBuffer.Blanket host) h f es ts state i =
        ok (.Ok final,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.list_thunks_loop (steps.ListBuffer.Blanket host) h f es ts state i =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends first partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps.list_thunks_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [steps.list_thunks_loop.body] at ordinary
  simp only [steps.list_thunks_loop.body]
  by_cases done : i ≥ es.len
  · simp only [done,ite_true,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  simp only [done,ite_false] at ordinary ⊢
  have lt : i.val < es.val.length := by scalar_tac
  have sizes : es.val.length = xs.length := by simpa using elements.length_eq
  have lx : i.val < xs.length := lt.trans_eq sizes
  have expr : ExprRep nodes es.val[i.val].val xs[i.val] := by
    simpa using (List.forall₂_iff_get.mp elements).2 i.val (by simpa using lt) lx
  have room : h.cells.val.length + 2 ≤ Usize.max := by have := grew.2.2.1; omega
  obtain ⟨⟨id,dst⟩,pending,added,_⟩ := spec_imp_exists (thunk_pending_spec h es.val[i.val] f
    xs[i.val] Φ grew.2.1 prog room expr (heapExtends_frame grew.1 frame))
  have pick := typ_slice_index es i _ (List.getElem?_eq_getElem lt)
  simp only [pick,bind_ok,directList,plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer,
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
      collect_thunks b width active pass prog frame elements space more length rest
    refine ⟨_,.append charge cost,next,?_⟩
    rw [← List.append_assoc]
    simpa only [steps.list_thunks_loop,steps.list_thunks_loop.body,steps.ListBuffer.Blanket.pending,call,pick,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,uncurry,push,inc] using ok
  · refine ⟨writes,charge,mid,.inr ⟨reason,h,?_,grew.1,grew.2.1,stop⟩⟩
    simp [steps.ListBuffer.Blanket.pending,call,pick,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
termination_by es.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
