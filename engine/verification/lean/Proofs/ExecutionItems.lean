module
public import Proofs.ExecutionRow

/-! Both operands extend the same temporary vector. Every selection
continues from the heap and allocation history of the previous row. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h first out : heap.Heap} {nodes : List ir.program.Node}
    {value k id : Usize} {x : Value} {ts : List Thunk}

theorem Collector.prefix_items {state : M} {prior : List Event} {h : heap.Heap}
    {length bound : Nat} {n i : Usize} {items final : alloc.vec.Vec Usize}
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hx : ValueRep nodes first value.val x) (hts : x.asList? = some ts) (len : n.val ≤ ts.length)
    (space : bound + 2 < Usize.max) (le : first.cells.val.length + 2 * n.val ≤ bound)
    (grew : Grew nodes first h (2 * i.val))
    (ordinary : lists.append_items_loop directRows h value n items () i = ok (.Ok final,out,())) :
    ∃ writes, Collection bound length 8 writes ∧ ∃ next,
      (lists.append_items_loop (cells.RowBuffer.Blanket host) h value n items state i =
        ok (.Ok final,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, lists.append_items_loop (cells.RowBuffer.Blanket host)
        h value n items state i = ok (.Err reason,partialHeap,next) ∧
        HeapExtends first partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold lists.append_items_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [lists.append_items_loop.body] at ordinary
  simp only [lists.append_items_loop.body]
  by_cases done : i ≥ n
  · simp only [done,ite_true,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  simp only [done,ite_false] at ordinary ⊢
  have within : i.val < n.val := by scalar_tac
  have lt : i.val < ts.length := by scalar_tac
  have old := grew.2.2.1
  have room : h.cells.val.length + 2 < Usize.max := by omega
  have operand := heapExtends_value grew.1 hx
  obtain ⟨⟨id,dst⟩,pick,added,_⟩ :=
    spec_imp_exists (element_spec h value i x ts grew.2.1 room operand hts lt)
  simp only [direct_element pick,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  obtain ⟨r,body,rest⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨row,push,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
  cases ok_injective body
  have hj : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
  obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,partialHeap,call,ext,wf,stop⟩⟩ :=
    b.element (bound := bound) (length := length) width here paid grew.2.1 room
      (by omega) operand hts lt pick
  · have more : Grew nodes first dst (2 * j.val) := (grew.trans added).mono (by omega)
    obtain ⟨_,cost,next,ok⟩ :=
      b.prefix_items (length := length) width active pass hx hts len space le more rest
    refine ⟨_,.append charge cost,next,?_⟩
    rw [← List.append_assoc]
    simpa only [lists.append_items_loop,lists.append_items_loop.body,call,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,uncurry,push,inc] using ok
  · refine ⟨_,charge,mid,.inr ⟨reason,partialHeap,?_,heapExtends_trans grew.1 ext,wf,stop⟩⟩
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
termination_by n.val - i.val
decreasing_by omega

theorem Collector.items {state : M} {prior : List Event} {h : heap.Heap}
    {length bound : Nat} {n i : Usize} {items final : alloc.vec.Vec Usize}
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hx : ValueRep nodes first value.val x) (hts : x.asList? = some ts) (len : n.val = ts.length)
    (space : bound + 2 < Usize.max) (le : first.cells.val.length + 2 * ts.length ≤ bound)
    (grew : Grew nodes first h (2 * i.val))
    (ordinary : lists.append_items_loop directRows h value n items () i = ok (.Ok final,out,())) :
    ∃ writes, Collection bound length 8 writes ∧ ∃ next,
      (lists.append_items_loop (cells.RowBuffer.Blanket host) h value n items state i =
        ok (.Ok final,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, lists.append_items_loop (cells.RowBuffer.Blanket host)
        h value n items state i = ok (.Err reason,partialHeap,next) ∧
        HeapExtends first partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  exact b.prefix_items width here paid hx hts len.le space (by rwa [len]) grew ordinary

end Lemma.Ir.Execution
