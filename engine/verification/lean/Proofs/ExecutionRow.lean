module
public import Proofs.ExecutionList
public import Proofs.Steps.ListsAAppend

/-! Selection borrows a thunk from a list. A keyed row first interns an
instance value and then a ready thunk. A refusal of the second write can
leave the value interned, with the original heap still readable. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h first out : heap.Heap} {nodes : List ir.program.Node}
    {value k id : Usize} {x : Value} {ts : List Thunk}

theorem Collector.element {length bound : Nat}
    (b : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 < Usize.max)
    (le : h.cells.val.length + 1 ≤ bound)
    (hx : ValueRep nodes h value.val x) (hts : x.asList? = some ts) (hk : k.val < ts.length)
    (ordinary : cells.element h value k = ok (id,out)) :
    ∃ writes, Collection bound length 8 writes ∧ ∃ next,
      (cells.try_element (cells.RowBuffer.Blanket host) h value k state =
        ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, cells.try_element (cells.RowBuffer.Blanket host) h value k state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  have direct := direct_element ordinary
  unfold cells.try_element at direct ⊢
  cases hx <;> simp [Value.asList?] at hts
  case list span items good reps found =>
    subst ts
    have count := reps.length_eq
    rw [spanIds_length good] at count
    have lt : k < span.len := by show k.val < span.len.val; omega
    have slice := (ids_of_eq_ok_iff h span _).mpr ⟨good,spanSlice_val _ _⟩
    have inside : k.val < (spanOf h.ids.val span).length := by rw [spanOf_length good]; omega
    have pick := HeapSpec.slice_index_ok (v := spanSlice h.ids.val span) (u := k)
      (x := (spanOf h.ids.val span)[k.val])
      (by rw [spanSlice_val]; exact List.getElem?_eq_getElem inside)
    simp only [given_index_cell h value _ found,bind_ok,massert,lt,ite_true,slice,pick] at direct ⊢
    cases ok_injective direct
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  case keyed span vs rows good keys reps found =>
    subst ts
    have count := rowsRep_length _ rows reps
    have inside : k.val < (spanOf h.rows.val span).length := by
      rw [List.length_map] at hk
      omega
    have lt : k < span.len := by show k.val < span.len.val; rwa [← spanOf_length good]
    have slice := (rows_of_eq_ok_iff h span _).mpr ⟨good,spanSlice_val _ _⟩
    have pick := HeapSpec.slice_index_ok (v := spanSlice h.rows.val span) (u := k)
      (x := (spanOf h.rows.val span)[k.val])
      (by rw [spanSlice_val]; exact List.getElem?_eq_getElem inside)
    simp only [given_index_cell h value _ found,bind_ok,massert,lt,ite_true,slice,pick] at direct ⊢
    generalize rowAt : (spanOf h.rows.val span)[k.val] = row at direct ⊢
    obtain ⟨I,_,_,inst⟩ := rowsRep_get _ rows reps k.val row
      (by rw [← rowAt]; exact List.getElem?_eq_getElem inside)
    obtain ⟨⟨v,dst⟩,make,grew,rep⟩ := spec_imp_exists
      (value_inst_spec h row.instance I valid (by omega) inst)
    have size : dst.cells.val.length ≤ h.cells.val.length + 1 := grew.2.2.1
    obtain ⟨⟨t,last⟩,ready,_,_⟩ := spec_imp_exists
      (thunk_ready_spec dst v (.inst I) grew.2.1 (by omega) rep)
    simp only [
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsRowBuffer.table_element,
      make,ready,bind_ok,uncurry] at direct
    cases ok_injective direct
    obtain ⟨_,first,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
      b.single (d := .Inst row.instance) (length := length) (bound := bound)
        width here paid trivial (by omega) (by omega) make
    case inr =>
      refine ⟨_,first,mid,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
      simp [cells.RowBuffer.Blanket.table_element,heap.Heap.try_inst,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨_,second,next,result⟩ := b.single (d := .Ready v) (length := length) (bound := bound)
      width active pass trivial (by omega) (by omega) ready
    refine ⟨_,.append first second,next,?_⟩
    rw [← List.append_assoc]
    simp only [cells.RowBuffer.Blanket.table_element,heap.Heap.try_inst,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok,heap.Heap.try_ready]
    rcases result with ⟨run,l,p⟩ | ⟨reason,run,stop⟩
    · exact .inl ⟨by simp [run,uncurry],l,p⟩
    · exact .inr ⟨reason,dst,by simp [run,uncurry],grew.1,grew.2.1,stop⟩

end Lemma.Ir.Execution
