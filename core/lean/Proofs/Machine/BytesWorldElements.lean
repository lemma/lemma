module
public import Proofs.Machine.BytesStoreRun

/-! The two nested World loops return the heap of the last element.
The inner history keeps both keyed writes, including duplicate hits. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.query.world

namespace Lemma.Machine.GlobalBytes

abbrev AddState := eval.heap.Heap × Elems × Usize
abbrev AddEnd := eval.heap.Heap × Elems

def AddedElements (h : eval.heap.Heap) (v : Usize) (el : Elems) (q : AddEnd) :=
  ∃ len n, eval.cells.list_len h v = ok len ∧ core.option.Option.unwrap_or len 0#usize = n ∧
    History (fun (x,a,k) => add_elements_loop.body v n x a k)
      (fun z r => match r with
        | .done y => y = (z.1,z.2.1)
        | .cont y => ∃ t, ElementWrites z.1 v z.2.2 t y.1)
      (h,el,0#usize) q

theorem addedElements {h v el q} (call : add_elements h v el = ok q) :
    StoreRun h q.1 (AddedElements h v el q) := by
  unfold add_elements at call
  obtain ⟨len,read,call⟩ := (bind_eq_ok ..).mp call
  simp only [lift,bind_ok] at call
  unfold AddedElements
  refine StoreRun.map ?_ (fun hist => ⟨len,_,read,rfl,hist⟩)
  refine StoreRun.iterate (fun z : AddState => z.1) Prod.fst call ?_
  rintro ⟨x,a,k⟩ r body
  dsimp only [add_elements_loop.body] at body
  split at body
  · obtain ⟨⟨t,y⟩,elt,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨flag,s⟩,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact (elementWrites elt).map fun paid => ⟨t,paid⟩
  cases Result.ok_injective body
  exact .same rfl

def AddedLists (h : eval.heap.Heap) (el : Elems) (ls : alloc.vec.Vec Usize) (q : AddEnd) :=
  History (fun (x,a,k) => add_list_elements_loop.body ls x a k)
    (fun z r => match r with
      | .done y => y = (z.1,z.2.1)
      | .cont y => ∃ v, ls.val[z.2.2.val]? = some v ∧ AddedElements z.1 v z.2.1 (y.1,y.2.1))
    (h,el,0#usize) q

theorem addedLists {h el ls q} (call : add_list_elements_loop h el ls 0#usize = ok q) :
    StoreRun h q.1 (AddedLists h el ls q) := by
  unfold AddedLists
  refine StoreRun.iterate (fun z : AddState => z.1) Prod.fst call ?_
  rintro ⟨x,a,k⟩ r body
  dsimp only [add_list_elements_loop.body] at body
  split at body
  · obtain ⟨v,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨y,b⟩,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact (addedElements add).map fun paid => ⟨v,QueryCanon.vec_index_eq_ok get,paid⟩
  cases Result.ok_injective body
  exact .same rfl

end Lemma.Machine.GlobalBytes
