module
public import Specification.Link.Objects
public import Proofs.Heap.Parts
public import Proofs.Steps.ListsWf
public import Proofs.Heap.Mono

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- Two cells of a well formed heap that stand for one object are one cell. -/
theorem objRep_inj (hw : WfHeap nodes heap) {i i' : Nat} {o : SObj} (h : ObjRep nodes heap i o)
    (h' : ObjRep nodes heap i' o) : i = i' := by
  have hi := (wfHeap_iff.mp hw).2.1
  cases o with
  | key k => exact hi.path _ _ _ h h'
  | val v => exact hi.value _ _ _ h h'
  | thunk t => exact hi.thunk _ _ _ h h'
  | inst I => exact hi.inst _ _ _ h h'
  | frame Φ => exact hi.frame _ _ _ h h'
  | subj s => exact hi.subject _ _ _ h h'
  | src s => exact hi.source _ _ _ h h'
  | srcs ss => exact hi.sources _ _ _ h h'

end Lemma.Link.RoomLedger

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Link.RoomLedger Lemma.Link.Lists

variable {nodes : List ir.program.Node} {h h' : eval.heap.Heap}

theorem objRep_mono (he : HeapExtends h h') {i : Nat} {o : SObj} (hr : ObjRep nodes h i o) :
    ObjRep nodes h' i o := by
  cases o with
  | key k => exact heapExtends_path he hr
  | val v => exact heapExtends_value he hr
  | thunk t => exact heapExtends_thunk he hr
  | inst I => exact heapExtends_instance he hr
  | frame Φ => exact heapExtends_frame he hr
  | subj s => exact heapExtends_subject he hr
  | src s => exact heapExtends_source he hr
  | srcs ss => exact heapExtends_sources he hr

/-- A cell that stands for an object is a cell of the heap. -/
theorem objRep_lt {heap : eval.heap.Heap} {i : Nat} {o : SObj} (h : ObjRep nodes heap i o) :
    i < heap.cells.val.length := by
  cases o with
  | key k => exact path_lt h
  | val v => exact value_lt h
  | thunk t => exact thunk_lt h
  | inst I => exact instance_lt h
  | frame Φ => exact frame_lt h
  | subj s => exact subject_lt h
  | src s => exact source_lt h
  | srcs ss =>
    obtain ⟨s, hs, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hs).1

/-- **The new cells of `heap'` over `heap`**: as many as a list of distinct objects that satisfy
`X`, each held by a cell of `heap'` and by none of `heap`. -/
def NewObjs (nodes : List ir.program.Node) (X : SObj → Prop) (heap heap' : eval.heap.Heap) : Prop :=
  ∃ os : List SObj, os.Nodup ∧ (∀ o ∈ os, X o) ∧ (∀ o ∈ os, ∃ i, ObjRep nodes heap' i o) ∧
    (∀ o ∈ os, ∀ i, ¬ ObjRep nodes heap i o) ∧
    heap'.cells.val.length = heap.cells.val.length + os.length

theorem newObjs_refl (X : SObj → Prop) (heap : eval.heap.Heap) : NewObjs nodes X heap heap :=
  ⟨[], List.nodup_nil, by simp, by simp, by simp, by simp⟩

/-- **Interning one object**: the heap is the same, or its one new cell, at the id given, stands
for the object, which no cell of the heap before stood for. -/
theorem newObjs_one {heap heap' : eval.heap.Heap} (hw' : WfHeap nodes heap')
    (he : HeapExtends heap heap') {id : Nat}
    (hcase : heap' = heap ∨
      ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id = heap.cells.val.length)
    {o : SObj} (ho : ObjRep nodes heap' id o) : NewObjs nodes (· = o) heap heap' := by
  rcases hcase with rfl | ⟨c, hc, rfl⟩
  · exact newObjs_refl _ _
  · refine ⟨[o], List.nodup_singleton o, by simp, by simp; exact ⟨_, ho⟩, ?_, by rw [hc]; simp⟩
    simp only [List.mem_singleton, forall_eq]
    intro i hi
    have h1 := objRep_lt hi
    have h2 := objRep_inj hw' (objRep_mono he hi) ho
    omega

end Lemma.Link.QueryWorld
