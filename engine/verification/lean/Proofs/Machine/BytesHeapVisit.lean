module
public import Proofs.Machine.BytesHeapIntern
public import Proofs.Machine.Bytes

/-! Concrete visits start within the planner's cell charge. Leave room
for the label and both passes over a supplied value in the local proof.
A strict violation can be charged directly from the kept source vector. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.heap Lemma.Bytes

namespace Lemma.Machine.GlobalBytes

abbrev visitCells : Nat := 2^61 / 96 + 1 + 2 * 2^32

theorem visitBytes {nodes h} (wf : WfHeap nodes h) (small : CellsSmall h)
    (len : h.cells.val.length ≤ visitCells + 3) : HeapBytes h := by
  unfold visitCells at len
  apply heapBytes_of_cells wf small
  unfold VecFits keyedIndexBytes isizeMax
  omega

def DraftCall (h : Heap) (d : Draft) (i : Usize) (hv : Heap) :=
  h.intern d = ok (i,hv) ∧
  ((h.find d = ok (some i) ∧ hv = h) ∨
    (h.find d = ok none ∧ hv.cells.val.length = h.cells.val.length+1 ∧ DraftFits d)) ∧
  InternPath h d i hv

theorem draftCall {h : Heap} {d i hv} (call : h.intern d = ok (i,hv))
    (room : StoreBytes hv) (shape : ShapeSpace d := by intro i t eq; cases eq) :
    DraftCall h d i hv := ⟨call,Replay.intern_ok_shape call,internPath call room shape⟩

theorem arrayAfter {α : Type} {v u : Chunks α} {width ns}
    (prev : ArrayBytes v width) (count : VecFits u.val.length chunkBytes)
    (step : ChunksStep v.val u.val ns) (item : width ≤ 40)
    (paid : ∀ n ∈ ns, VecFits n width) : ArrayBytes u width := by
  refine ⟨count,?_⟩
  intro w mem
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  rcases step i w get with old | short | ⟨n,occurs,le⟩
  · exact prev.2 w (List.mem_of_getElem? old)
  · exact (requestRoom (by omega) item).1
  · exact VecFits.mono (paid n occurs) le le_rfl

theorem violationStore {h hv : Heap} {v i nodes} (room : h.cells.val.length + 2 ≤ Usize.max)
    (wf : WfHeap nodes h) (small : CellsSmall h) (limit : h.cells.val.length ≤ visitCells)
    (ids : VecFits v.val.length idBytes) (call : h.intern (.Violation v) = ok (i,hv)) :
    StoreBytes hv := by
  unfold visitCells at limit
  have before := storePrefix (heapExtends_refl _) (visitBytes wf small (by unfold visitCells; omega))
  obtain ⟨r,eq,light,-,step⟩ := spec_imp_exists (intern_slots_spec h (.Violation v) wf.inv.index
    wf.inv.few room (by trivial))
  cases Result.ok_injective (eq.symm.trans call)
  rcases light.2.2.2.2.2.1 with same | ⟨c,added,-,view,-⟩
  · change hv = h at same
    exact same.symm ▸ before
  change hv.cells.val = _ at added
  rcases step with same | ⟨c',made,arrays⟩
  · change hv = h at same
    exact same.symm ▸ before
  change hv.cells.val = _ at made
  rw [added,List.append_cancel_left_eq,List.cons.injEq] at made
  cases made.1
  have read := (view_eq_ok_iff ..).mp view
  cases c <;> try exact False.elim read
  rename_i span
  have count : VecFits hv.cells.val.length cellBytes := by
    rw [added,List.length_append,List.length_singleton]
    unfold VecFits cellBytes isizeMax
    omega
  have paid : VecFits span.len.val idBytes := by
    rw [read.2,spanOf_length read.1] at ids
    exact ids
  obtain ⟨a,b,c,d,e,f,g⟩ := light.2.2.1
  obtain ⟨si,sw,sd,sr,sa,se⟩ := arrays
  exact ⟨count,
    arrayAfter before.ids (VecFits.mono count a (by decide)) si (by decide) (by simpa [idLens] using paid),
    arrayAfter before.words (VecFits.mono count b (by decide)) sw (by decide) (by simp [wordLens]),
    arrayAfter before.dims (VecFits.mono count c (by decide)) sd (by decide) (by simp [dimLens]),
    arrayAfter before.rows (VecFits.mono count d (by decide)) sr (by decide) (by simp [rowLens]),
    arrayAfter before.args (VecFits.mono count e (by decide)) sa (by decide) (by simp [argLens]),
    arrayAfter before.enclosings (VecFits.mono count f (by decide)) se (by decide) (by simp [enclosingLens]),
    VecFits.mono count g (by decide)⟩

end Lemma.Machine.GlobalBytes
