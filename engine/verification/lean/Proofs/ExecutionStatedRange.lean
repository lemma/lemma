module
public import Proofs.ExecutionWords

/-! Publishing a reserved row or argument chunk preserves the exact
subject and requirement of a stated violation or a failed match. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval

private def withKeys (goal : Option Usize) (ts : Slice Usize) : heap.ReqDraft :=
  match goal with
  | none => .Match ts
  | some id => .Stated id ts

private theorem keys_payload {original : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (owner : Usize) (goal : Option Usize) (ts : Slice Usize) :
    PayloadLaw Usize.Insts.Lemma_irEvalHeapPayload heap.Heap.ids (.Source owner (withKeys goal ts)) ts.len original := by
  constructor
  · intros; rfl
  · intro M host h state r next prepared
    simp [Usize.Insts.Lemma_irEvalHeapPayload.prepare,prepared,uncurry]
  · intro h rows _ fresh room pushed
    refine ⟨{h with ids := rows},by simp [
      Usize.Insts.Lemma_irEvalHeapPayload.publish,pushed],?_⟩
    have put := fresh_same core.marker.CopyUsize (left := ts)
      (right := Array.to_slice (Std.Array.empty Usize)) (by simp) fresh room pushed
    have same : heap.Heap.place {h with ids := rows} (.Source owner (withKeys goal ts)) = h.place (.Source owner (withKeys goal ts)) := by
      cases goal <;> simp only [withKeys,heap.Heap.place,heap.Heap.put_req,lift_ok,bind_ok,put]
    simp only [heap.Heap.insert_new,same]

theorem stated_payload {original : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (owner goal : Usize) (ts : Slice Usize) :
    PayloadLaw Usize.Insts.Lemma_irEvalHeapPayload heap.Heap.ids
      (.Source owner (.Stated goal ts)) ts.len original :=
  keys_payload owner (some goal) ts

theorem match_payload {original : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (owner : Usize) (ts : Slice Usize) :
    PayloadLaw Usize.Insts.Lemma_irEvalHeapPayload heap.Heap.ids
      (.Source owner (.Match ts)) ts.len original :=
  keys_payload owner none ts

theorem subject_payload {original : alloc.vec.Vec (alloc.vec.Vec heap.Enclosing)}
    (path : Usize) (member : Option Usize) (ts : Slice heap.Enclosing) :
    PayloadLaw heap.Enclosing.Insts.Lemma_irEvalHeapPayload heap.Heap.enclosings (.Subject path member ts) ts.len original := by
  constructor
  · intros; rfl
  · intro M host h state r next prepared
    simp [heap.Enclosing.Insts.Lemma_irEvalHeapPayload.prepare,prepared,uncurry]
  · intro h rows _ fresh room pushed
    refine ⟨{h with enclosings := rows},by simp [
      heap.Enclosing.Insts.Lemma_irEvalHeapPayload.publish,pushed],?_⟩
    have put := fresh_same heap.Enclosing.Insts.CoreMarkerCopy (left := ts)
      (right := Array.to_slice (Std.Array.empty heap.Enclosing)) (by simp) fresh room pushed
    have same : heap.Heap.place {h with enclosings := rows} (.Subject path member ts) = h.place (.Subject path member ts) := by
      simp only [heap.Heap.place,lift_ok,bind_ok,put]
    simp only [heap.Heap.insert_new,same]

end Lemma.Ir.Execution
