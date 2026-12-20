module
public import Proofs.Encode.IntakeCtx
public import Proofs.Heap.Parts
public import Proofs.CommonRust

/-! `path_segments` and `path_of_prefix` (`engine/src/core/eval/cells.rs`) against `PathRep`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The cell `i` of a well formed heap that stands for the empty key is the cell 0. -/
theorem pathRep_nil_zero {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} (h : PathRep heap i []) : i = 0 := by
  have h0 : PathRep heap 0 [] := PathRep.nil hw.1
  exact hw.2.2.1 i 0 [] h h0

theorem pathRep_zero {heap : eval.heap.Heap} (h0 : heap.cells.val[0]? = some .PathEnd) {k : Key}
    (h : PathRep heap 0 k) : k = [] := by
  cases h with
  | nil _ => rfl
  | push hc _ _ => rw [h0] at hc; cases hc

end Lemma.Link.Encode
