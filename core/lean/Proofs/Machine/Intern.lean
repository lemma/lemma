module
public import Proofs.Heap.Intern

/-! Package M (the machine): `Heap::intern` as the machine uses it, for the table of expressions of
its context. The machine takes the table of its context, which is well formed (`WfExprs`): in a table
in which an expression has two ids, the interned thunk or frame would be a second id of what the
heap already holds, and the heap would not be well formed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir

/-- `Heap::intern` of a draft for one table of expressions (`heap_intern_spec`). -/
def GvInternAt (nodes : List ir.program.Node) : Prop :=
  ∀ (heap : eval.heap.Heap) (d : eval.heap.Draft),
    WfHeap nodes heap → heap.cells.val.length + 2 ≤ Usize.max →
    (∀ j ∈ draftParts d, j < heap.cells.val.length) → DraftValid heap d →
    DraftInRange nodes.length d → KeysFit d →
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.heap.Heap.intern heap d = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧
      (∃ c, heap'.cells.val[id.val]? = some c ∧ eval.heap.view heap' c = .ok d) ∧
      (heap' = heap ∨
        ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id.val = heap.cells.val.length) ∧
      ((∃ (j : Nat) (c : eval.heap.Cell), heap.cells.val[j]? = some c ∧
        eval.heap.view heap c = .ok d) → heap' = heap)

theorem gvInternAt_of {nodes : List ir.program.Node} (hwe : WfExprs nodes) : GvInternAt nodes := by
  intro heap d hwf hroom hp hd hr hk
  obtain ⟨id, heap', hint, hext, hwf', hlen, hcell, hsame, hcase⟩ :=
    heap_intern_spec heap d hwf (fun _ => hwe) hroom hd hp hr hk
  exact ⟨id, heap', hint, hext, hlen, hwf', hcell, hcase, hsame⟩

end Lemma.Machine
