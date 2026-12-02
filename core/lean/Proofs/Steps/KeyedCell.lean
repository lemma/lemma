module
public import Proofs.Steps.KeyedLoops
public import Proofs.Steps.ListsIntern
public import Proofs.Heap.Complete

/-! A table of rows as a value of the heap: `Heap::intern` of a `Keyed` cell (`Grew` is that of
`Proofs/Steps/ListsIntern.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_rowsMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {rows : List eval.heap.Row} {rl : List (Instance × List Value)}
    (h : RowsRep nodes cs rows rl) : RowsRep nodes cs' rows rl := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 hr =>
    exact .cons (instanceMono hp h1) (h2.imp fun _ _ hx => repMono hp hx) (kd_rowsMono hp hr)

theorem kd_rows_parts_lt {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {rows : List eval.heap.Row} {rl : List (Instance × List Value)}
    (h : RowsRep nodes cs rows rl) :
    ∀ j ∈ rows.flatMap (fun r => r.instance.val :: ids r.key), j < cs.length := by
  match h with
  | .nil => simp
  | .cons h1 h2 hr =>
    intro j hj
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons] at hj
    rcases hj with (rfl | hj) | hj
    · exact instance_lt h1
    · exact forall₂_lt (fun i x h => value_lt h) h2 j hj
    · exact kd_rows_parts_lt hr j hj

theorem kd_keyed_cell_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (rows : alloc.vec.Vec eval.heap.Row) (rl : List (Instance × List Value))
    (hwf : WfHeap nodes heap.cells.val) (hlen : heap.cells.val.length < Usize.max)
    (hl30 : rows.val.length ≤ 2 ^ 30)
    (hr : RowsRep nodes heap.cells.val rows.val rl) :
    eval.heap.Heap.intern heap (.Keyed rows) ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2.cells.val r.1.val (.keyed rl) ⦄ := by
  have hlt : ∀ j ∈ cellParts (.Keyed rows), j < heap.cells.val.length := by
    intro j hj
    exact kd_rows_parts_lt hr j (by simpa [cellParts] using hj)
  apply spec_mono (intern_grew heap (.Keyed rows) hwf hlen
    (fun c hc => HeapSpec.same_cell_spec c _
      (hwf.2.2.2.2.2.2.2.2.2.1 _ _ (List.getElem?_of_mem hc).choose_spec) trivial) ?_
    (fun _ => by simpa [CellSmallAt] using hl30))
  · intro r ⟨hg, hrr⟩
    exact ⟨hg, .keyed hrr (kd_rowsMono hg.1 hr)⟩
  · intro hne
    refine wf_push_val hwf (by simp [ValKind]) hlt trivial trivial ?_
    intro j v hj hn hj'
    exact hne _ (List.mem_of_getElem? (HeapSpec.value_complete hwf hlt hn hj hj')) rfl

end Lemma.Proofs
