module

public import Proofs.Query.RustKids
public import Proofs.Query.RustWorldGlobalBase

/-! Part C9b of goal 5: **the cells held after a function that adds cells, from `CellsSmall`.** A
small cell (`CellSmall n`) holds at most `2^52 + n` cells (`cellKids`): a list or a table at most
`2^30 + 2^51`, an instance `1 + 2^28`, a source `1 + 2^51`, a violation `n`. So a function whose
spec bounds only the cells it adds (`Lists.Grew`) and keeps the heap small bounds the cells held
too (`heapGrow_of_small`): no bound per call on the cells held is needed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Link.QueryCanon

/-- A small cell holds at most `2^52 + n` cells. -/
theorem cellKids_le_of_small {heap : eval.heap.Heap} {n : Nat} {c : eval.heap.Cell}
    (hsm : CellSmall n c) : (cellKids heap c).length ≤ 2 ^ 52 + n := by
  cases c
  case List sp =>
    have h1 := spanOf_length_le heap.ids.val sp
    simp only [cellKids, cellParts, CellSmall, spanIds, List.length_map] at hsm ⊢
    omega
  case Keyed r v =>
    have h1 := spanOf_length_le heap.rows.val r
    have h2 := spanOf_length_le heap.ids.val v
    simp only [cellKids, cellParts, CellSmall, spanIds, List.length_map,
      List.length_append] at hsm ⊢
    omega
  case Instance d p sp =>
    have h1 := spanOf_length_le heap.args.val sp
    simp only [cellKids, cellParts, CellSmall, List.length_map, List.length_cons] at hsm ⊢
    omega
  case Violation sp =>
    have h1 := spanOf_length_le heap.ids.val sp
    simp only [cellKids, cellParts, CellSmall, spanIds, List.length_map] at hsm ⊢
    omega
  case Source s r =>
    cases r <;> simp only [cellKids, cellParts, CellSmall, reqParts, reqIdLens, spanIds,
      List.length_map, List.length_cons, List.length_nil, List.mem_singleton, List.not_mem_nil,
      forall_eq] at hsm ⊢ <;>
      first
        | omega
        | (have h1 := spanOf_length_le heap.ids.val ‹eval.heap.Span›; omega)
  all_goals first | (simp [cellKids, cellParts]; done) | (simp [cellKids, cellParts]; omega)

/-- The new cells of a small heap each hold at most `2^52` and the count of its cells. -/
theorem newKidsLe_of_small {h h' : eval.heap.Heap} (hs : CellsSmall h') :
    NewKidsLe h h' (2 ^ 52 + h'.cells.val.length) :=
  fun _ c _ hc => cellKids_le_of_small (hs c (List.mem_of_getElem? hc))

/-- **A small heap that grew by at most `k` cells grew by at most `k (2^52 + cells + k + 1)` cells
and cells held.** -/
theorem heapGrow_of_small {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hw : WfHeap nodes h) (he : HeapExtends h h') (hw' : WfHeap nodes h') (hs : CellsSmall h')
    {k : Nat} (hk : h'.cells.val.length ≤ h.cells.val.length + k) :
    HeapGrow nodes (k * (2 ^ 52 + h.cells.val.length + k + 1)) h h' := by
  refine ⟨he, hw', ?_⟩
  have hb := kidsSum_bound hw he (newKidsLe_of_small (h := h) hs)
  have hl := he.1.length_le
  have hm : (h'.cells.val.length - h.cells.val.length) * (2 ^ 52 + h'.cells.val.length) ≤
      k * (2 ^ 52 + h.cells.val.length + k) :=
    Nat.mul_le_mul (by omega) (by omega)
  have he2 : k * (2 ^ 52 + h.cells.val.length + k + 1) =
      k * (2 ^ 52 + h.cells.val.length + k) + k := by ring
  omega

end Lemma.Link.QueryWorld
