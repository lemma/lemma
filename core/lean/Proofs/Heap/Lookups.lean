module
public import Proofs.Heap.Frame
public import Proofs.Table.Insert

/-! The indexes of the tables with keys (`LookupsAgree`): kept by an extension of the heap with no
new table cell and the same indexes (`lookupsAgree_extend`), and true of the heap with no cells and
no indexes (`lookupsAgree_empty`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-- The rows of a span are those of every extension of the heap. -/
theorem rows_of_extend {h h' : eval.heap.Heap} (he : HeapExtends h h') {r : eval.heap.Span}
    {rs : Slice eval.heap.Row} (hr : eval.heap.Heap.rows_of h r = ok rs) :
    eval.heap.Heap.rows_of h' r = ok rs := by
  unfold eval.heap.Heap.rows_of at hr ⊢
  exact (okTo_rows he r).run rs hr

/-- The ids of a span are those of every extension of the heap. -/
theorem ids_of_extend {h h' : eval.heap.Heap} (he : HeapExtends h h') {v : eval.heap.Span}
    {vs : Slice Usize} (hv : eval.heap.Heap.ids_of h v = ok vs) :
    eval.heap.Heap.ids_of h' v = ok vs := by
  unfold eval.heap.Heap.ids_of at hv ⊢
  exact (okTo_ids he v).run vs hv

/-- The index that `keyed_index` makes on a heap is the one it makes on every extension of it. -/
theorem keyed_index_extend {h h' : eval.heap.Heap} (he : HeapExtends h h')
    {rs : Slice eval.heap.Row} {vs : Slice Usize} {L : eval.keyed.KeyedIndex}
    (hk : eval.keyed.keyed_index h rs vs = ok L) : eval.keyed.keyed_index h' rs vs = ok L :=
  (okTo_keyed_keyed_index he rs vs).run L hk

/-- An extension of the heap with the same indexes, whose table cells are those of the heap, keeps
`LookupsAgree`. -/
theorem lookupsAgree_extend {h h' : eval.heap.Heap} (hl : LookupsAgree h) (he : HeapExtends h h')
    (hlk : h'.lookups = h.lookups) (hlo : h'.lookup_of = h.lookup_of)
    (hnew : ∀ (i : Nat) (r v : eval.heap.Span), h'.cells.val[i]? = some (.Keyed r v) →
      h.cells.val[i]? = some (.Keyed r v)) : LookupsAgree h' := by
  obtain ⟨hw, ⟨hll, hle, hb⟩, hc⟩ := hl
  have hlen := he.length_le
  refine ⟨hlo ▸ hw, ⟨by rw [hlk]; omega, by rw [hlo]; omega, fun i b c j hj => ?_⟩,
    fun i r v hi => ?_⟩
  · rw [hlo] at hj; exact lt_of_lt_of_le (hb i b c j hj) hlen
  · obtain ⟨j, L, rs, vs, hk, hL, hr, hv, hki⟩ := hc i r v (hnew i r v hi)
    exact ⟨j, L, rs, vs, by rw [hlo]; exact hk, by rw [hlk]; exact hL, rows_of_extend he hr,
      ids_of_extend he hv, keyed_index_extend he hki⟩

/-- A heap with no indexes, an empty `lookup_of` and no table cell has `LookupsAgree`. -/
theorem lookupsAgree_empty {h : eval.heap.Heap} (hlk : h.lookups.val = [])
    (hlo : h.lookup_of.entries.val = []) (hw : WfKeyTable h.lookup_of)
    (hnk : ∀ (i : Nat) (r v : eval.heap.Span), h.cells.val[i]? ≠ some (.Keyed r v)) :
    LookupsAgree h := by
  refine ⟨hw, ⟨by rw [hlk]; simp, by rw [hlo]; simp, fun i b c j hj => ?_⟩,
    fun i r v hi => (hnk i r v hi).elim⟩
  simp [keyGet, hlo] at hj

end Lemma.Link.HeapSpec
