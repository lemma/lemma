module
public import Proofs.Steps.KeyedLoops
public import Proofs.Steps.ListsIntern
public import Proofs.Heap.Complete
public import Proofs.Heap.InternKeyed
public import Proofs.Steps.KeyedIndex

/-! A table of rows as a value of the heap: `Heap::intern` of a `Keyed` draft with its index
(`Grew` is that of `Proofs/Steps/ListsIntern.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_rowsMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hp : HeapExtends h h') {vs : List Nat} {rows : List eval.heap.Row}
    {rl : List (Instance × List Value)} (hr : RowsRep nodes h vs rows rl) :
    RowsRep nodes h' vs rows rl :=
  rowsRep_mono (nodesMono_refl nodes) hp hr

/-- The instances of the rows of a table are cells of the heap. -/
theorem kd_rows_instance_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : List Nat} :
    ∀ (rows : List eval.heap.Row) (rl : List (Instance × List Value)),
      RowsRep nodes heap vs rows rl → ∀ r ∈ rows, r.instance.val < heap.cells.val.length
  | [], _, _ => by simp
  | x :: xs, _, h => by
    cases h with
    | cons hi _ _ hrest =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Lemma.Link.InstanceRep.lt hi
      · exact kd_rows_instance_lt xs _ hrest r hr

/-- The values of a table laid out by its rows from the position `o` are cells of the heap: the
first of a row is the cell of its instance, the others are the parts of its key. -/
theorem kd_values_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} {full : List Nat} :
    ∀ (rows : List eval.heap.Row) (o : Nat) (rl' : List (Instance × List Value)),
      KeyedLayout heap o rows (full.drop o) → RowsRep nodes heap full rows rl' →
      ∀ x ∈ full.drop o, x < heap.cells.val.length
  | [], o, _, hl, _ => by
    simp only [KeyedLayout] at hl
    rw [hl]
    simp
  | r :: rows, o, _, hl, hr => by
    cases hr with
    | cons hi hs hk hrest =>
      cases hd : full.drop o with
      | nil => rw [hd] at hl; simp [KeyedLayout] at hl
      | cons v vs =>
        rw [hd] at hl
        simp only [KeyedLayout] at hl
        obtain ⟨hv, hst, hlen, hl'⟩ := hl
        have hvs : vs = full.drop (o + 1) := by
          have : full.drop (o + 1) = (full.drop o).drop 1 := by rw [List.drop_drop]
          rw [this, hd]; simp
        have hrest' : vs.drop r.key_len.val = full.drop (o + 1 + r.key_len.val) := by
          rw [hvs, List.drop_drop]
        rw [hrest'] at hl'
        have ih := kd_values_lt rows (o + 1 + r.key_len.val) _ hl' hrest
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (List.getElem?_eq_some_iff.mp hv).1
        · rw [← List.take_append_drop r.key_len.val vs] at hx
          rcases List.mem_append.mp hx with hx | hx
          · rw [hvs, ← hst] at hx
            exact forall₂_lt (fun _ _ h => Lemma.Link.ValueRep.lt h) hk x hx
          · rw [hrest'] at hx
            exact ih x hx

theorem kd_table_parts {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rows : alloc.vec.Vec eval.heap.Row} {vs : Slice Usize} {rl : List (Instance × List Value)}
    (hlay : KeyedLayout heap 0 rows.val (vs.val.map (·.val)))
    (hr : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) :
    ∀ j ∈ draftParts (.Keyed (alloc.vec.Vec.deref rows) vs), j < heap.cells.val.length := by
  have hd1 : (alloc.vec.Vec.deref rows).val = rows.val := deref_val _
  intro j hj
  simp only [draftParts, List.mem_append, List.mem_map] at hj
  rcases hj with ⟨r, hr', rfl⟩ | ⟨u, hu, rfl⟩
  · exact kd_rows_instance_lt _ _ hr r (by simpa [hd1] using hr')
  · exact kd_values_lt rows.val 0 rl (by simpa using hlay) hr _
        (by simpa using List.mem_map_of_mem (f := fun x : Usize => x.val) hu)

/-- The table of `keyed_rows`: `Heap::intern` of the `Keyed` draft and, for a new cell, its index
(`intern_keyed_spec`). -/
theorem kd_keyed_cell_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (rows : alloc.vec.Vec eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hl30 : rows.val.length ≤ stepRoom) (hvl : vs.val.length ≤ heapRoom)
    (hlay : KeyedLayout heap 0 rows.val (vs.val.map (·.val)))
    (hr : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (typedParts : Lemma.Link.RowsKeyParts rl) :
    eval.keyed.intern_table heap rows.deref vs ⦃ r =>
      Grew nodes heap r.2 1 ∧ ValueRep nodes r.2 r.1.val (.keyed rl) ∧
        (r.2 = heap ∨ ∃ c, r.2.cells.val = heap.cells.val ++ [c] ∧
          r.1.val = heap.cells.val.length) ⦄ := by
  have hd1 : (alloc.vec.Vec.deref rows).val = rows.val := deref_val _
  have hlt := kd_table_parts (rows := rows) (vs := vs) hlay hr
  have hk : ∃ L, eval.keyed.keyed_index heap (alloc.vec.Vec.deref rows) vs = ok L ∧
      KeyedIndexSized L (alloc.vec.Vec.deref rows).val.length vs.val.length := by
    have h2 : (alloc.vec.Vec.deref rows).val.length + 2 ≤ Usize.max := by
      have : 4294967295 ≤ Usize.max := by scalar_tac
      rw [hd1]; omega
    obtain ⟨L, hL, hidx⟩ := spec_imp_exists (kd_keyed_index_spec heap (nodes := nodes)
      (alloc.vec.Vec.deref rows) vs rl (by rw [hd1]; exact hr) typedParts h2)
    exact ⟨L, hL, by simpa using hidx.sized typedParts hr⟩
  refine spec_mono (intern_keyed_spec heap (alloc.vec.Vec.deref rows) vs hwf hroom
    (by simpa [DraftValid, hd1] using hlay) hlt hk) ?_
  rintro ⟨i, heap1⟩ ⟨table, h1, hext, hwf', hlen, ⟨c, hc, hv⟩, -, hcase⟩
  dsimp only at h1
  subst h1
  refine ⟨⟨hext, hwf', hlen, fun hs => cellsSmall_intern hs (d := .Keyed (alloc.vec.Vec.deref rows) vs)
    (by simpa [DraftSmall, hd1] using And.intro hl30 hvl) ⟨c, hc, hv⟩ hcase⟩, ?_, hcase⟩
  exact (valueRep_iff_view hc hv).mpr (by simpa [ValueDraftRep, hd1] using kd_rowsMono hext hr)

end Lemma.Proofs
