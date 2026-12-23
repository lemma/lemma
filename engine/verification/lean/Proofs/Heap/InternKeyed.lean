module
public import Proofs.Heap.Intern
public import Proofs.Table.Loops

/-! The step of `index` that interns a table with keys and, when the cell is new, makes its index
(`keyed_index`), pushes it to `lookups` and gives `lookup_of` the key of the cell: the heap stays
well formed (`WfHeap`, with `LookupsAgree`), as `heap_intern_spec` says for the other drafts. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-- The heap with other indexes is an extension of the heap, with the same well formed cells. -/
theorem heapExtends_lookups (h : eval.heap.Heap) (v : alloc.vec.Vec eval.keyed.KeyedIndex)
    (kt : eval.table.KeyTable) : HeapExtends h { h with lookups := v, lookup_of := kt } :=
  heapExtends_refl h

theorem heapInv_lookups {nodes : List ir.program.Node} {h : eval.heap.Heap} (hi : HeapInv nodes h)
    (v : alloc.vec.Vec eval.keyed.KeyedIndex) (kt : eval.table.KeyTable) :
    HeapInv nodes ({ h with lookups := v, lookup_of := kt } : eval.heap.Heap) := by
  have a : HeapExtends h ({ h with lookups := v, lookup_of := kt } : eval.heap.Heap) :=
    heapExtends_refl h
  have b : HeapExtends ({ h with lookups := v, lookup_of := kt } : eval.heap.Heap) h :=
    heapExtends_refl h
  have n := nodesMono_refl nodes
  refine ⟨hi.below, fun i j k hi' hj => hi.path i j k (pathRep_mono b hi') (pathRep_mono b hj),
    fun i j x hi' hj => hi.value i j x (valueRep_mono n b hi') (valueRep_mono n b hj),
    fun i j x hi' hj => hi.thunk i j x (thunkRep_mono n b hi') (thunkRep_mono n b hj),
    fun i j x hi' hj => hi.inst i j x (instanceRep_mono n b hi') (instanceRep_mono n b hj),
    fun i j x hi' hj => hi.frame i j x (frameRep_mono n b hi') (frameRep_mono n b hj),
    fun i j x hi' hj => hi.subject i j x (subjectRep_mono n b hi') (subjectRep_mono n b hj),
    fun i j x hi' hj => hi.source i j x (sourceRep_mono n b hi') (sourceRep_mono n b hj),
    fun i j x hi' hj => hi.sources i j x (sourcesRep_mono n b hi') (sourcesRep_mono n b hj),
    fun i c hc => cellValid_extend a (hi.index.spans hc) (hi.valid i c hc),
    fun i c hc => cellInRange_extend a (hi.index.spans hc) (hi.inRange i c hc),
    hi.index, hi.few, hi.views⟩

/-- THE SPEC of `intern_table`, the step of `index` (`keyed_rows`) and of the renaming of a table
(`Renamer::build`) that interns the table with keys of `rows` and `vs` and makes the index of a new
table cell: the id of a cell that is the table, in a well formed
extension of the heap with at most one more cell, which is the heap itself when a cell of it is the
table and otherwise has the new cell at its end. `keyed_index` gives an index of the rows on the
heap (KEYED7 proves when). -/
theorem intern_keyed_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : DraftValid heap (.Keyed rows vs))
    (hp : ∀ j ∈ draftParts (.Keyed rows vs), j < heap.cells.val.length)
    (hk : ∃ L, eval.keyed.keyed_index heap rows vs = ok L ∧ KeyedIndexSized L rows.val.length vs.val.length) :
    eval.keyed.intern_table heap rows vs ⦃ r =>
      ∃ table : Usize, r.1 = table ∧
        HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
        r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
        (∃ c, r.2.cells.val[table.val]? = some c ∧
          eval.heap.view r.2 c = ok (.Keyed rows vs)) ∧
        ((∃ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c ∧
          eval.heap.view heap c = ok (.Keyed rows vs)) → r.2 = heap) ∧
        (r.2 = heap ∨ ∃ c, r.2.cells.val = heap.cells.val ++ [c] ∧
          table.val = heap.cells.val.length) ⦄ := by
  unfold eval.keyed.intern_table
  obtain ⟨L0, hL0, hsz0⟩ := hk
  have hla := hw.lookups
  obtain ⟨hwk, ⟨hll, hle, hkb⟩, hlc⟩ := hla
  have hcl : (alloc.vec.Vec.len heap.cells).val = heap.cells.val.length := alloc.vec.Vec.len_val _
  refine spec_bind (intern_inv_sized_spec heap _ hw.inv (fun h => False.elim h) hroom hd hp trivial
    trivial) ?_
  rintro ⟨table, heap1⟩ ⟨⟨hext, hinv, hlen, hcell, hsame, hcase, hlk, hlo⟩, hsz⟩
  simp only [uncurry_apply_pair]
  dsimp only at hext hinv hlen hcell hsame hcase hlk hlo hsz ⊢
  have hsz1 := hsz hw.sized
  by_cases ht : table = alloc.vec.Vec.len heap.cells
  · simp only [ht, ↓reduceIte]
    -- the cell is new
    have hnew : ∃ c, heap1.cells.val = heap.cells.val ++ [c] := by
      rcases hcase with e | ⟨c, hc, -⟩
      · exfalso
        subst e
        obtain ⟨c, hc, -⟩ := hcell
        have := (List.getElem?_eq_some_iff.mp hc).1
        rw [ht, hcl] at this
        omega
      · exact ⟨c, hc⟩
    obtain ⟨c, hc1⟩ := hnew
    obtain ⟨c', hc', hv'⟩ := hcell
    have hcc : c' = c := by
      rw [hc1, ht, hcl] at hc'
      simpa using hc'.symm
    subst hcc
    have hL1 : eval.keyed.keyed_index heap1 rows vs = ok L0 :=
      keyed_index_extend hext hL0
    rw [hL1, bind_ok]
    have hpl : heap1.lookups.val.length < Usize.max := by rw [hlk]; omega
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec heap1.lookups L0 hpl)
    rw [hv, bind_ok]
    have hvl : (alloc.vec.Vec.len v).val = heap.lookups.val.length + 1 := by
      have e : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
      rw [e, hvv, hlk]; simp
    obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := alloc.vec.Vec.len v) (y := 1#usize)
      (by rw [hvl]; simp)
    have hi1' : i1.val = heap.lookups.val.length := by rw [hi1v, hvl]; simp
    rw [hi1, bind_ok]
    have hkey : ∀ e ∈ heap1.lookup_of.entries.val, e.key ≠ (alloc.vec.Vec.len heap.cells, 0#usize, 0#usize) := by
      intro e he hek
      have hs := TableSpec.keyGet_some_of_entry (t := heap1.lookup_of) ⟨e, he, hek⟩
      rw [hlo] at hs
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hs
      have := hkb _ _ _ _ hj
      simp only [hcl] at this
      omega
    have hroom' : heap1.lookup_of.entries.val.length + 2 ≤ Usize.max := by rw [hlo]; omega
    refine spec_bind (Lemma.Bytes.insert_slots_spec heap1.lookup_of _ i1 (by rw [hlo]; exact hwk)
      (fun _ => by omega)) ?_
    rintro ⟨b1, kt⟩ ⟨hins, hwkt, hsadd⟩
    have hb1 : b1 = true := by
      rcases hins with ⟨e, -, -⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
      · exact e
      · exact (hkey e he hek).elim
    subst hb1
    have hent : kt.entries.val = heap1.lookup_of.entries.val ++
        [{ key := (alloc.vec.Vec.len heap.cells, 0#usize, 0#usize), value := i1 }] := by
      rcases hins with ⟨-, -, e⟩ | ⟨e, -, -⟩
      · exact e
      · cases e
    simp only [uncurry_apply_pair, massert, ↓reduceIte, bind_ok, spec_ok]
    generalize hh' : ({ heap1 with lookups := v, lookup_of := kt } : eval.heap.Heap) = heap'
    have hext' : HeapExtends heap1 heap' := by rw [← hh']; exact heapExtends_lookups heap1 v kt
    have hcells' : heap'.cells.val = heap.cells.val ++ [c'] := by rw [← hh']; exact hc1
    have hv'' : eval.heap.view heap' c' = ok (.Keyed rows vs) :=
      view_extend hext' hv'
    have hlk' : heap'.lookups.val = heap.lookups.val ++ [L0] := by rw [← hh']; rw [hvv, hlk]
    have hlo' : heap'.lookup_of = kt := by rw [← hh']
    have hgetk : ∀ a b c, keyGet heap'.lookup_of a b c = (keyGet heap.lookup_of a b c).or
        (if heap.cells.val.length = a ∧ 0 = b ∧ 0 = c then some heap.lookups.val.length
          else none) := by
      intro a b c
      rw [hlo', show kt = (true, kt).2 from rfl, TableSpec.keyGet_inserted hins, hlo]
      simp only [hcl, hi1']
      rfl
    have hL : LookupsAgree heap' := by
      refine ⟨by rw [hlo']; exact hwkt, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hlk', hcells']; simp; omega
      · rw [hlo', hent, hcells', hlo]; simp; omega
      · intro a b cc j hj
        rw [hgetk] at hj
        rw [hcells']
        simp only [List.length_append, List.length_singleton]
        cases hg : keyGet heap.lookup_of a b cc with
        | some j' => have := hkb _ _ _ _ hg; omega
        | none =>
          rw [hg] at hj
          simp only [Option.none_or] at hj
          split at hj
          · rename_i h; omega
          · cases hj
      · intro i r w hi
        rw [hcells'] at hi
        by_cases hil : i < heap.cells.val.length
        · rw [List.getElem?_append_left hil] at hi
          obtain ⟨j, L, rs, ws, hkj, hLj, hr, hw', hki⟩ := hlc i r w hi
          refine ⟨j, L, rs, ws, ?_, ?_, rows_of_extend (heapExtends_trans hext hext') hr,
            ids_of_extend (heapExtends_trans hext hext') hw',
            keyed_index_extend (heapExtends_trans hext hext') hki⟩
          · rw [hgetk, hkj]; rfl
          · rw [hlk', List.getElem?_append_left (List.getElem?_eq_some_iff.mp hLj).1]; exact hLj
        · have hie : i = heap.cells.val.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1
            simp at this; omega
          subst hie
          simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          have hdr := (view_eq_ok_iff _ _ _).mp hv''
          obtain ⟨hsr, hrv, hsw, hwv⟩ := hdr
          refine ⟨heap.lookups.val.length, L0, rows, vs, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hgetk]
            have : keyGet heap.lookup_of heap.cells.val.length 0 0 = none := by
              cases hg : keyGet heap.lookup_of heap.cells.val.length 0 0 with
              | none => rfl
              | some j' => have := hkb _ _ _ _ hg; omega
            rw [this]; simp
          · rw [hlk']; simp
          · unfold eval.heap.Heap.rows_of
            exact (range_of_eq_ok_iff _ _ _).mpr ⟨hsr, hrv⟩
          · unfold eval.heap.Heap.ids_of
            exact (range_of_eq_ok_iff _ _ _).mpr ⟨hsw, hwv⟩
          · exact keyed_index_extend (heapExtends_trans hext hext') hL0
    have hinv' : HeapInv nodes heap' := by rw [← hh']; exact heapInv_lookups hinv v kt
    have hS : HeapSized heap' := by
      have hup : kt.slots.val.length ≤ max heap1.lookup_of.slots.val.length
          (4 * (heap1.lookup_of.entries.val.length + 1)) := (hsadd rfl).le_max
      have hl1 := hsz1.2.1
      have hkc : ∃ r w, c' = .Keyed r w ∧ r.len.val = rows.val.length ∧ w.len.val = vs.val.length := by
        have hd := (view_eq_ok_iff _ _ _).mp hv''
        cases c' <;> simp only [CellDraft] at hd
        rename_i r w
        exact ⟨r, w, rfl, by rw [hd.2.1, spanOf_length hd.1],
          by rw [hd.2.2.2, spanOf_length hd.2.2.1]⟩
      obtain ⟨r0, w0, hc0, hr0, hw0⟩ := hkc
      have hLS : LookupsSized heap' := by
        intro L hL
        rw [hlk'] at hL
        rcases List.mem_append.mp hL with hL | hL
        · obtain ⟨i, r, w, hi, hs⟩ := hsz1.2.2.1 L (by rw [hlk]; exact hL)
          exact ⟨i, r, w, by rw [← hh']; exact hi, hs⟩
        · rw [List.mem_singleton] at hL
          subst hL
          exact ⟨heap.cells.val.length, r0, w0, by rw [hcells', hc0]; simp, by rw [hr0,hw0]; exact hsz0⟩
      refine ⟨by rw [← hh']; exact hsz1.1, ?_, hLS, by rw [← hh']; exact hsz1.2.2.2⟩
      rw [← hh']
      show kt.slots.val.length ≤ max 16 (4 * kt.entries.val.length)
      rw [hent, List.length_append, List.length_singleton]
      omega
    refine ⟨alloc.vec.Vec.len heap.cells, rfl, heapExtends_trans hext hext',
      WfHeap.mk ((heapExtends_trans hext hext').cell hw.pathEnd) hinv' hL hS,
      by rw [hc1]; simp, ⟨c', by rw [hc1, hcl]; simp, hv''⟩, ?_,
      Or.inr ⟨c', hc1, hcl⟩⟩
    rintro ⟨i, c0, hc0, hv0⟩
    exfalso
    have e := hsame ⟨i, c0, hc0, hv0⟩
    rw [e] at hc1
    simp at hc1
  · simp only [ht, ↓reduceIte, spec_ok]
    have he : heap1 = heap := by
      rcases hcase with e | ⟨c, -, hid⟩
      · exact e
      · exact (ht (usize_ext (by rw [hid, hcl]))).elim
    subst he
    exact ⟨table, rfl, hext, hw, hlen, hcell, hsame, hcase⟩

end Lemma.Link.HeapSpec
