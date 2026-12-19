module
public import Proofs.Query.RustRecord
public import Proofs.Steps.ListsSrcFun
public import Proofs.Machine.Reps

/-! The table of places of `engine/src/core/eval/query/table.rs`: `PlaceTable::new`,
`len`, `is_empty`, `place`, `record`, `set`, `id_of` and `add` return `ok` and refine
`PlaceTableRep`. `id_of` finds the id of a place exactly when the table has it, on a
heap and a table of expressions that are well formed (an id stands for one place), and `add` adds a
place that the table lacks, after its places, with the empty record. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Ir

/-- `PlaceTable::new`: no place. -/
theorem placeTable_new_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.query.table.PlaceTable.new ⦃ t => PlaceTableRep nodes heap t [] ⦄ := by
  unfold eval.query.table.PlaceTable.new
  obtain ⟨k, hk, hke, hw⟩ := spec_imp_exists new_spec
  rw [hk, bind_ok, spec_ok]
  refine ⟨.nil, List.nodup_nil, rfl, hw, ?_, ?_⟩
  · intro i p hp
    simp at hp
  · intro a b c i hi
    obtain ⟨e, he, -⟩ := entry_of_keyGet (by rw [hi]; simp : keyGet k a b c ≠ none)
    rw [‹k.entries.val = []›] at he
    simp at he

/-- `PlaceTable::len`: the number of places. -/
theorem placeTable_len_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.query.table.PlaceTable} {ps : List Place} (h : PlaceTableRep nodes heap t ps) :
    eval.query.table.PlaceTable.len t ⦃ n => n.val = ps.length ⦄ := by
  unfold eval.query.table.PlaceTable.len
  rw [spec_ok, alloc.vec.Vec.len_val]
  exact h.1.length_eq

/-- `PlaceTable::is_empty`: whether the table has no place. -/
theorem placeTable_is_empty_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.query.table.PlaceTable} {ps : List Place} (h : PlaceTableRep nodes heap t ps) :
    eval.query.table.PlaceTable.is_empty t ⦃ b => b = ps.isEmpty ⦄ := by
  unfold eval.query.table.PlaceTable.is_empty alloc.vec.Vec.is_empty
  rw [spec_ok]
  have := h.1.length_eq
  cases ps <;> simp_all [alloc.vec.Vec.length]

/-- `PlaceTable::place`: the place of an id. -/
theorem placeTable_place_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.query.table.PlaceTable} {ps : List Place} (h : PlaceTableRep nodes heap t ps)
    {id : Usize} {π : Place} (hπ : ps[id.val]? = some π) :
    eval.query.table.PlaceTable.place t id ⦃ p => PlaceRep nodes heap p π ∧
      t.places.val[id.val]? = some p ⦄ := by
  unfold eval.query.table.PlaceTable.place
  obtain ⟨p, hp, hpr⟩ := Lists.forall₂_getElem?_right h.1 hπ
  rw [vec_index_ok hp, spec_ok]
  exact ⟨hpr, hp⟩

/-- `PlaceTable::record`: the record of an id of the table. -/
theorem placeTable_record_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.query.table.PlaceTable} {ps : List Place} (h : PlaceTableRep nodes heap t ps)
    {id : Usize} (hid : id.val < ps.length) :
    eval.query.table.PlaceTable.record t id ⦃ r => t.records.val[id.val]? = some r ⦄ := by
  unfold eval.query.table.PlaceTable.record
  have hl : id.val < t.records.val.length := by rw [h.2.2.1]; exact hid
  rw [vec_index_ok (List.getElem?_eq_getElem hl), spec_ok]
  exact List.getElem?_eq_getElem hl

/-- `PlaceTable::set`: the record of an id is replaced; the places and the index are kept. -/
theorem placeTable_set_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.query.table.PlaceTable} {ps : List Place} (h : PlaceTableRep nodes heap t ps)
    {id : Usize} (hid : id.val < ps.length) (r : eval.query.table.Record) :
    eval.query.table.PlaceTable.set t id r ⦃ t' => PlaceTableRep nodes heap t' ps ∧
      t'.places = t.places ∧ t'.index = t.index ∧
      t'.records.val = t.records.val.set id.val r ⦄ := by
  unfold eval.query.table.PlaceTable.set
  have hl : id.val < t.records.val.length := by rw [h.2.2.1]; exact hid
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hl), bind_ok]
  show (ok { t with records := t.records.set id r } : Result _) ⦃ _ ⦄
  rw [spec_ok]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨h1, h2, ?_, h4, h5, h6⟩, rfl, rfl, ?_⟩
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    exact h3
  · simp only [alloc.vec.Vec.set_val_eq]

/-! ## Finding and adding a place -/

/-- Two Rust places that stand for places of the Lean are the same exactly when those are. -/
theorem placeRep_eq {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.outcome.Place} {π π' : Place} (h : PlaceRep nodes heap p π)
    (h' : PlaceRep nodes heap p π') : π = π' := by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨Φ', e'⟩ := π'
  have := Lists.frameFun h.1 _ h'.1
  have := Lists.exprFun h.2 _ h'.2
  simp_all

theorem place_ext {p q : eval.outcome.Place} (hf : p.frame.val = q.frame.val)
    (he : p.expr.val = q.expr.val) : p = q := by
  obtain ⟨f, e⟩ := p
  obtain ⟨f', e'⟩ := q
  simp only at hf he
  rw [usize_ext hf, usize_ext he]

/-- The index of a table of places has no more entries than the table has places. -/
theorem placeTable_entries {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.query.table.PlaceTable} {ps : List Place} (h : PlaceTableRep nodes heap t ps) :
    t.index.entries.val.length ≤ ps.length := by
  have hw := h.2.2.2.1
  have h6 := h.2.2.2.2.2
  have hsub : (t.index.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) ⊆
      t.places.val.map fun p => (p.frame.val, p.expr.val, 0) := by
    intro k hk'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (keyGet_entry he)
    obtain ⟨hc, p, hp, hpf, hpe⟩ := h6 _ _ _ _ hi
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, by simp [hpf, hpe, hc]⟩
  have := (hw.1.subperm hsub).length_le
  simp only [List.length_map] at this
  rw [← h.1.length_eq]
  exact this

/-- `PlaceTable::id_of` on a well formed heap: the id of the place when the table has it, and none
when it lacks it. -/
theorem placeTable_id_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {t : eval.query.table.PlaceTable}
    {ps : List Place} (h : PlaceTableRep nodes heap t ps) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) :
    eval.query.table.PlaceTable.id_of t p ⦃ r => (r = none ↔ π ∉ ps) ∧
      ∀ i, r = some i → ps[i.val]? = some π ∧ t.places.val[i.val]? = some p ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold eval.query.table.PlaceTable.id_of
  refine spec_mono (get_spec t.index (p.frame, p.expr, 0#usize) h4) ?_
  intro r hr
  have hr' : r.map (·.val) = keyGet t.index p.frame.val p.expr.val 0 := by simpa using hr
  cases r with
  | some i =>
    have hk : keyGet t.index p.frame.val p.expr.val 0 = some i.val := by rw [← hr']; rfl
    obtain ⟨-, p', hp', hpf, hpe⟩ := h6 _ _ _ _ hk
    have hpp : p' = p := place_ext hpf hpe
    subst hpp
    obtain ⟨π', hπ', hrep⟩ := Lists.forall₂_getElem?_left h1 hp'
    have hππ : π' = π := placeRep_eq hrep hp
    subst hππ
    refine ⟨⟨fun h => absurd h (by simp), fun h => absurd (List.mem_of_getElem? hπ') h⟩, ?_⟩
    intro j hj
    cases hj
    exact ⟨hπ', hp'⟩
  | none =>
    refine ⟨⟨fun _ hm => ?_, fun _ => rfl⟩, fun i hi => by cases hi⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
    obtain ⟨p', hp', hrep⟩ := Lists.forall₂_getElem?_right h1 hk
    obtain ⟨hf, he⟩ := Machine.placeRep_inj hn hw hrep hp
    have := h5 k p' hp'
    rw [hf, he, ← hr'] at this
    simp at this

/-- `PlaceTable::add` on a well formed heap: the id of a place that the table has, the table kept;
and a place that it lacks is added after its places, with the empty record. -/
theorem placeTable_add_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {t : eval.query.table.PlaceTable}
    {ps : List Place} (h : PlaceTableRep nodes heap t ps) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hroom : ps.length + 2 ≤ Usize.max)
    (ws : eval.query.ways.Ways) :
    eval.query.table.PlaceTable.add t p ⦃ r =>
      (π ∈ ps → r.2 = t ∧ ps[r.1.val]? = some π) ∧
      (π ∉ ps → r.1.val = ps.length ∧ PlaceTableRep nodes heap r.2 (ps ++ [π]) ∧
        r.2.places.val = t.places.val ++ [p] ∧
        ∃ r0, r.2.records.val = t.records.val ++ [r0] ∧
          RecordRep nodes heap (ps ++ [π]) ws r0 ⟨ARep.empty, [], [], [], false⟩) ⦄ := by
  have hent := placeTable_entries h
  have hlen := h.1.length_eq
  unfold eval.query.table.PlaceTable.add
  obtain ⟨o, ho, hof, hos⟩ := spec_imp_exists (placeTable_id_of_spec hn hw h hp)
  rw [ho, bind_ok]
  cases o with
  | some i =>
    have hin : π ∈ ps := by
      by_contra hn'
      exact absurd (hof.mpr hn') (by simp)
    show (ok (i, t) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨fun _ => ⟨rfl, (hos i rfl).1⟩, fun hn' => absurd hin hn'⟩
  | none =>
    have hnot : π ∉ ps := hof.mp rfl
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨⟨added, kt⟩, hkt, hins, hkw⟩ := spec_imp_exists (insert_spec t.index
      (p.frame, p.expr, 0#usize) (alloc.vec.Vec.len t.places) h4 (fun _ => by omega))
    have hget := keyGet_inserted hins
    show (do
      let (_, kt) ← t.index.insert (p.frame, p.expr, 0#usize) (alloc.vec.Vec.len t.places)
      let v ← alloc.vec.Vec.push t.places p
      let r ← eval.query.table.Record.empty
      let v1 ← alloc.vec.Vec.push t.records r
      ok (alloc.vec.Vec.len t.places,
        ({ places := v, records := v1, index := kt } : eval.query.table.PlaceTable))) ⦃ _ ⦄
    rw [hkt, bind_ok]
    show (do
      let v ← alloc.vec.Vec.push t.places p
      let r ← eval.query.table.Record.empty
      let v1 ← alloc.vec.Vec.push t.records r
      ok (alloc.vec.Vec.len t.places,
        ({ places := v, records := v1, index := kt } : eval.query.table.PlaceTable))) ⦃ _ ⦄
    have hpl : t.places.val.length = ps.length := h1.length_eq
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec t.places p (by omega))
    rw [hv, bind_ok]
    obtain ⟨r0, hr0, hr0r⟩ := spec_imp_exists (record_empty_spec nodes heap (ps ++ [π]) ws)
    rw [hr0, bind_ok]
    obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec t.records r0
      (by omega))
    rw [hv1, bind_ok, spec_ok]
    have hold : keyGet t.index p.frame.val p.expr.val 0 = none := by
      cases hk : keyGet t.index p.frame.val p.expr.val 0 with
      | none => rfl
      | some i =>
        obtain ⟨-, p', hp', hpf, hpe⟩ := h6 _ _ _ _ hk
        have hpp : p' = p := place_ext hpf hpe
        subst hpp
        obtain ⟨π', hπ', hrep⟩ := Lists.forall₂_getElem?_left h1 hp'
        exact absurd (placeRep_eq hrep hp ▸ List.mem_of_getElem? hπ') hnot
    have hlv : (alloc.vec.Vec.len t.places).val = t.places.val.length := alloc.vec.Vec.len_val _
    have hz : (0#usize : Usize).val = 0 := by simp
    have hg : ∀ a b c, keyGet kt a b c = (keyGet t.index a b c).or
        (if p.frame.val = a ∧ p.expr.val = b ∧ 0 = c then some t.places.val.length else none) := by
      intro a b c
      have := hget a b c
      dsimp only at this
      rw [hz, hlv] at this
      exact this
    refine ⟨fun hm => absurd hm hnot, fun _ => ⟨by rw [hlv]; exact hpl,
      ⟨?_, ?_, ?_, hkw, ?_, ?_⟩, hvv, r0, hv1v, hr0r⟩⟩
    · dsimp only
      rw [hvv]; exact List.rel_append h1 (.cons hp .nil)
    · exact List.nodup_append.mpr ⟨h2, List.nodup_singleton _,
        fun x hx y hy hxy => by simp at hy; subst hy hxy; exact hnot hx⟩
    · dsimp only
      rw [hv1v]; simp [h3]
    · intro i q hq
      dsimp only at hq ⊢
      rw [hvv] at hq
      rw [hg]
      by_cases hi : i < t.places.val.length
      · rw [List.getElem?_append_left hi] at hq
        rw [h5 i q hq]
        rfl
      · rw [List.getElem?_append_right (by omega)] at hq
        have hi0 : i - t.places.val.length = 0 := by
          rcases Nat.lt_or_ge (i - t.places.val.length) 1 with h | h
          · omega
          · rw [List.getElem?_eq_none (by simp; omega)] at hq; simp at hq
        rw [hi0] at hq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq
        simp only [hold, Option.none_or, and_self, ↓reduceIte]
        congr 1
        omega
    · intro a b c i hi
      dsimp only at hi ⊢
      rw [hg] at hi
      rw [hvv]
      cases hk : keyGet t.index a b c with
      | some j =>
        rw [hk] at hi
        simp only [Option.some_or, Option.some.injEq] at hi
        subst hi
        obtain ⟨hc, q, hq, hqf, hqe⟩ := h6 _ _ _ _ hk
        refine ⟨hc, q, ?_, hqf, hqe⟩
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).1]
        exact hq
      | none =>
        rw [hk] at hi
        simp only [Option.none_or] at hi
        split at hi
        · rename_i hcond
          obtain ⟨hf, he, hc⟩ := hcond
          simp only [Option.some.injEq] at hi
          subst hi
          refine ⟨hc.symm, p, ?_, hf, he⟩
          simp
        · simp at hi

end Lemma.Link.QueryTable
