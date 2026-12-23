module
public import Proofs.Machine.Parts
public import Proofs.Machine.Reps
public import Proofs.Table.Insert
public import Proofs.Table.Slots

/-! The tables of keys of the sweep (`engine/src/core/eval/machine.rs`): a
`KeyTable` that holds the keys of a list of places or of ids, each once, in the order they were
added (`TableHolds`); `KeyTable::insert` adds a key that it does not hold (`tableHolds_insert`),
and `PlaceSet::try_add` adds a place that it does not have (`placeSet_add_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The key of a place in a table: (frame, expression, 0). -/
def placeKey (p : eval.outcome.Place) : Usize × Usize × Usize := (p.frame, p.expr, 0#usize)

/-- The key of an id in a table: (id, 0, 0). -/
def idKey (y : Usize) : Usize × Usize × Usize := (y, 0#usize, 0#usize)

/-- A table of keys is well formed and holds the keys `ks`, in order. -/
def TableHolds (t : eval.table.KeyTable) (ks : List (Usize × Usize × Usize)) : Prop :=
  WfKeyTable t ∧ t.entries.val.map (·.key) = ks

/-- A table of keys holds the ids `l`, in order. -/
def IdsRep (t : eval.table.KeyTable) (l : List Usize) : Prop := TableHolds t (l.map idKey)

/-- A set of places holds the places `ps` of the Lean, in order: its places stand for them, its
table holds their keys, and the index of its table has at most 16 slots or four times its entries
(`KeyTable::insert`). -/
def PlaceSetRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (s : eval.machine.PlaceSet)
    (ps : List Place) : Prop :=
  List.Forall₂ (PlaceRep nodes heap) s.places.val ps ∧ TableHolds s.index (s.places.val.map placeKey) ∧
    s.index.slots.val.length ≤ max 16 (4 * s.index.entries.val.length)

theorem tableHolds_length {t : eval.table.KeyTable} {ks : List (Usize × Usize × Usize)}
    (h : TableHolds t ks) : t.entries.val.length = ks.length := by
  rw [← h.2, List.length_map]

/-- A new table holds no keys. -/
theorem tableHolds_new : eval.table.KeyTable.new ⦃ t => TableHolds t [] ⦄ := by
  refine spec_mono TableSpec.new_spec ?_
  rintro t ⟨he, hw⟩
  exact ⟨hw, by rw [he]; rfl⟩

/-- `KeyTable::insert` adds a key that the table does not hold, after its keys, and keeps a table
that holds it. -/
theorem tableHolds_insert (t : eval.table.KeyTable) (ks : List (Usize × Usize × Usize))
    (key : Usize × Usize × Usize) (h : TableHolds t ks)
    (hroom : key ∉ ks → ks.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t key 0#usize ⦃ r =>
      (r.1 = true ∧ key ∉ ks ∧ TableHolds r.2 (ks ++ [key]) ∧
        Lemma.Bytes.SlotsAdd t.entries.val.length t.slots.val.length r.2.slots.val.length) ∨
      (r.1 = false ∧ key ∈ ks ∧ r.2 = t) ⦄ := by
  have hlen := tableHolds_length h
  refine spec_mono (Lemma.Bytes.insert_slots_spec t key 0#usize h.1 (fun hne => ?_)) ?_
  · have hk : key ∉ ks := by
      rw [← h.2]
      intro hm
      obtain ⟨e, he, hek⟩ := List.mem_map.mp hm
      exact hne e he hek
    have := hroom hk
    omega
  · rintro ⟨added, t'⟩ ⟨hins, hw', hsa⟩
    rcases hins with ⟨rfl, hne, he'⟩ | ⟨rfl, ⟨e, he, hek⟩, rfl⟩
    · refine Or.inl ⟨rfl, ?_, ⟨hw', ?_⟩, hsa rfl⟩
      · rw [← h.2]
        intro hm
        obtain ⟨e, he, hek⟩ := List.mem_map.mp hm
        exact hne e he hek
      · rw [he', List.map_append, h.2]
        rfl
    · refine Or.inr ⟨rfl, ?_, rfl⟩
      rw [← h.2]
      exact List.mem_map.mpr ⟨e, he, hek⟩

theorem idKey_mem {l : List Usize} {y : Usize} : idKey y ∈ l.map idKey ↔ y ∈ l := by
  constructor
  · intro hm
    obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
    simp only [idKey, Prod.mk.injEq, and_true] at hzy
    exact hzy ▸ hz
  · intro hm
    exact List.mem_map.mpr ⟨y, hm, rfl⟩

/-- A new table holds no ids. -/
theorem idsRep_new : eval.table.KeyTable.new ⦃ t => IdsRep t [] ∧ t.slots.val.length = 16 ⦄ :=
  spec_mono Lemma.Bytes.table_new_slots_spec fun _ ⟨he, hw, hs⟩ =>
    ⟨⟨hw, by rw [he]; rfl⟩, hs⟩

/-- `KeyTable::insert` of the key of an id: whether the id is new, and the ids after. -/
theorem idsRep_insert (t : eval.table.KeyTable) (l : List Usize) (y : Usize) (h : IdsRep t l)
    (hroom : y ∉ l → l.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t (y, 0#usize, 0#usize) 0#usize ⦃ r =>
      (r.1 = true ∧ y ∉ l ∧ IdsRep r.2 (l ++ [y]) ∧
        Lemma.Bytes.SlotsAdd t.entries.val.length t.slots.val.length r.2.slots.val.length) ∨
      (r.1 = false ∧ y ∈ l ∧ r.2 = t) ⦄ := by
  refine spec_mono (tableHolds_insert t (l.map idKey) (idKey y) h (fun hn => by
    have := hroom (fun hm => hn (idKey_mem.mpr hm))
    simpa using this)) ?_
  rintro r (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · refine Or.inl ⟨h1, fun hm => h2 (idKey_mem.mpr hm), ?_, h4⟩
    unfold IdsRep
    rw [List.map_append]
    exact h3
  · exact Or.inr ⟨h1, idKey_mem.mp h2, h3⟩

/-- The key of a place is the key of one of the places `rs` exactly when the place of the Lean is
one of theirs. -/
theorem placeKey_mem {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rs : List eval.outcome.Place}
    {ps : List Place} (hrs : List.Forall₂ (PlaceRep nodes heap) rs ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    placeKey p ∈ rs.map placeKey ↔ π ∈ ps := by
  constructor
  · intro hm
    obtain ⟨q, hq, hqk⟩ := List.mem_map.mp hm
    have hqp : q = p := by
      obtain ⟨qf, qe⟩ := q
      obtain ⟨pf, pe⟩ := p
      simp only [placeKey, Prod.mk.injEq, and_true] at hqk
      obtain ⟨rfl, rfl⟩ := hqk
      rfl
    subst hqp
    clear hm hqk
    induction hrs with
    | nil => simp at hq
    | cons hr _ ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (placeFun hr hp) ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hq)
  · intro hm
    induction hrs with
    | nil => simp at hm
    | @cons q x _ _ hr _ ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨h1, h2⟩ := placeRep_inj hn hw hr hp
        refine List.mem_map.mpr ⟨q, List.mem_cons_self, ?_⟩
        simp only [placeKey, h1, h2]
      · exact List.mem_cons_of_mem _ (ih hm)

/-- `KeyTable::insert` of the key of a place: whether the place is new, and the places after. -/
theorem places_insert_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (t : eval.table.KeyTable)
    {rs : List eval.outcome.Place} {ps : List Place}
    (hrs : List.Forall₂ (PlaceRep nodes heap) rs ps) (ht : TableHolds t (rs.map placeKey))
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hroom : π ∉ ps → ps.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t (p.frame, p.expr, 0#usize) 0#usize ⦃ r =>
      (r.1 = true ∧ π ∉ ps ∧ TableHolds r.2 ((rs ++ [p]).map placeKey) ∧
        Lemma.Bytes.SlotsAdd t.entries.val.length t.slots.val.length r.2.slots.val.length) ∨
      (r.1 = false ∧ π ∈ ps ∧ r.2 = t) ⦄ := by
  have hkm := placeKey_mem hn hw hrs hp
  have hl : (rs.map placeKey).length = ps.length := by
    rw [List.length_map]; exact List.Forall₂.length_eq hrs
  refine spec_mono (tableHolds_insert t (rs.map placeKey) (placeKey p) ht (fun hn' => by
    have := hroom (fun hm => hn' (hkm.mpr hm))
    omega)) ?_
  rintro r (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · refine Or.inl ⟨h1, fun hm => h2 (hkm.mpr hm), ?_, h4⟩
    rw [List.map_append]
    exact h3
  · exact Or.inr ⟨h1, hkm.mp h2, h3⟩

/-- A new set of places has none. -/
theorem placeSet_new_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.table.KeyTable.new ⦃ t =>
      PlaceSetRep nodes heap ⟨alloc.vec.Vec.new eval.outcome.Place,t⟩ [] ⦄ := by
  obtain ⟨kt,call,hkt0,hkw,hks⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  rw [call]
  exact (spec_ok _).mpr ⟨by simp [alloc.vec.Vec.new], ⟨hkw, by simp [hkt0, alloc.vec.Vec.new]⟩, by
    dsimp only; omega⟩

open plan.occurrences.Direct.Insts in
/-- Specialise insertion to the granting writer and project its success.
The room proof below rules out the failure branch. -/
def directAdd (s : eval.machine.PlaceSet) (p : eval.outcome.Place) :
    Result (Bool × eval.machine.PlaceSet) := do
  let (result, updated, _) ← eval.machine.PlaceSet.try_add Lemma_irEvalTableIndexBuffer
    (Lemma_irPlanTypingSlot eval.outcome.Place) s p ()
  match result with
  | .Ok added => ok (added, updated)
  | .Err _ => fail .panic

/-- `PlaceSet::try_add`: a place that the set has keeps the set; a new place is added after its
places. -/
theorem placeSet_add_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {s : eval.machine.PlaceSet} {ps : List Place}
    (hs : PlaceSetRep nodes heap s ps) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hroom : π ∉ ps → ps.length + 2 ≤ Usize.max) :
    directAdd s p ⦃ r =>
      (r.2 = s ∧ π ∈ ps) ∨
      (r.2.places.val = s.places.val ++ [p] ∧ π ∉ ps ∧ PlaceSetRep nodes heap r.2 (ps ++ [π])) ⦄ := by
  unfold directAdd
  have hl : s.places.val.length = ps.length := List.Forall₂.length_eq hs.1
  obtain ⟨⟨added,kt⟩,call,hins⟩ := spec_imp_exists
    (places_insert_spec hn hw s.index hs.1 hs.2.1 hp hroom)
  simp only [eval.machine.PlaceSet.try_add,
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
    call, core.result.Result.Insts.CoreOpsTry.branch, uncurry, bind_ok]
  rcases hins with ⟨rfl, hout, hkt, hsa⟩ | ⟨rfl, hin, rfl⟩
  · simp only [ite_true]
    have hroom' := hroom hout
    obtain ⟨v,put,hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec s.places p (by omega))
    simp only [put, bind_ok, uncurry, spec_ok]
    have hke : kt.entries.val.length = s.index.entries.val.length + 1 := by
      rw [tableHolds_length hkt, tableHolds_length hs.2.1]; simp
    refine Or.inr ⟨hv, hout, ?_, ?_, ?_⟩
    · rw [hv]
      exact List.rel_append hs.1 (List.Forall₂.cons hp List.Forall₂.nil)
    · rw [hv]
      exact hkt
    · dsimp only
      rw [hke]
      exact hsa.up hs.2.2
  · simp only [Bool.false_eq_true, ite_false, bind_ok, uncurry, spec_ok]
    exact Or.inl ⟨by simp, hin⟩

/-- A set of places stands for its places in a heap that extends the heap. -/
theorem placeSetRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') {s : eval.machine.PlaceSet} {ps : List Place}
    (hs : PlaceSetRep nodes heap s ps) : PlaceSetRep nodes heap' s ps :=
  ⟨Lists.placesMono hext hs.1, hs.2⟩

end Lemma.Machine
