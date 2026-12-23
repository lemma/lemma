module
public import Proofs.Query.DirectOperators
public import Proofs.Query.DirectKeyOps

public import Proofs.Query.RustSearchWit
public import Proofs.Query.RustPlaceTable
public import Proofs.Query.WorldRepMono

/-! The places and sets of `astep.rs` that the search reads and
gathers.

- `SeenRep v t ps`: a vector of places, each once, with a table that finds each by its ids: the reads
  of `Gathered` (`seen`), the places of `distinct`, the missing places of `search`.
  `seen_insert_spec`: `KeyTable::insert` of the ids of a place with the length of the vector adds it
  exactly when it is new.
- `ReadRepsRep rr ps R`: the sets given to the abstract step (`ReadReps`) are the reps of the records
  `R` of the places `ps`. `readReps_rep_spec`, `readReps_has_spec`.
- `GatheredRep g a rs any`: what a search gathered. `gathered_new_spec`, `gathered_read_spec`,
  `gathered_into_result_spec`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Link.WorldMono (repRep_mono)

/-! ## Places, each once -/

/-- A vector of places stands for the places `ps`, each once, and the table finds each by its ids
(the key `(frame, expr, 0)`) at its position, and finds nothing else. -/
def SeenRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (v : List eval.outcome.Place)
    (t : eval.table.KeyTable) (ps : List Place) : Prop :=
  List.Forall₂ (PlaceRep nodes heap) v ps ∧ ps.Nodup ∧ WfKeyTable t ∧
    (∀ i (p : eval.outcome.Place), v[i]? = some p → keyGet t p.frame.val p.expr.val 0 = some i) ∧
    ∀ a b c i, keyGet t a b c = some i → c = 0 ∧
      ∃ p : eval.outcome.Place, v[i]? = some p ∧ p.frame.val = a ∧ p.expr.val = b

theorem seenRep_nil {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.table.KeyTable} (he : t.entries.val = []) (hw : WfKeyTable t) :
    SeenRep nodes heap [] t [] := by
  refine ⟨.nil, List.nodup_nil, hw, fun i p hp => by simp at hp, fun a b c i hi => ?_⟩
  obtain ⟨e, he', -⟩ := entry_of_keyGet (by rw [hi]; simp : keyGet t a b c ≠ none)
  rw [he] at he'
  simp at he'

theorem seenRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {v : List eval.outcome.Place} {t : eval.table.KeyTable}
    {ps : List Place} (h : SeenRep nodes heap v t ps) : SeenRep nodes heap' v t ps := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.imp fun _ _ hp => ⟨Lemma.Link.HeapSpec.heapExtends_frame hx hp.1, hp.2⟩, h2, h3, h4, h5⟩

/-- The table of a vector of places has no more entries than places. -/
theorem seenRep_entries {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {v : List eval.outcome.Place} {t : eval.table.KeyTable} {ps : List Place}
    (h : SeenRep nodes heap v t ps) : t.entries.val.length ≤ ps.length := by
  obtain ⟨h1, -, hw, -, h6⟩ := h
  have hsub : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) ⊆
      v.map fun p => (p.frame.val, p.expr.val, 0) := by
    intro k hk'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (keyGet_entry he)
    obtain ⟨hc, p, hp, hpf, hpe⟩ := h6 _ _ _ _ hi
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, by simp [hpf, hpe, hc]⟩
  have := (hw.1.subperm hsub).length_le
  simp only [List.length_map] at this
  rw [← h1.length_eq]
  exact this

/-- **Adding a place once** (`Gathered::read`, `distinct`, the missing places of `search`):
`KeyTable::insert` of the ids of a place with the length of the vector says whether the place is
new, and then the vector with it pushed stands for the places with it added. -/
theorem seen_insert_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {v : List eval.outcome.Place}
    {t : eval.table.KeyTable} {ps : List Place} (h : SeenRep nodes heap v t ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (n : Usize)
    (hnv : n.val = v.length) (hroom : ps.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t (p.frame, p.expr, 0#usize) n ⦃ r =>
      (π ∈ ps → r.1 = false ∧ r.2 = t) ∧
      (π ∉ ps → r.1 = true ∧ SeenRep nodes heap (v ++ [p]) r.2 (ps ++ [π])) ⦄ := by
  have hent := seenRep_entries h
  obtain ⟨h1, h2, h4, h5, h6⟩ := h
  have hlen : v.length = ps.length := h1.length_eq
  refine spec_mono (insert_spec t (p.frame, p.expr, 0#usize) n h4 (fun _ => by omega)) ?_
  rintro ⟨added, kt⟩ ⟨hins, hkw⟩
  have hget := keyGet_inserted hins
  have hz : (0#usize : Usize).val = 0 := by simp
  constructor
  · intro hin
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hin
    obtain ⟨p', hp', hrep⟩ := Lemma.Link.forall₂_getElem?' h1 hk
    obtain ⟨hf, he⟩ := Machine.placeRep_inj hn hw hrep hp
    have hkey : ∃ e ∈ t.entries.val, e.key = (p.frame, p.expr, 0#usize) := by
      have := h5 k p' hp'
      rw [hf, he] at this
      obtain ⟨e, he', e1, e2, e3⟩ := entry_of_keyGet (by rw [this]; simp :
        keyGet t p.frame.val p.expr.val 0 ≠ none)
      exact ⟨e, he', Prod.ext (usize_ext e1) (Prod.ext (usize_ext e2) (usize_ext (by rw [e3]; rfl)))⟩
    rcases hins with ⟨-, hno, -⟩ | ⟨ha, -, hkt⟩
    · obtain ⟨e, he', hek⟩ := hkey
      exact absurd hek (hno e he')
    · exact ⟨ha, hkt⟩
  · intro hnot
    have hold : keyGet t p.frame.val p.expr.val 0 = none := by
      cases hk : keyGet t p.frame.val p.expr.val 0 with
      | none => rfl
      | some i =>
        obtain ⟨-, p', hp', hpf, hpe⟩ := h6 _ _ _ _ hk
        have hpp : p' = p := place_ext hpf hpe
        subst hpp
        obtain ⟨π', hπ', hrep⟩ := Lemma.Ir.forall₂_getElem? h1 hp'
        exact absurd (Lemma.Link.Lists.placeFun hrep hp ▸ List.mem_of_getElem? hπ') hnot
    have hadded : added = true := by
      rcases hins with ⟨ha, -, -⟩ | ⟨-, ⟨e, he', hek⟩, -⟩
      · exact ha
      · have := TableSpec.keyGet_some_of_entry ⟨e, he', hek⟩
        simp only [hz] at this
        exact absurd hold this
    have hg : ∀ a b c, keyGet kt a b c = (keyGet t a b c).or
        (if p.frame.val = a ∧ p.expr.val = b ∧ 0 = c then some v.length else none) := by
      intro a b c
      have := hget a b c
      dsimp only at this
      rw [hz, hnv] at this
      exact this
    refine ⟨hadded, List.rel_append h1 (.cons hp .nil), ?_, hkw, ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨h2, List.nodup_singleton _,
        fun x hx y hy hxy => by simp at hy; subst hy hxy; exact hnot hx⟩
    · intro i q hq
      dsimp only
      rw [hg]
      by_cases hi : i < v.length
      · rw [List.getElem?_append_left hi] at hq
        rw [h5 i q hq]
        rfl
      · rw [List.getElem?_append_right (by omega)] at hq
        have hi0 : i - v.length = 0 := by
          rcases Nat.lt_or_ge (i - v.length) 1 with h | h
          · omega
          · rw [List.getElem?_eq_none (by simp; omega)] at hq; simp at hq
        rw [hi0] at hq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq
        simp only [hold, Option.none_or, and_self, ↓reduceIte]
        congr 1
        omega
    · intro a b c i hi
      dsimp only at hi
      rw [hg] at hi
      cases hk : keyGet t a b c with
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

/-! ## The sets given to the abstract step -/

/-- The sets given to the abstract step (`ReadReps`) are the reps of the records `R` of the places
`ps`, each once, found by their ids. -/
def ReadRepsRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec) : Prop :=
  SeenRep nodes heap rr.places.val rr.index ps ∧
    List.Forall₂ (fun r π => RepRep nodes heap r (R π).rep) rr.reps.val ps

/-- What `KeyTable::get` of the ids of a place finds in a vector of places, each once. -/
theorem seen_get_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {v : List eval.outcome.Place}
    {t : eval.table.KeyTable} {ps : List Place} (h : SeenRep nodes heap v t ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.table.KeyTable.get t (p.frame, p.expr, 0#usize) ⦃ r =>
      (r = none ↔ π ∉ ps) ∧ ∀ i, r = some i → ps[i.val]? = some π ⦄ := by
  obtain ⟨h1, h2, h4, h5, h6⟩ := h
  refine spec_mono (get_spec t (p.frame, p.expr, 0#usize) h4) ?_
  intro r hr
  have hr' : r.map (·.val) = keyGet t p.frame.val p.expr.val 0 := by simpa using hr
  cases r with
  | some i =>
    have hk : keyGet t p.frame.val p.expr.val 0 = some i.val := by rw [← hr']; rfl
    obtain ⟨-, p', hp', hpf, hpe⟩ := h6 _ _ _ _ hk
    have hpp : p' = p := place_ext hpf hpe
    subst hpp
    obtain ⟨π', hπ', hrep⟩ := Lemma.Ir.forall₂_getElem? h1 hp'
    have hππ : π' = π := Lemma.Link.Lists.placeFun hrep hp
    subst hππ
    refine ⟨⟨fun h => absurd h (by simp), fun h => absurd (List.mem_of_getElem? hπ') h⟩, ?_⟩
    intro j hj
    cases hj
    exact hπ'
  | none =>
    refine ⟨⟨fun _ hm => ?_, fun _ => rfl⟩, fun i hi => by cases hi⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
    obtain ⟨p', hp', hrep⟩ := Lemma.Link.forall₂_getElem?' h1 hk
    obtain ⟨hf, he⟩ := Machine.placeRep_inj hn hw hrep hp
    have := h5 k p' hp'
    rw [hf, he, ← hr'] at this
    simp at this

/-- **`ReadReps::rep`**: the rep of the record of a place given, none for a place not given. -/
theorem readReps_rep_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.query.astep.ReadReps.rep rr p ⦃ r =>
      (r = none ↔ π ∉ ps) ∧ ∀ x, r = some x → π ∈ ps ∧ RepRep nodes heap x (R π).rep ⦄ := by
  unfold eval.query.astep.ReadReps.rep
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (seen_get_spec hn hw h.1 hp)
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨⟨fun _ => hon.mp rfl, fun _ => trivial⟩, fun x hx => by cases hx⟩
  | some i =>
    have hi := hos i rfl
    obtain ⟨r, hr, hrr⟩ := Lemma.Link.forall₂_getElem?' h.2 hi
    show (do
      let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.query.table.Rep)
        rr.reps i
      ok (some r)) ⦃ _ ⦄
    rw [vec_index_ok hr, bind_ok, spec_ok]
    refine ⟨?_, ?_⟩
    · simp only [reduceCtorEq, false_iff, not_not]
      exact List.mem_of_getElem? hi
    intro x hx
    cases hx
    exact ⟨List.mem_of_getElem? hi, hrr⟩

/-- **`ReadReps::has`**: whether the place is given. -/
theorem readReps_has_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.query.astep.ReadReps.has rr p ⦃ b => b = true ↔ π ∈ ps ⦄ := by
  unfold eval.query.astep.ReadReps.has
  obtain ⟨o, ho, hon, -⟩ := spec_imp_exists (seen_get_spec hn hw h.1 hp)
  rw [ho, bind_ok, spec_ok]
  cases o with
  | none =>
    refine ⟨fun h => ?_, fun h => absurd h (hon.mp rfl)⟩
    simp [core.option.Option.is_some] at h
  | some i =>
    simp only [core.option.Option.is_some, Option.isSome_some, true_iff]
    by_contra hn'
    exact absurd (hon.mpr hn') (by simp)

theorem readRepsRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {rr : eval.query.astep.ReadReps} {ps : List Place}
    {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R) : ReadRepsRep nodes heap' rr ps R :=
  ⟨seenRep_mono hx h.1, h.2.imp fun _ _ hr => repRep_mono hx hr⟩

/-! ## What a search gathers -/

/-- What a search gathered: the rep `a`, the reads `rs` each once in the order first read, and the
flag `any`. -/
def GatheredRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (g : eval.query.astep.Gathered) (a : ARep) (rs : List Place) (any : Bool) : Prop :=
  RepRep nodes heap g.rep a ∧ SeenRep nodes heap g.reads.val g.seen rs ∧ g.any = any

theorem gatheredRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {g : eval.query.astep.Gathered} {a : ARep} {rs : List Place}
    {any : Bool} (h : GatheredRep nodes heap g a rs any) : GatheredRep nodes heap' g a rs any :=
  ⟨repRep_mono hx h.1, seenRep_mono hx h.2.1, h.2.2⟩

/-- **`Gathered::new`**: no outcome, no read. -/
theorem gathered_new_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Lemma.Link.QueryLists.directNew ⦃ g => GatheredRep nodes heap g ARep.empty [] false ⦄ := by
  rw [Lemma.Link.QueryTable.new_gathered]
  obtain ⟨r, hr, hrr⟩ := spec_imp_exists (rep_empty_spec nodes heap)
  rw [hr, bind_ok]
  obtain ⟨k, hk, hke, hkw⟩ := spec_imp_exists new_spec
  rw [hk, bind_ok, spec_ok]
  exact ⟨hrr, seenRep_nil hke hkw, rfl⟩

open Classical in
/-- **`Gathered::read`**: the place is added to the reads when it is new. -/
theorem gathered_read_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {g : eval.query.astep.Gathered} {a : ARep}
    {rs : List Place} {any : Bool} (h : GatheredRep nodes heap g a rs any)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hroom : rs.length + 2 ≤ Usize.max) :
    Lemma.Link.QueryLists.directRead g p ⦃ g' =>
      GatheredRep nodes heap g' a (if π ∈ rs then rs else rs ++ [π]) any ∧ g'.rep = g.rep ⦄ := by
  obtain ⟨hr, hs, hany⟩ := h
  have hl : g.reads.val.length = rs.length := hs.1.length_eq
  rw [Lemma.Link.QueryTable.gathered_read]
  obtain ⟨⟨b, kt⟩, hkt, hin, hnin⟩ := spec_imp_exists (seen_insert_spec hn hw hs hp
    (alloc.vec.Vec.len g.reads) (alloc.vec.Vec.len_val _) hroom)
  simp only [hkt, bind_ok]
  by_cases hm : π ∈ rs
  · obtain ⟨rfl, rfl⟩ := hin hm
    show (ok ({ rep := g.rep, reads := g.reads, seen := g.seen, any := g.any } :
      eval.query.astep.Gathered) : Result _) ⦃ _ ⦄
    simp only [hm, ↓reduceIte, spec_ok]
    exact ⟨⟨hr, hs, hany⟩, trivial⟩
  · obtain ⟨rfl, hs'⟩ := hnin hm
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec g.reads p
      (by rw [hl]; omega))
    show (do
      let v ← alloc.vec.Vec.push g.reads p
      ok ({ rep := g.rep, reads := v, seen := kt, any := g.any } : eval.query.astep.Gathered)) ⦃ _ ⦄
    simp only [↓reduceIte, hm, hv, bind_ok, spec_ok]
    refine ⟨⟨hr, ?_, hany⟩, trivial⟩
    show SeenRep nodes heap v.val kt (rs ++ [π])
    rw [hvv]
    exact hs'

/-- **`Gathered::into_result`**: the rep and the reads. -/
theorem gathered_into_result_spec (g : eval.query.astep.Gathered) :
    eval.query.astep.Gathered.into_result g ⦃ r => r.rep = g.rep ∧ r.reads = g.reads ⦄ := by
  unfold eval.query.astep.Gathered.into_result
  rw [spec_ok]
  exact ⟨rfl, rfl⟩

end Lemma.Link.QuerySearch
