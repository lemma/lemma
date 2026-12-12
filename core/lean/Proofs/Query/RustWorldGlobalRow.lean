module
public import Proofs.Query.RustWorldGlobalRead

/-! Part C9d of goal 5: the rows of one element of a list that a walk of `world.rs` keeps
(`rows_of_element`), with the ids of places (`World::id`, `insert_id`) it adds to the reads. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## Ids of places -/

/-- A set of ids of places of the table `ps`. -/
def ReadsOk (ps : List Place) (s : eval.query.table.IdSet) : Prop :=
  ∃ xs, IdSetRep s xs ∧ ∀ x ∈ xs, x < ps.length

theorem readsOk_mono {ps ps' : List Place} (hp : ps <+: ps') {s : eval.query.table.IdSet}
    (h : ReadsOk ps s) : ReadsOk ps' s := by
  obtain ⟨xs, hs, hl⟩ := h
  exact ⟨xs, hs, fun x hx => lt_of_lt_of_le (hl x hx) hp.length_le⟩

theorem readsOk_length {ps : List Place} {s : eval.query.table.IdSet} {xs : List Nat}
    (hs : IdSetRep s xs) (hl : ∀ x ∈ xs, x < ps.length) : xs.length ≤ ps.length :=
  nodup_length_le hs.2.1 hl

/-- **`World::id`** in the walk. -/
theorem id_walk {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) (hroom : ps.length + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', Stp nodes w wid T W heap ps r.2 heap ps' ∧
      ps'[r.1.val]? = some π ∧ ps'.length ≤ ps.length + 1 ∧
      load r.2 heap ps' ≤ load W heap ps + 1 ⦄ := by
  refine spec_mono (world_id_spec hwe hw h hp hroom) ?_
  rintro ⟨id, W1⟩ ⟨ps1, hps1, hid, h1, hpad, hpre⟩
  have hl : ps1.length ≤ ps.length + 1 := by
    rcases hps1 with e | ⟨-, e⟩ <;> subst e <;> simp
  obtain ⟨t, cc, ss, ff, wt, aa, e, -⟩ := _root_.id hpad
  dsimp only at e
  subst e
  refine ⟨ps1, ⟨heapExtends_refl _, hw, rfl, keepsR_padded hpad, rfl, rfl, hpre, h1⟩, hid, hl, ?_⟩
  unfold load
  dsimp only
  omega

/-- The wrapper adds the index returned by this lookup to the read set. Any
invariant of the lookup carries through, including the origins of its older slots. -/
theorem insert_id_of_lookup {W : eval.query.world.World} {p : eval.outcome.Place}
    {s : eval.query.table.IdSet} {xs : List Nat} (hs : IdSetRep s xs)
    (room : xs.length + 2 ≤ Usize.max) {Q : Usize × eval.query.world.World → Prop}
    (lookup : eval.query.world.World.id W p ⦃ Q ⦄) :
    eval.query.world.World.insert_id W p s ⦃ r => ∃ j : Usize, Q (j,r.1) ∧
      IdSetRep r.2 (if j.val ∈ xs then xs else xs ++ [j.val]) ⦄ := by
  unfold eval.query.world.World.insert_id
  refine spec_bind lookup ?_
  rintro ⟨j,W'⟩ found
  refine spec_bind (idSet_insert_spec hs j room) ?_
  rintro ⟨b,s'⟩ ⟨-,inserted⟩
  exact (spec_ok _).mpr ⟨j,found,inserted⟩

/-- **`World::insert_id`** in the walk: the id of the place joins the set. -/
theorem insert_id_walk {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) {s : eval.query.table.IdSet} (hs : ReadsOk ps s)
    (hroom : ps.length + 3 ≤ Usize.max) :
    eval.query.world.World.insert_id W p s ⦃ r => ∃ ps', Stp nodes w wid T W heap ps r.1 heap ps' ∧
      ReadsOk ps' r.2 ∧ load r.1 heap ps' ≤ load W heap ps + 1 ∧
      ∃ i xs xs', IdSetRep s xs ∧ IdSetRep r.2 xs' ∧ ps'[i]? = some π ∧
        (∀ x, x ∈ xs' ↔ x ∈ xs ∨ x = i) ⦄ := by
  obtain ⟨xs, hxs, hxl⟩ := hs
  have hxlen := readsOk_length hxs hxl
  refine spec_mono (insert_id_of_lookup hxs (by omega) (id_walk hwe hw h hp (by omega))) ?_
  rintro ⟨W1,s1⟩ ⟨id,⟨ps1,hst,hid,hl1,hload⟩,hs1⟩
  refine ⟨ps1, hst, ⟨_, hs1, fun x hx => ?_⟩, hload, id.val, xs, _, hxs, hs1, hid,
    fun x => ?_⟩
  · have hidl : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid).1
    split at hx
    · exact lt_of_lt_of_le (hxl x hx) hst.pre.length_le
    · rcases List.mem_append.mp hx with hx | hx
      · exact lt_of_lt_of_le (hxl x hx) hst.pre.length_le
      · simp at hx; omega
  · split
    · rename_i hm
      constructor
      · exact Or.inl
      · rintro (hx | rfl)
        · exact hx
        · exact hm
    · simp

/-! ## The places a set of ids holds -/

/-- The ids of a set. -/
def idsOf (s : eval.query.table.IdSet) : List Nat := s.items.val.map (·.val)

theorem idsOf_eq {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs) : idsOf s = xs :=
  h.1

/-- A place of the table `ps` whose id a set holds. -/
def Holds (ps : List Place) (s : eval.query.table.IdSet) (ρ : Place) : Prop :=
  ∃ i ∈ idsOf s, ps[i]? = some ρ

theorem holds_mono {ps ps' : List Place} (hp : ps <+: ps') {s : eval.query.table.IdSet}
    {ρ : Place} (h : Holds ps s ρ) : Holds ps' s ρ := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨i, hi, getElem?_of_prefix hp e⟩

theorem holds_back {ps ps' : List Place} (hp : ps <+: ps') {s : eval.query.table.IdSet}
    (hs : ReadsOk ps s) {ρ : Place} (h : Holds ps' s ρ) : Holds ps s ρ := by
  obtain ⟨i, hi, e⟩ := h
  obtain ⟨xs, hxs, hxl⟩ := hs
  rw [idsOf_eq hxs] at hi
  have hil := hxl i hi
  obtain ⟨y, hy⟩ : ∃ y, ps[i]? = some y := ⟨_, List.getElem?_eq_getElem hil⟩
  rw [getElem?_of_prefix hp hy] at e
  exact ⟨i, by rw [idsOf_eq hxs]; exact hi, e ▸ hy⟩

theorem holds_iff {ps ps' : List Place} (hp : ps <+: ps') {s : eval.query.table.IdSet}
    (hs : ReadsOk ps s) {ρ : Place} : Holds ps' s ρ ↔ Holds ps s ρ :=
  ⟨holds_back hp hs, holds_mono hp⟩

/-- A set whose ids are those of two sets holds the places of both. -/
theorem holds_union {ps : List Place} {s a b : eval.query.table.IdSet}
    (h : ∀ x, x ∈ idsOf s ↔ x ∈ idsOf a ∨ x ∈ idsOf b) {ρ : Place} :
    Holds ps s ρ ↔ Holds ps a ρ ∨ Holds ps b ρ := by
  constructor
  · rintro ⟨i, hi, e⟩
    rcases (h i).mp hi with hi | hi
    · exact Or.inl ⟨i, hi, e⟩
    · exact Or.inr ⟨i, hi, e⟩
  · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩)
    · exact ⟨i, (h i).mpr (Or.inl hi), e⟩
    · exact ⟨i, (h i).mpr (Or.inr hi), e⟩

/-- A set whose ids are those of a set and one more holds the places of the set and the place of
that id. -/
theorem holds_insert {ps : List Place} {s a : eval.query.table.IdSet} {j : Nat} {π : Place}
    (h : ∀ x, x ∈ idsOf s ↔ x ∈ idsOf a ∨ x = j) (hj : ps[j]? = some π) {ρ : Place} :
    Holds ps s ρ ↔ Holds ps a ρ ∨ ρ = π := by
  constructor
  · rintro ⟨i, hi, e⟩
    rcases (h i).mp hi with hi | rfl
    · exact Or.inl ⟨i, hi, e⟩
    · rw [hj] at e
      cases e
      exact Or.inr rfl
  · rintro (⟨i, hi, e⟩ | rfl)
    · exact ⟨i, (h i).mpr (Or.inl hi), e⟩
    · exact ⟨j, (h j).mpr (Or.inr rfl), hj⟩

theorem holds_empty {ps : List Place} {s : eval.query.table.IdSet} (h : IdSetRep s [])
    (ρ : Place) : ¬ Holds ps s ρ := by
  rintro ⟨i, hi, -⟩
  rw [idsOf_eq h] at hi
  cases hi

/-- A copy holds the places of the set. -/
theorem holds_copy {ps : List Place} {s r : eval.query.table.IdSet} {xs : List Nat}
    (hs : IdSetRep s xs) (hr : IdSetRep r xs) {ρ : Place} : Holds ps r ρ ↔ Holds ps s ρ := by
  unfold Holds
  rw [idsOf_eq hs, idsOf_eq hr]

/-- `IdSet::insert` of the id of a place: the places of the set and that place. -/
theorem holds_ins {ps : List Place} {s r : eval.query.table.IdSet} {xs : List Nat} {j : Nat}
    {π : Place} (hs : IdSetRep s xs) (hr : IdSetRep r (if j ∈ xs then xs else xs ++ [j]))
    (hj : ps[j]? = some π) {ρ : Place} : Holds ps r ρ ↔ Holds ps s ρ ∨ ρ = π := by
  refine holds_insert (fun x => ?_) hj
  rw [idsOf_eq hr, idsOf_eq hs]
  split
  · rename_i hm
    constructor
    · exact Or.inl
    · rintro (hx | rfl)
      · exact hx
      · exact hm
  · simp

/-- `IdSet::insert_all`: the places of both sets. -/
theorem holds_idUnion {ps : List Place} {a b r : eval.query.table.IdSet} {xs ys : List Nat}
    (ha : IdSetRep a xs) (hb : IdSetRep b ys) (hr : IdSetRep r (idUnion xs ys)) {ρ : Place} :
    Holds ps r ρ ↔ Holds ps a ρ ∨ Holds ps b ρ :=
  holds_union (fun x => by rw [idsOf_eq hr, idsOf_eq ha, idsOf_eq hb, mem_idUnion])

end Lemma.Link.QueryWorld
