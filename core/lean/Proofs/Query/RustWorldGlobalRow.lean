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
  refine ⟨ps1, ⟨heapExtends_refl _, hw, rfl, keeps_padded hpad, rfl, rfl, hpre, h1⟩, hid, hl, ?_⟩
  unfold load
  dsimp only
  omega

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
  unfold eval.query.world.World.insert_id
  step with id_walk hwe hw h hp (by omega) as ⟨id, W1, ps1, hst, hid, hl1, hload⟩
  step with idSet_insert_spec hxs id (by omega) as ⟨b, s1, -, hs1⟩
  refine (spec_ok _).mpr ⟨ps1, hst, ⟨_, hs1, fun x hx => ?_⟩, hload, id.val, xs, _, hxs, hs1, hid,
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

end Lemma.Link.QueryWorld
