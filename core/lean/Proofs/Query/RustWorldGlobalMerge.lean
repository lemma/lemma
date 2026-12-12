module
public import Proofs.Machine.History
public import Proofs.Query.RustWorldGlobalRow

/-! Part C9d of goal 5: `World::merge` of `world.rs`, the instances reached that a step of a walk
keeps, one per instance, with an index from the instance to its state. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-- The instances of states. -/
def insts (L : List eval.query.world.Reached) : List Nat := L.map (·.«instance».val)

/-- The index of states: `(instance, 0, 0)` to the position of its state, and nothing else. -/
def IndexOk (L : List eval.query.world.Reached) (index : eval.table.KeyTable) : Prop :=
  WfKeyTable index ∧ index.entries.val.length = L.length ∧
  (∀ k s, L[k]? = some s → keyGet index s.«instance».val 0 0 = some k) ∧
  ∀ a b c v, keyGet index a b c = some v → b = 0 ∧ c = 0 ∧
    ∃ s, L[v]? = some s ∧ s.«instance».val = a

/-- Every state reads places of the table. -/
def ReadsAll (ps : List Place) (L : List eval.query.world.Reached) : Prop :=
  ∀ s ∈ L, ReadsOk ps s.reads

theorem readsAll_mono {ps ps' : List Place} (hp : ps <+: ps') {L : List eval.query.world.Reached}
    (h : ReadsAll ps L) : ReadsAll ps' L := fun s hs => readsOk_mono hp (h s hs)

theorem indexOk_new {t : eval.table.KeyTable} (he : t.entries.val = []) (hw : WfKeyTable t) :
    IndexOk [] t :=
  ⟨hw, by simp [he], fun k s h => by simp at h, fun a b c v h => by
    rw [keyGet_nil he] at h; cases h⟩

/-- The states of an index are of distinct instances. -/
theorem indexOk_nodup {L : List eval.query.world.Reached} {index : eval.table.KeyTable}
    (h : IndexOk L index) : (insts L).Nodup := by
  unfold insts
  rw [List.nodup_iff_injective_get]
  intro i j hij
  simp only [List.get_eq_getElem, List.getElem_map] at hij
  have hi := h.2.2.1 i.val (L[i.val]'(by simpa using i.isLt)) (List.getElem?_eq_getElem _)
  have hj := h.2.2.1 j.val (L[j.val]'(by simpa using j.isLt)) (List.getElem?_eq_getElem _)
  rw [hij] at hi
  rw [hi] at hj
  exact Fin.ext (by simpa using hj)

theorem mem_insts {L : List eval.query.world.Reached} {x : Nat} :
    x ∈ insts L ↔ ∃ s ∈ L, s.«instance».val = x := by
  simp [insts]

/-- An instance with no entry in the index has no state. -/
theorem indexOk_none {L : List eval.query.world.Reached} {index : eval.table.KeyTable}
    (h : IndexOk L index) {a : Nat} (hn : keyGet index a 0 0 = none) : a ∉ insts L := by
  intro ha
  obtain ⟨s, hs, rfl⟩ := mem_insts.mp ha
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
  rw [h.2.2.1 k s hk] at hn
  cases hn

/-- A key with no value in a table has no entry. -/
theorem keyGet_none_entries {t : eval.table.KeyTable} {key : Usize × Usize × Usize}
    (hn : keyGet t key.1.val key.2.1.val key.2.2.val = none) : ∀ e ∈ t.entries.val, e.key ≠ key := by
  intro e he hek
  rw [keyGet_eq, Option.map_eq_none_iff, List.find?_eq_none] at hn
  have := hn e he
  subst hek
  simp [keyIs] at this

/-- The places that the states of the instance cell `a` read, together. -/
def RdI (ps : List Place) (L : List eval.query.world.Reached) (a : Nat) (ρ : Place) : Prop :=
  ∃ x ∈ L, x.«instance».val = a ∧ Holds ps x.reads ρ

theorem rdI_append {ps : List Place} {L M : List eval.query.world.Reached} {a : Nat} {ρ : Place} :
    RdI ps (L ++ M) a ρ ↔ RdI ps L a ρ ∨ RdI ps M a ρ := by
  unfold RdI
  simp only [List.mem_append]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Or.inl hx, h⟩
    · exact ⟨x, Or.inr hx, h⟩

theorem rdI_single {ps : List Place} {x : eval.query.world.Reached} {a : Nat} {ρ : Place} :
    RdI ps [x] a ρ ↔ x.«instance».val = a ∧ Holds ps x.reads ρ := by
  unfold RdI
  simp

theorem rdI_nil {ps : List Place} {a : Nat} {ρ : Place} : ¬ RdI ps [] a ρ := by
  rintro ⟨x, hx, -⟩
  cases hx

theorem rdI_iff {ps ps' : List Place} (hp : ps <+: ps') {L : List eval.query.world.Reached}
    (h : ReadsAll ps L) {a : Nat} {ρ : Place} : RdI ps' L a ρ ↔ RdI ps L a ρ := by
  constructor
  · rintro ⟨x, hx, ha, hh⟩
    exact ⟨x, hx, ha, holds_back hp (h x hx) hh⟩
  · rintro ⟨x, hx, ha, hh⟩
    exact ⟨x, hx, ha, holds_mono hp hh⟩

/-- A state of the list whose reads joined those of another state of its instance. -/
theorem rdI_set {ps : List Place} {L : List eval.query.world.Reached} {k : Nat}
    {s1 r : eval.query.world.Reached} (hk : L[k]? = some s1) {is : eval.query.table.IdSet}
    (hu : ∀ x, x ∈ idsOf is ↔ x ∈ idsOf s1.reads ∨ x ∈ idsOf r.reads) {a : Nat} {ρ : Place} :
    RdI ps (L.set k { s1 with reads := is }) a ρ ↔
      RdI ps L a ρ ∨ (s1.«instance».val = a ∧ Holds ps r.reads ρ) := by
  have hkl : k < L.length := (List.getElem?_eq_some_iff.mp hk).1
  have hmem : ({ s1 with reads := is } : eval.query.world.Reached) ∈ L.set k { s1 with reads := is } :=
    List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_set_self hkl]⟩
  constructor
  · rintro ⟨x, hx, ha, hh⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact Or.inl ⟨x, hx, ha, hh⟩
    · rcases (holds_union hu).mp hh with hh | hh
      · exact Or.inl ⟨s1, List.mem_of_getElem? hk, ha, hh⟩
      · exact Or.inr ⟨ha, hh⟩
  · rintro (⟨x, hx, ha, hh⟩ | ⟨ha, hh⟩)
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      by_cases hjk : j = k
      · subst hjk
        rw [hk] at hj
        cases hj
        exact ⟨_, hmem, ha, (holds_union hu).mpr (Or.inl hh)⟩
      · exact ⟨x, List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hj⟩,
          ha, hh⟩
    · exact ⟨_, hmem, ha, (holds_union hu).mpr (Or.inr hh)⟩

/-- In states of distinct instances, a state reads what all states of its instance read. -/
theorem holds_of_index {ps : List Place} {L : List eval.query.world.Reached}
    {idx : eval.table.KeyTable} (hI : IndexOk L idx) {x : eval.query.world.Reached} (hx : x ∈ L)
    {ρ : Place} : Holds ps x.reads ρ ↔ RdI ps L x.«instance».val ρ := by
  constructor
  · intro h
    exact ⟨x, hx, rfl, h⟩
  · rintro ⟨y, hy, ha, hh⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
    have h1 := hI.2.2.1 i x hi
    have h2 := hI.2.2.1 j y hj
    rw [ha, h1] at h2
    cases h2
    rw [hi] at hj
    cases hj
    exact hh

/-- The invariant of the loop of `merge`. -/
def MergeInv (ps : List Place) (into0 add : List eval.query.world.Reached)
    (q : alloc.vec.Vec eval.query.world.Reached × eval.table.KeyTable × Usize) : Prop :=
  q.2.2.val ≤ add.length ∧ IndexOk q.1.val q.2.1 ∧ ReadsAll ps q.1.val ∧
    (∀ x, x ∈ insts q.1.val ↔ x ∈ insts into0 ∨ x ∈ insts (add.take q.2.2.val)) ∧
    q.1.val.length ≤ into0.length + q.2.2.val ∧
    ∀ a ρ, RdI ps q.1.val a ρ ↔ RdI ps into0 a ρ ∨ RdI ps (add.take q.2.2.val) a ρ

theorem invariantHistory {S T : Type} (measure : S → Nat) (inv : S → Prop)
    (post : T → Prop) (body : S → Result (ControlFlow S T)) (start : S)
    (step : ∀ s, inv s → body s ⦃ r => match r with
        | .done t => post t
        | .cont u => inv u ∧ measure u < measure s ⦄)
    (init : inv start) :
    loop body start ⦃ t => Lemma.Machine.History body (fun z _ => inv z) start t ∧ post t ⦄ :=
  Lemma.Machine.history measure inv post body _ start
    (fun s h => spec_mono (step s h) (fun _ valid => ⟨h,valid⟩)) init

/-- **`World::merge`**: the states of both lists, one per instance, each reading places of the
table, the states of an instance reading together what those of both lists read. -/
theorem merge_trace {ps : List Place} (into : alloc.vec.Vec eval.query.world.Reached)
    (index : eval.table.KeyTable) (add : alloc.vec.Vec eval.query.world.Reached)
    (hI : IndexOk into.val index) (hr : ReadsAll ps into.val) (ha : ReadsAll ps add.val)
    (hroom : into.val.length + add.val.length + 2 * ps.length + 2 ≤ Usize.max) :
    eval.query.world.World.merge into index add ⦃ r =>
      Lemma.Machine.History (fun (v,t,k) => eval.query.world.World.merge_loop.body add v t k)
        (fun z _ => MergeInv ps into.val add.val z) (into,index,0#usize) r ∧
      IndexOk r.1.val r.2 ∧ ReadsAll ps r.1.val ∧
      (∀ x, x ∈ insts r.1.val ↔ x ∈ insts into.val ∨ x ∈ insts add.val) ∧
      r.1.val.length ≤ into.val.length + add.val.length ∧
      ∀ a ρ, RdI ps r.1.val a ρ ↔ RdI ps into.val a ρ ∨ RdI ps add.val a ρ ⦄ := by
  unfold eval.query.world.World.merge eval.query.world.World.merge_loop
  apply invariantHistory
    (measure := fun q : alloc.vec.Vec eval.query.world.Reached × eval.table.KeyTable × Usize =>
      add.val.length + 1 - q.2.2.val)
    (inv := MergeInv ps into.val add.val)
  · rintro ⟨cur, idx, i⟩ ⟨hi, hix, hrs, hset, hlen, hrd⟩
    dsimp only at hi hix hrs hset hlen hrd ⊢
    unfold eval.query.world.World.merge_loop.body
    by_cases hlt : i < alloc.vec.Vec.len add
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < add.val.length := by simpa using hlt
      obtain ⟨r, hget⟩ : ∃ r, add.val[i.val]? = some r := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hget, bind_ok]
      have hrr : ReadsOk ps r.reads := ha r (List.mem_of_getElem? hget)
      obtain ⟨xs, hxs, hxl⟩ := hrr
      have hxlen := readsOk_length hxs hxl
      have htake : add.val.take (i.val + 1) = add.val.take i.val ++ [r] := by
        rw [List.take_add_one, hget]; rfl
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      refine spec_bind (get_spec idx (r.«instance», 0#usize, 0#usize) hix.1) ?_
      intro o ho
      cases o with
      | none =>
        dsimp only
        have hn : keyGet idx r.«instance».val 0 0 = none := by simpa using ho.symm
        have hnot := indexOk_none hix hn
        step with insert_spec idx (r.«instance», 0#usize, 0#usize) (alloc.vec.Vec.len cur)
          hix.1 (fun _ => by rw [hix.2.1]; omega) as ⟨pi, hins, hw1⟩
        obtain ⟨added, idx1⟩ := pi
        step with idSet_copy_spec hxs (by omega) as ⟨is, his⟩
        obtain ⟨cur1, hc1, hc1v⟩ := vpush_ok cur { r with reads := is } (by omega)
        rw [hc1, bind_ok, hi2, bind_ok, spec_ok]
        dsimp only [MergeInv]
        have hent : ∀ e ∈ idx.entries.val, e.key ≠ (r.«instance», 0#usize, 0#usize) :=
          keyGet_none_entries (key := (r.«instance», 0#usize, 0#usize)) (by simpa using hn)
        have hlen1 : idx1.entries.val.length = cur.val.length + 1 := by
          rcases hins with ⟨-, -, he⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
          · rw [he, List.length_append, hix.2.1]; rfl
          · exact absurd hek (hent e he)
        have hkg := keyGet_inserted hins
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        refine ⟨⟨by omega, ⟨hw1, by rw [hc1v, hlen1]; simp, fun k s hk => ?_, fun a b c v hv => ?_⟩,
          fun s hs => ?_, fun x => ?_, by rw [hc1v]; simp; omega, fun a ρ => ?_⟩, by omega⟩
        · rw [hkg]
          rw [hc1v] at hk
          by_cases hkl : k < cur.val.length
          · rw [List.getElem?_append_left hkl] at hk
            rw [hix.2.2.1 k s hk]
            rfl
          · have hk' : k = cur.val.length := by
              have := (List.getElem?_eq_some_iff.mp hk).1
              simp at this; omega
            subst hk'
            rw [List.getElem?_append_right (le_refl _)] at hk
            simp at hk
            subst hk
            rw [hn]
            simp [alloc.vec.Vec.len]
        · rw [hkg] at hv
          cases hv0 : keyGet idx a b c with
          | some v0 =>
            rw [hv0] at hv
            simp only [Option.some_or, Option.some.injEq] at hv
            subst hv
            obtain ⟨e1, e2, s, hs, hsa⟩ := hix.2.2.2 a b c v0 hv0
            refine ⟨e1, e2, s, ?_, hsa⟩
            rw [hc1v]
            exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1 ▸ hs
          | none =>
            rw [hv0] at hv
            simp only [Option.none_or] at hv
            split at hv
            · rename_i hc
              obtain ⟨c1, c2, c3⟩ := hc
              simp only [Option.some.injEq] at hv
              subst hv
              refine ⟨by simpa using c2.symm, by simpa using c3.symm, { r with reads := is }, ?_,
                by simpa using c1⟩
              rw [hc1v]
              simp [alloc.vec.Vec.len]
            · cases hv
        · rw [hc1v] at hs
          rcases List.mem_append.mp hs with hs | hs
          · exact hrs s hs
          · simp only [List.mem_singleton] at hs
            subst hs
            exact ⟨xs, his, hxl⟩
        · rw [hc1v, hi2', htake]
          simp only [insts, List.map_append, List.mem_append, List.map_cons, List.map_nil,
            List.mem_singleton]
          have := hset x
          simp only [insts] at this
          rw [this]
          tauto
        · rw [hc1v, hi2', htake, rdI_append, rdI_append, hrd, rdI_single, rdI_single]
          have hh : Holds ps is ρ ↔ Holds ps r.reads ρ := by
            unfold Holds
            rw [idsOf_eq his, idsOf_eq hxs]
          rw [hh]
          tauto
      | some k =>
        dsimp only
        have hk : keyGet idx r.«instance».val 0 0 = some k.val := by simpa using ho.symm
        obtain ⟨-, -, s1, hs1, hs1i⟩ := hix.2.2.2 _ _ _ _ hk
        rw [vec_index_mut_ok hs1, bind_ok]
        have hs1r : ReadsOk ps s1.reads := hrs s1 (List.mem_of_getElem? hs1)
        obtain ⟨ys, hys, hyl⟩ := hs1r
        have hylen := readsOk_length hys hyl
        refine spec_bind (Pₘ := fun x => x.2 = idx ∧ ∃ is, IdSetRep is (idUnion ys xs) ∧
          x.1 = alloc.vec.Vec.set cur k { s1 with reads := is }) ?_ ?_
        · show (do
            let (_, is) ← eval.query.table.IdSet.insert_all s1.reads r.reads
            ok (alloc.vec.Vec.set cur k { s1 with reads := is }, idx)) ⦃ _ ⦄
          refine spec_bind (idSet_insert_all_spec hys hxs (by omega)) ?_
          rintro ⟨b, is⟩ ⟨-, his⟩
          show (ok (alloc.vec.Vec.set cur k { s1 with reads := is }, idx) : Result _) ⦃ _ ⦄
          rw [spec_ok]
          exact ⟨rfl, is, his, rfl⟩
        rintro ⟨c1, i1⟩ ⟨hi1, is, his, hc1⟩
        dsimp only at hi1 hc1
        subst hc1
        show (do
          let i2 ← i + 1#usize
          ok (cont (alloc.vec.Vec.set cur k { s1 with reads := is }, i1, i2))) ⦃ _ ⦄
        rw [hi2, bind_ok, spec_ok]
        subst hi1
        dsimp only [MergeInv]
        have hkl : k.val < cur.val.length := (List.getElem?_eq_some_iff.mp hs1).1
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        have hset1 : (alloc.vec.Vec.set cur k { s1 with reads := is }).val =
            cur.val.set k.val { s1 with reads := is } := alloc.vec.Vec.set_val_eq ..
        have hins1 : insts (cur.val.set k.val { s1 with reads := is }) = insts cur.val := by
          unfold insts
          rw [List.map_set]
          apply List.ext_getElem? 
          intro n
          rw [List.getElem?_set]
          split
          · rename_i hn
            subst hn
            rw [List.getElem?_map, hs1]
            simp [hkl]
          · rfl
        have hmem : r.«instance».val ∈ insts cur.val :=
          mem_insts.mpr ⟨s1, List.mem_of_getElem? hs1, hs1i⟩
        refine ⟨⟨by omega, ⟨hix.1, by rw [hset1, List.length_set]; exact hix.2.1,
          fun k' s hk' => ?_, fun a b c v hv => ?_⟩, fun s hs => ?_, fun x => ?_,
          by rw [hset1, List.length_set]; omega, fun a ρ => ?_⟩, by omega⟩
        · rw [hset1, List.getElem?_set] at hk'
          split at hk'
          · rename_i hkk
            simp only [Option.some.injEq] at hk'
            subst hk'
            rw [← hkk]
            exact hix.2.2.1 k s1 hs1
          · exact hix.2.2.1 k' s hk'
        · obtain ⟨e1, e2, s0, hs0, hs0a⟩ := hix.2.2.2 a b c v hv
          refine ⟨e1, e2, ?_⟩
          rw [hset1, List.getElem?_set]
          split
          · rename_i hkv
            subst hkv
            rw [hs1] at hs0
            cases hs0
            exact ⟨{ s1 with reads := is }, by simp, hs0a⟩
          · exact ⟨s0, hs0, hs0a⟩
        · rw [hset1] at hs
          rcases List.mem_or_eq_of_mem_set hs with hs | hs
          · exact hrs s hs
          · subst hs
            exact ⟨_, his, fun x hx => by
              rcases (mem_idUnion.mp hx) with hx | hx
              · exact hyl x hx
              · exact hxl x hx⟩
        · rw [hset1, hins1, hi2', htake, hset x]
          simp only [insts, List.map_append, List.mem_append, List.map_cons, List.map_nil,
            List.mem_singleton]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inr h
            · subst h
              exact (hset _).mp hmem
        · have hu : ∀ x, x ∈ idsOf is ↔ x ∈ idsOf s1.reads ∨ x ∈ idsOf r.reads := by
            intro x
            rw [idsOf_eq his, idsOf_eq hys, idsOf_eq hxs]
            exact mem_idUnion
          rw [hset1, rdI_set hs1 hu, hi2', htake, rdI_append, hrd, rdI_single, hs1i]
          tauto
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = add.val.length := by
        have : ¬ i.val < add.val.length := by simpa using hlt
        omega
      rw [this, List.take_length] at hset hrd
      exact ⟨hix, hrs, hset, by rw [← this]; exact hlen, hrd⟩
  · refine ⟨by simp, hI, hr, fun x => by simp [insts], by simp, fun a ρ => ?_⟩
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' rdI_nil)⟩

theorem merge_spec {ps : List Place} (into : alloc.vec.Vec eval.query.world.Reached)
    (index : eval.table.KeyTable) (add : alloc.vec.Vec eval.query.world.Reached)
    (hI : IndexOk into.val index) (hr : ReadsAll ps into.val) (ha : ReadsAll ps add.val)
    (hroom : into.val.length + add.val.length + 2 * ps.length + 2 ≤ Usize.max) :
    eval.query.world.World.merge into index add ⦃ r => IndexOk r.1.val r.2 ∧ ReadsAll ps r.1.val ∧
      (∀ x, x ∈ insts r.1.val ↔ x ∈ insts into.val ∨ x ∈ insts add.val) ∧
      r.1.val.length ≤ into.val.length + add.val.length ∧
      ∀ a ρ, RdI ps r.1.val a ρ ↔ RdI ps into.val a ρ ∨ RdI ps add.val a ρ ⦄ := by
  exact spec_mono (merge_trace into index add hI hr ha hroom) (fun _ h => h.2)

end Lemma.Link.QueryWorld
