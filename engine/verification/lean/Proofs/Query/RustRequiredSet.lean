module
public import Proofs.Query.RustIdSet
public import Proofs.Steps.GivenRequest
public import Proofs.Heap.Mono
public import Proofs.Heap.Parts

/-! **The sets of keys of `required`** (`machine.rs`, `KeySet`, `meet`).

A `KeySet` stands for a set of keys (`KSet`): every key, or the keys of its path ids, each a path
id of the heap. `KeySet::none` is the empty set, `copy` the same set, `union` the union, and `inter`
(with `meet`, the ids of the first set that the second holds, in order) the intersection: in a well
formed heap a key has one path id (`HeapInv.path`), so two sets of path ids share a key exactly when
they share its id. A set stays the same set in a heap that extends the heap (`kSet_mono`). The room
is that of the cells: the ids of a set are distinct path ids, so at most the cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryRequired

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable

/-- The set of keys that a `KeySet` stands for in a heap: every key, or the keys that its ids stand
for, each a path id. -/
def KSet (heap : eval.heap.Heap) : eval.query.machine.KeySet → Set Key → Prop
  | .All, S => S = Set.univ
  | .Keys s, S => ∃ xs, IdSetRep s xs ∧ (∀ i ∈ xs, ∃ k, PathRep heap i k) ∧
      ∀ k, k ∈ S ↔ ∃ i ∈ xs, PathRep heap i k

/-- Distinct path ids are at most the cells. -/
theorem ids_length_le {heap : eval.heap.Heap} {xs : List Nat} (hnd : xs.Nodup)
    (h : ∀ i ∈ xs, ∃ k, PathRep heap i k) : xs.length ≤ heap.cells.val.length := by
  have hsub : xs.toFinset ⊆ Finset.range heap.cells.val.length := fun i hi => by
    obtain ⟨k, hk⟩ := h i (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr hk.lt
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at this

/-- A set of keys is the same set in a heap that extends the heap. -/
theorem kSet_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {ks : eval.query.machine.KeySet} {S : Set Key} (h : KSet heap ks S) : KSet heap' ks S := by
  cases ks with
  | All => exact h
  | Keys s =>
    obtain ⟨xs, hs, hk, hS⟩ := h
    refine ⟨xs, hs, fun i hi => ?_, fun k => ?_⟩
    · obtain ⟨k, hk⟩ := hk i hi
      exact ⟨k, pathRep_mono he hk⟩
    · rw [hS k]
      constructor
      · rintro ⟨i, hi, hik⟩
        exact ⟨i, hi, pathRep_mono he hik⟩
      · rintro ⟨i, hi, hik⟩
        obtain ⟨k0, hk0⟩ := hk i hi
        have := given_pathRep_functional (pathRep_mono he hk0) hik
        subst this
        exact ⟨i, hi, hk0⟩

/-! ## `none`, `copy`, `union` -/

def directKeyNone : Result eval.query.machine.KeySet := do
  let (r,_) ← eval.query.machine.KeySet.try_none QueryTable.directIds ()
  plan.types.copied r

def directKeyUnion (a b : eval.query.machine.KeySet) : Result eval.query.machine.KeySet := do
  let (r,_) ← eval.query.machine.KeySet.try_union QueryTable.directIds a b ()
  plan.types.copied r

def directKeyInter (a b : eval.query.machine.KeySet) : Result eval.query.machine.KeySet := do
  let (r,_) ← eval.query.machine.KeySet.try_inter QueryTable.directIds a b ()
  plan.types.copied r

def directKeyCopy (ks : eval.query.machine.KeySet) : Result eval.query.machine.KeySet := do
  let (r,_) ← ks.try_copy QueryTable.directIds ()
  plan.types.copied r

def directKeyMeet (x y : eval.query.table.IdSet) : Result eval.query.table.IdSet := do
  let (r,_) ← eval.query.machine.try_meet QueryTable.directIds x y ()
  plan.types.copied r

/-- `KeySet::none` is the empty set. -/
theorem ks_none_spec (heap : eval.heap.Heap) :
    directKeyNone ⦃ r => KSet heap r ∅ ⦄ := by
  obtain ⟨s, hs, hr⟩ := spec_imp_exists idSet_new_spec
  simp only [directKeyNone,eval.query.machine.KeySet.try_none,direct_new_ids,
    hs,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
  exact ⟨[], hr, by simp, by simp⟩

/-- `KeySet::copy` is the same set. -/
theorem ks_copy_spec {heap : eval.heap.Heap} {ks : eval.query.machine.KeySet} {S : Set Key}
    (h : KSet heap ks S) (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    directKeyCopy ks ⦃ r => KSet heap r S ⦄ := by
  cases ks with
  | All =>
    simp only [directKeyCopy,eval.query.machine.KeySet.try_copy,uncurry,bind_ok,plan.types.copied,spec_ok]
    exact h
  | Keys s =>
    obtain ⟨xs, hs, hk, hS⟩ := h
    have hl := ids_length_le hs.2.1 hk
    obtain ⟨r, hr, hrr⟩ := spec_imp_exists (idSet_copy_spec hs (by omega))
    have call := direct_copy_result (call := eval.query.table.IdSet.try_copy QueryTable.directIds s ()) hr
    simp only [directKeyCopy,eval.query.machine.KeySet.try_copy,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
    exact ⟨xs, hrr, hk, hS⟩

/-- `KeySet::union` is the union. -/
theorem ks_union_spec {heap : eval.heap.Heap} {a b : eval.query.machine.KeySet} {S S' : Set Key}
    (ha : KSet heap a S) (hb : KSet heap b S') (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max) :
    directKeyUnion a b ⦃ r => KSet heap r (S ∪ S') ⦄ := by
  cases a with
  | All =>
    simp only [directKeyUnion,eval.query.machine.KeySet.try_union,uncurry,bind_ok,plan.types.copied,spec_ok]
    show S ∪ S' = Set.univ
    rw [show S = Set.univ from ha, Set.univ_union]
  | Keys x =>
    cases b with
    | All =>
      simp only [directKeyUnion,eval.query.machine.KeySet.try_union,uncurry,bind_ok,plan.types.copied,spec_ok]
      show S ∪ S' = Set.univ
      rw [show S' = Set.univ from hb, Set.union_univ]
    | Keys y =>
      obtain ⟨xs, hx, hkx, hSx⟩ := ha
      obtain ⟨ys, hy, hky, hSy⟩ := hb
      have hlx := ids_length_le hx.2.1 hkx
      have hly := ids_length_le hy.2.1 hky
      obtain ⟨empty, test, eq⟩ := spec_imp_exists (idSet_is_empty_spec hx)
      cases empty
      swap
      · have nil : xs = [] := by simpa using eq.symm
        subst xs
        have none : S = ∅ := by ext k; simp [hSx k]
        simp only [directKeyUnion,eval.query.machine.KeySet.try_union,test,bind_ok,↓reduceIte,
          uncurry,plan.types.copied,spec_ok,none,Set.empty_union]
        exact ⟨ys,hy,hky,hSy⟩
      obtain ⟨⟨r,t,⟨⟩⟩,call,flag,hrr⟩ := spec_imp_exists (idSet_insert_all_loop_spec
        (self := x) (xs := xs) (i := 0#usize) (by simpa [idUnion] using hx) hy
        (by omega) (by simp) false (by simp))
      change r = _ at flag
      subst r
      simp only [directKeyUnion,eval.query.machine.KeySet.try_union,test,Bool.false_eq_true,
        ↓reduceIte,eval.query.table.IdSet.try_insert_all,call,uncurry,
        bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
      refine ⟨idUnion xs ys, hrr, fun i hi => ?_, fun k => ?_⟩
      · rcases mem_idUnion.mp hi with hi | hi
        · exact hkx i hi
        · exact hky i hi
      · rw [Set.mem_union, hSx k, hSy k]
        constructor
        · rintro (⟨i, hi, hik⟩ | ⟨i, hi, hik⟩)
          · exact ⟨i, mem_idUnion.mpr (Or.inl hi), hik⟩
          · exact ⟨i, mem_idUnion.mpr (Or.inr hi), hik⟩
        · rintro ⟨i, hi, hik⟩
          rcases mem_idUnion.mp hi with hi | hi
          · exact Or.inl ⟨i, hi, hik⟩
          · exact Or.inr ⟨i, hi, hik⟩

/-! ## `meet` and `inter` -/

theorem filter_take_succ {xs : List Nat} {p : Nat → Bool} {i : Nat} (hi : i < xs.length) :
    (xs.take (i + 1)).filter p =
      if p xs[i] then (xs.take i).filter p ++ [xs[i]] else (xs.take i).filter p := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append]
  by_cases h : p xs[i] <;> simp [h]

theorem getElem_not_mem_take {xs : List Nat} (hnd : xs.Nodup) {i : Nat} (hi : i < xs.length) :
    xs[i] ∉ xs.take i := by
  intro hm
  have h := (List.take_append_drop (i + 1) xs).symm ▸ hnd
  rw [List.take_succ_eq_append_getElem hi] at h
  have := (List.nodup_append.mp (List.nodup_append.mp h).1).2.2
  exact this _ hm _ (List.mem_singleton_self _) rfl

/-- The loop of `meet`: after the `i` first ids of `x`, the set holds those that `y` holds. -/
theorem meet_loop_spec {x y s : eval.query.table.IdSet} {xs ys : List Nat} {i : Usize}
    (hx : IdSetRep x xs) (hy : IdSetRep y ys) (hroom : xs.length + 2 ≤ Usize.max)
    (hi : i.val ≤ xs.length) (hs : IdSetRep s ((xs.take i.val).filter (· ∈ ys))) :
    eval.query.machine.try_meet_loop directIds x y () s i ⦃ r =>
      ∃ dst, r.1 = .Ok dst ∧ IdSetRep dst (xs.filter (· ∈ ys)) ⦄ := by
  have hxlen := idSetRep_length hx
  unfold eval.query.machine.try_meet_loop
  apply loop.spec_decr_nat
    (measure := fun q : Unit × eval.query.table.IdSet × Usize => xs.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ xs.length ∧ IdSetRep q.2.1 ((xs.take q.2.2.val).filter (· ∈ ys)))
  · rintro ⟨⟨⟩,s1, j⟩ ⟨hj, hsj⟩
    dsimp only at hj hsj ⊢
    unfold eval.query.machine.try_meet_loop.body
    by_cases hlt : j < alloc.vec.Vec.len x.items
    · simp only [not_le.mpr hlt, ↓reduceIte]
      have hlt' : j.val < xs.length := by scalar_tac
      have hjx : j.val < x.items.val.length := by omega
      obtain ⟨v, hv⟩ : ∃ v, x.items.val[j.val]? = some v := ⟨_, List.getElem?_eq_getElem hjx⟩
      have hvv : v.val = xs[j.val] := by
        have h2 : (x.items.val.map (·.val))[j.val]? = some v.val := by simp [hv]
        rw [hx.1] at h2
        simp [List.getElem?_eq_getElem hlt'] at h2
        exact h2.symm
      rw [vec_index_ok hv, bind_ok]
      obtain ⟨b, hb, hbv⟩ := spec_imp_exists (idSet_contains_spec hy v)
      rw [hb, bind_ok]
      have hfl : ((xs.take j.val).filter (· ∈ ys)).length ≤ xs.length :=
        (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
      have hnot : v.val ∉ (xs.take j.val).filter (· ∈ ys) := fun hm =>
        getElem_not_mem_take hx.2.1 hlt' (hvv ▸ (List.mem_filter.mp hm).1)
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      have small : j1.val ≤ xs.length := by omega
      have decr : xs.length - j1.val < xs.length - j.val := by omega
      cases b
      · simp only [Bool.false_eq_true,ite_false,hj1,bind_ok,spec_ok]
        refine ⟨⟨small,?_⟩,decr⟩
        show IdSetRep s1 ((xs.take j1.val).filter (· ∈ ys))
        rw [hj1',filter_take_succ hlt',← hvv]
        simpa [← hbv] using hsj
      · obtain ⟨⟨bb, s3⟩, hp, -, hs3⟩ := spec_imp_exists (idSet_insert_spec hsj v (by omega))
        simp only [ite_true,direct_insert_id,hp,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,hj1,spec_ok]
        refine ⟨⟨small,?_⟩,decr⟩
        show IdSetRep s3 ((xs.take j1.val).filter (· ∈ ys))
        rw [hj1',filter_take_succ hlt',← hvv]
        simpa [← hbv,hnot] using hs3
    · simp only [le_of_not_gt hlt, ↓reduceIte, spec_ok]
      have hj' : j.val = xs.length := by scalar_tac
      rw [hj', List.take_length] at hsj
      exact ⟨s1,rfl,hsj⟩
  · exact ⟨hi, hs⟩

/-- `meet`: the ids of the first set that the second holds, in order. -/
theorem meet_spec {x y : eval.query.table.IdSet} {xs ys : List Nat} (hx : IdSetRep x xs)
    (hy : IdSetRep y ys) (hroom : xs.length + 2 ≤ Usize.max) :
    directKeyMeet x y ⦃ r => IdSetRep r (xs.filter (· ∈ ys)) ⦄ := by
  obtain ⟨s, hs, hsr⟩ := spec_imp_exists idSet_new_spec
  obtain ⟨⟨r,⟨⟩⟩,call,dst,eq,rep⟩ := spec_imp_exists
    (meet_loop_spec (s := s) (i := 0#usize) hx hy hroom (by simp) (by simpa using hsr))
  change r = _ at eq
  subst r
  simp only [directKeyMeet,eval.query.machine.try_meet,direct_new_ids,hs,call,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
  exact rep

/-- `KeySet::inter` is the intersection, in a well formed heap. -/
theorem ks_inter_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {a b : eval.query.machine.KeySet} {S S' : Set Key}
    (ha : KSet heap a S) (hb : KSet heap b S') (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    directKeyInter a b ⦃ r => KSet heap r (S ∩ S') ⦄ := by
  cases a with
  | All =>
    simp only [directKeyInter,eval.query.machine.KeySet.try_inter]
    have hS : S ∩ S' = S' := by rw [show S = Set.univ from ha, Set.univ_inter]
    rw [hS]
    exact ks_copy_spec hb hroom
  | Keys x =>
    cases b with
    | All =>
      simp only [directKeyInter,eval.query.machine.KeySet.try_inter]
      have hS : S ∩ S' = S := by rw [show S' = Set.univ from hb, Set.inter_univ]
      rw [hS]
      exact ks_copy_spec ha hroom
    | Keys y =>
      obtain ⟨xs, hx, hkx, hSx⟩ := ha
      obtain ⟨ys, hy, hky, hSy⟩ := hb
      have hlx := ids_length_le hx.2.1 hkx
      obtain ⟨r, hr, hrr⟩ := spec_imp_exists (meet_spec hx hy (by omega))
      have call := direct_copy_result (call := eval.query.machine.try_meet QueryTable.directIds x y ()) hr
      simp only [directKeyInter,eval.query.machine.KeySet.try_inter,call,uncurry,
        bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
      have hinj := (wfHeap_iff.mp hw).2.1.path
      refine ⟨xs.filter (· ∈ ys), hrr, fun i hi => hkx i (List.mem_filter.mp hi).1, fun k => ?_⟩
      rw [Set.mem_inter_iff, hSx k, hSy k]
      constructor
      · rintro ⟨⟨i, hi, hik⟩, ⟨j, hj, hjk⟩⟩
        have hij : i = j := hinj i j k hik hjk
        subst hij
        exact ⟨i, List.mem_filter.mpr ⟨hi, by simpa using hj⟩, hik⟩
      · rintro ⟨i, hi, hik⟩
        have hi' := List.mem_filter.mp hi
        exact ⟨⟨i, hi'.1, hik⟩, ⟨i, by simpa using hi'.2, hik⟩⟩

end Lemma.Link.QueryRequired
