module
public import Specification.Link.QueryReps
public import Proofs.Table.Insert
public import Proofs.CommonRust
public import Proofs.Query.DecisionSet

/-! The sets of ids of `engine/src/core/eval/query/table.rs`: every function of `IdSet`
returns `ok` and refines `IdSetRep`. A set stands for the list of its ids in the
order they were first added; `insert` appends a new id (`idSetRep_insert`), `insert_all`, `copy`
and `union` give `idUnion` (the ids of the first list, then those of the second that it lacks),
`contains` is membership, and `same` is the equality of the sets. The room is a bound on the
lengths of the lists (`Usize.max`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec

/-- The ids of `xs`, then those of `ys` that `xs` lacks, in their order: what `IdSet::union`
gives. -/
def idUnion (xs ys : List Nat) : List Nat := xs ++ ys.filter fun y => decide (y ∉ xs)

theorem mem_idUnion {xs ys : List Nat} {a : Nat} : a ∈ idUnion xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  unfold idUnion
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases h : a ∈ xs <;> simp [h]

theorem idUnion_length {xs ys : List Nat} : (idUnion xs ys).length ≤ xs.length + ys.length := by
  unfold idUnion
  have := List.length_filter_le (fun y => decide (y ∉ xs)) ys
  simp only [List.length_append]
  omega

theorem idUnion_nil (ys : List Nat) : idUnion [] ys = ys := by
  simp [idUnion]

theorem idSetRep_length {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs) :
    s.items.val.length = xs.length := by
  rw [← h.1, List.length_map]

/-! ## The functions of a set -/

/-- `IdSet::new` is the empty set. -/
theorem idSet_new_spec : eval.query.table.IdSet.new ⦃ s => IdSetRep s [] ⦄ := by
  rw [new_ids, spec_ok]
  exact ⟨rfl,List.nodup_nil,by simp [blankIds]⟩

theorem idSet_contains_spec {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs)
    (id : Usize) : eval.query.table.IdSet.contains s id ⦃ b => b = decide (id.val ∈ xs) ⦄ := by
  unfold eval.query.table.IdSet.contains eval.query.table.DIRECT_IDS
  have n := idSetRep_length h
  have ix := h.2.2
  split at ix
  · rename_i few
    have le : s.items.len ≤ 8#usize := by scalar_tac
    simp only [le,↓reduceIte]
    apply spec_mono (Tt_contains_slice _ _)
    intro r hr
    rw [Bool.eq_iff_iff,hr,decide_eq_true_eq,← h.1,deref_val]
    simp only [List.mem_map]
    exact ⟨fun hm => ⟨id,hm,rfl⟩,fun ⟨k,hm,eq⟩ => usize_ext eq ▸ hm⟩
  rename_i many
  have large : ¬s.items.len ≤ 8#usize := by scalar_tac
  simp only [large,↓reduceIte]
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (get_spec s.index (id, 0#usize, 0#usize) ix.1)
  rw [hr, bind_ok, spec_ok]
  have hiff := ix.2 id.val 0 0
  have hrv' : r.map (·.val) = keyGet s.index id.val 0 0 := by simpa using hrv
  rw [← hrv'] at hiff
  cases r with
  | none => simp at hiff; simp [hiff]
  | some x => simp at hiff; simp [hiff]

private theorem append_rep {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs)
    {id : Usize} (fresh : id.val ∉ xs) {v : alloc.vec.Vec Usize}
    (items : v.val = s.items.val ++ [id]) {t : eval.table.KeyTable}
    (index : if (xs ++ [id.val]).length ≤ 8 then t.entries.val = [] ∧ t.slots.val = []
      else IdIndex t (xs ++ [id.val])) :
    IdSetRep ⟨v,t⟩ (xs ++ [id.val]) := by
  refine ⟨by simp [items,h.1], ?_,index⟩
  exact List.nodup_append.mpr ⟨h.2.1,List.nodup_singleton _,
    fun x hx y hy hxy => by simp at hy; subst hy hxy; exact fresh hx⟩

theorem indexed_put_spec {s : eval.query.table.IdSet} {xs : List Nat}
    (h : IdSetRep s xs) (id : Usize) (hroom : id.val ∉ xs → xs.length + 1 ≤ Usize.max)
    {t : eval.table.KeyTable} (ix : IdIndex t xs) (enough : 8 ≤ xs.length)
    (existsAlready : id.val ∈ xs → s.index = t) :
    putIndexed s.items t id ⦃ r => r.1 = decide (id.val ∉ xs) ∧
      IdSetRep r.2 (if id.val ∈ xs then xs else xs ++ [id.val]) ⦄ := by
  unfold putIndexed
  obtain ⟨⟨b,t'⟩,call,ans⟩ := spec_imp_exists (index_push ix id s.items.len hroom)
  rw [call,bind_ok]
  rcases ans with ⟨rfl,missing,next⟩ | ⟨rfl,present,rfl⟩
  · have := hroom missing
    have len := idSetRep_length h
    obtain ⟨v,push,items⟩ := spec_imp_exists (alloc.vec.Vec.push_spec s.items id (by omega))
    simp only [uncurry,↓reduceIte,push,bind_ok,spec_ok,missing]
    refine ⟨by simp,append_rep h missing items ?_⟩
    rw [ite_eq_right (by simp; omega)]
    exact next
  · simp only [uncurry,Bool.false_eq_true,↓reduceIte,spec_ok,present]
    change id.val ∈ xs → s.index = t' at existsAlready
    rw [← existsAlready present]
    exact ⟨by simp,h⟩

theorem idSet_insert_fresh {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs)
    (id : Usize) (hroom : id.val ∉ xs → xs.length + 1 ≤ Usize.max) :
    eval.query.table.IdSet.insert s id ⦃ r => r.1 = decide (id.val ∉ xs) ∧
      IdSetRep r.2 (if id.val ∈ xs then xs else xs ++ [id.val]) ⦄ := by
  rw [insert_id]
  unfold putId
  have n := idSetRep_length h
  have ix := h.2.2
  rw [n]
  split at ix
  · rename_i small
    obtain ⟨b,call,eq⟩ := spec_imp_exists (idSet_contains_spec h id)
    rw [ite_eq_left small,call,bind_ok,eq]
    by_cases present : id.val ∈ xs
    · simp [present,h]
    simp only [present,decide_false,Bool.false_eq_true,↓reduceIte]
    by_cases lt : xs.length < 8
    · obtain ⟨v,push,items⟩ := spec_imp_exists (alloc.vec.Vec.push_spec s.items id
        (by have := hroom present; omega))
      rw [ite_eq_left lt,push,bind_ok,spec_ok]
      refine ⟨by simp,append_rep h present items ?_⟩
      rw [ite_eq_left (by simp; omega)]
      exact ix
    obtain ⟨t,run,ready⟩ := promote_spec s.items.deref
    rw [deref_val,h.1] at ready
    simp only [lt,↓reduceIte,run,uncurry,bind_ok,plan.types.copied]
    simpa only [present,↓reduceIte] using indexed_put_spec h id hroom ready
      (by omega) (fun seen => (present seen).elim)
  · rename_i large
    rw [ite_eq_right large]
    exact indexed_put_spec h id hroom ix (by omega) (fun _ => rfl)

theorem idSet_insert_spec {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs)
    (id : Usize) (hroom : xs.length + 2 ≤ Usize.max) :
    eval.query.table.IdSet.insert s id ⦃ r => r.1 = decide (id.val ∉ xs) ∧
      IdSetRep r.2 (if id.val ∈ xs then xs else xs ++ [id.val]) ⦄ := by
  exact idSet_insert_fresh h id (fun _ => by omega)

/-- `IdSet::is_empty`: whether the set has no id. -/
theorem idSet_is_empty_spec {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs) :
    eval.query.table.IdSet.is_empty s ⦃ b => b = xs.isEmpty ⦄ := by
  unfold eval.query.table.IdSet.is_empty alloc.vec.Vec.is_empty
  rw [spec_ok]
  have := idSetRep_length h
  cases xs <;> simp_all [alloc.vec.Vec.length]

/-- The union with the first `i` ids of `ys` adds the next one when the union lacks it. -/
theorem idUnion_take_succ {xs ys : List Nat} (hy : ys.Nodup) {i : Nat} (hi : i < ys.length) :
    idUnion xs (ys.take (i + 1)) = if ys[i] ∈ idUnion xs (ys.take i) then idUnion xs (ys.take i)
      else idUnion xs (ys.take i) ++ [ys[i]] := by
  have hnot : ys[i] ∉ ys.take i := by
    intro hm
    have hnd := (List.take_append_drop (i + 1) ys).symm ▸ hy
    rw [List.take_succ_eq_append_getElem hi] at hnd
    have := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
    exact this _ hm _ (List.mem_singleton_self _) rfl
  rw [List.take_succ_eq_append_getElem hi]
  unfold idUnion
  rw [List.filter_append, ← List.append_assoc]
  have hm : ys[i] ∈ xs ++ List.filter (fun y => decide (y ∉ xs)) (List.take i ys) ↔ ys[i] ∈ xs := by
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h hnot
    · exact Or.inl
  by_cases hx : ys[i] ∈ xs
  · simp [hx]
  · have : ys[i] ∉ xs ++ List.filter (fun y => decide (y ∉ xs)) (List.take i ys) :=
      fun h => hx (hm.mp h)
    simp only [this, ↓reduceIte]
    simp [hx]

/-- The loop of `IdSet::insert_all`: after the `i` first ids of `other`, the set is the union with
them, and it says whether one was added. -/
theorem idSet_insert_union_loop {self other : eval.query.table.IdSet} {xs ys : List Nat} {i : Usize}
    (hs : IdSetRep self (idUnion xs (ys.take i.val))) (ho : IdSetRep other ys)
    (hroom : ∀ j (lt : j < ys.length), ys[j] ∉ idUnion xs (ys.take j) →
      (idUnion xs (ys.take j)).length + 1 ≤ Usize.max) (hi : i.val ≤ ys.length) (added : Bool)
    (hadded : added = decide (∃ y ∈ ys.take i.val, y ∉ xs)) :
    eval.query.table.IdSet.try_insert_all_loop directIds self other () added i ⦃ r =>
      r.1 = .Ok (decide (∃ y ∈ ys, y ∉ xs)) ∧ IdSetRep r.2.1 (idUnion xs ys) ⦄ := by
  have hylen := idSetRep_length ho
  unfold eval.query.table.IdSet.try_insert_all_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.table.IdSet × Unit × Bool × Usize => ys.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ ys.length ∧ IdSetRep q.1 (idUnion xs (ys.take q.2.2.2.val)) ∧
      q.2.2.1 = decide (∃ y ∈ ys.take q.2.2.2.val, y ∉ xs))
  · rintro ⟨s, ⟨⟩, a, j⟩ ⟨hj, hsj, ha⟩
    dsimp only at hj hsj ha ⊢
    unfold eval.query.table.IdSet.try_insert_all_loop.body
    by_cases hlt : j < alloc.vec.Vec.len other.items
    · simp only [not_le.mpr hlt, ↓reduceIte]
      have hlt' : j.val < ys.length := by scalar_tac
      have hjy : j.val < other.items.val.length := by omega
      obtain ⟨y, hy⟩ : ∃ y, other.items.val[j.val]? = some y := ⟨_, List.getElem?_eq_getElem hjy⟩
      have hyv : y.val = ys[j.val] := by
        have := ho.1
        have h2 : (other.items.val.map (·.val))[j.val]? = some y.val := by simp [hy]
        rw [this] at h2
        simp [List.getElem?_eq_getElem hlt'] at h2
        exact h2.symm
      rw [vec_index_ok hy, bind_ok]
      obtain ⟨⟨b, s1⟩, hp, hb, hs1⟩ := spec_imp_exists
        (idSet_insert_fresh hsj y (by rw [hyv]; exact hroom j.val hlt'))
      dsimp only at hb hs1
      simp only [direct_insert_id, hp, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hcond : (if b = true then (ok true : Result Bool) else ok a) = ok (b || a) := by
        cases b <;> rfl
      show (do
        let added1 ← if b = true then ok true else ok a
        let i3 ← j + 1#usize
        ok (cont (s1, (), added1, i3))) ⦃ _ ⦄
      rw [hcond, bind_ok, hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · show j1.val ≤ ys.length
        omega
      · show IdSetRep s1 (idUnion xs (ys.take j1.val))
        rw [hj1', idUnion_take_succ ho.2.1 hlt', ← hyv]
        exact hs1
      · show (b || a) = decide (∃ y ∈ ys.take j1.val, y ∉ xs)
        rw [hj1', List.take_succ_eq_append_getElem hlt', ← hyv, hb, ha, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
        have hyt : y.val ∉ ys.take j.val := by
          intro hm
          have hnd := ho.2.1
          rw [← List.take_append_drop (j.val + 1) ys, List.take_succ_eq_append_getElem hlt',
            ← hyv] at hnd
          have := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
          exact this _ hm _ (List.mem_singleton_self _) rfl
        rw [mem_idUnion]
        constructor
        · rintro (h | ⟨z, hz, hzx⟩)
          · exact ⟨y.val, Or.inr rfl, fun hx => h (Or.inl hx)⟩
          · exact ⟨z, Or.inl hz, hzx⟩
        · rintro ⟨z, hz | rfl, hzx⟩
          · exact Or.inr ⟨z, hz, hzx⟩
          · exact Or.inl (fun h => h.elim hzx hyt)
      · show ys.length - j1.val < ys.length - j.val
        omega
    · simp only [le_of_not_gt hlt, ↓reduceIte, spec_ok]
      have hj' : j.val = ys.length := by scalar_tac
      rw [hj', List.take_length] at hsj ha
      exact ⟨congrArg _ ha, hsj⟩
  · exact ⟨hi, hs, hadded⟩

theorem idSet_insert_all_loop_spec {self other : eval.query.table.IdSet} {xs ys : List Nat} {i : Usize}
    (hs : IdSetRep self (idUnion xs (ys.take i.val))) (ho : IdSetRep other ys)
    (hroom : xs.length + ys.length + 2 ≤ Usize.max) (hi : i.val ≤ ys.length) (added : Bool)
    (hadded : added = decide (∃ y ∈ ys.take i.val, y ∉ xs)) :
    eval.query.table.IdSet.try_insert_all_loop directIds self other () added i ⦃ r =>
      r.1 = .Ok (decide (∃ y ∈ ys, y ∉ xs)) ∧ IdSetRep r.2.1 (idUnion xs ys) ⦄ := by
  apply idSet_insert_union_loop hs ho _ hi added hadded
  intro j lt _
  have := @idUnion_length xs (ys.take j)
  rw [List.length_take] at this
  omega

/-- `IdSet::insert_all` adds the ids of another set that the set lacks, in their order, and says
whether it added one. -/
theorem idSet_insert_all_spec {self other : eval.query.table.IdSet} {xs ys : List Nat}
    (hs : IdSetRep self xs) (ho : IdSetRep other ys)
    (hroom : xs.length + ys.length + 2 ≤ Usize.max) :
    eval.query.table.IdSet.insert_all self other ⦃ r =>
      r.1 = decide (∃ y ∈ ys, y ∉ xs) ∧ IdSetRep r.2 (idUnion xs ys) ⦄ := by
  obtain ⟨⟨r,t,⟨⟩⟩,call,eq,rep⟩ := spec_imp_exists (idSet_insert_all_loop_spec
    (self := self) (xs := xs) (i := 0#usize) (by simpa [idUnion] using hs) ho hroom
    (by simp) false (by simp))
  change r = _ at eq
  subst r
  unfold eval.query.table.IdSet.insert_all eval.query.table.IdSet.try_insert_all
  rw [call, bind_ok]
  simp only [uncurry,plan.types.copied,bind_ok,spec_ok]
  exact ⟨trivial, rep⟩

/-- `IdSet::copy` is a set of the same ids in the same order. -/
theorem idSet_copy_spec {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs)
    (hroom : xs.length + 2 ≤ Usize.max) :
    eval.query.table.IdSet.copy s ⦃ r => IdSetRep r xs ⦄ := by
  obtain ⟨e, he, hre⟩ := spec_imp_exists idSet_new_spec
  obtain ⟨⟨b, r,⟨⟩⟩, hr, eq, hrr⟩ := spec_imp_exists (idSet_insert_all_loop_spec
    (self := e) (xs := []) (i := 0#usize) (by simpa [idUnion] using hre) h
    (by simpa using hroom) (by simp) false (by simp))
  change b = _ at eq
  subst b
  simp only [eval.query.table.IdSet.copy,eval.query.table.IdSet.try_copy,direct_sized_ids,he,
    eval.query.table.IdSet.try_insert_all,hr,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    plan.types.copied,spec_ok]
  rw [idUnion_nil] at hrr
  exact hrr

theorem direct_copy_result {T : Type}
    {call : Result (core.result.Result T eval.storage.Stop × Unit)} {x : T}
    (h : (do let (r,_) ← call; plan.types.copied r) = ok x) :
    call = ok (.Ok x, ()) := by
  obtain ⟨⟨r,⟨⟩⟩,run,eq⟩ := (bind_eq_ok ..).mp h
  cases r <;> simp [uncurry,plan.types.copied] at eq
  subst_vars
  rfl

/-- `IdSet::union`: the ids of the first set, then those of the second that it lacks. -/
theorem idSet_union_spec {a b : eval.query.table.IdSet} {xs ys : List Nat} (ha : IdSetRep a xs)
    (hb : IdSetRep b ys) (hroom : xs.length + ys.length + 2 ≤ Usize.max) :
    eval.query.table.IdSet.union a b ⦃ r => IdSetRep r (idUnion xs ys) ⦄ := by
  obtain ⟨c, hc, hcr⟩ := spec_imp_exists (idSet_copy_spec ha (by omega))
  have cp : eval.query.table.IdSet.try_copy directIds a () = ok (.Ok c, ()) := by
    exact direct_copy_result (call := eval.query.table.IdSet.try_copy directIds a ()) hc
  obtain ⟨⟨b1, r,⟨⟩⟩, hr, eq, hrr⟩ := spec_imp_exists (idSet_insert_all_loop_spec
    (self := c) (xs := xs) (i := 0#usize) (by simpa [idUnion] using hcr) hb
    hroom (by simp) false (by simp))
  change b1 = _ at eq
  subst b1
  simp only [eval.query.table.IdSet.union,eval.query.table.IdSet.try_union,cp,
    eval.query.table.IdSet.try_insert_all,hr,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    plan.types.copied,spec_ok]
  exact hrr

/-- Two lists of ids without repeats have the same ids exactly when they have the same length and
the first has only ids of the second. -/
theorem same_ids_iff {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.length = ys.length ∧ ∀ a ∈ xs, a ∈ ys) ↔ ∀ a, a ∈ xs ↔ a ∈ ys := by
  constructor
  · rintro ⟨hl, hs⟩
    have hp := (hx.subperm hs).perm_of_length_le (by omega)
    exact fun a => hp.mem_iff
  · intro h
    have hp : xs.Perm ys := (List.perm_ext_iff_of_nodup hx hy).mpr h
    exact ⟨hp.length_eq, fun a ha => (h a).mp ha⟩

/-- `IdSet::same`: whether the sets have the same ids, in whatever order. -/
theorem idSet_same_spec {a b : eval.query.table.IdSet} {xs ys : List Nat} (ha : IdSetRep a xs)
    (hb : IdSetRep b ys) :
    eval.query.table.IdSet.same a b ⦃ r => r = true ↔ ∀ v, v ∈ xs ↔ v ∈ ys ⦄ := by
  have hxl := idSetRep_length ha
  have hyl := idSetRep_length hb
  unfold eval.query.table.IdSet.same eval.query.table.IdSet.len
  simp only [bind_ok]
  refine spec_mono (P₀ := fun r => r = true ↔ xs.length = ys.length ∧ ∀ v ∈ xs, v ∈ ys) ?_
    (fun r hr => hr.trans (same_ids_iff ha.2.1 hb.2.1))
  unfold eval.query.table.IdSet.same_loop
  apply loop.spec_decr_nat
    (measure := fun q : Bool × Usize => (if q.1 then 1 else 0) + (xs.length - q.2.val))
    (inv := fun q => q.2.val ≤ xs.length ∧
      (q.1 = true ↔ xs.length = ys.length ∧ ∀ v ∈ xs.take q.2.val, v ∈ ys))
  · rintro ⟨sm, j⟩ ⟨hj, hsm⟩
    dsimp only at hj hsm ⊢
    unfold eval.query.table.IdSet.same_loop.body
    cases sm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
      rintro ⟨hl, hall⟩
      exact absurd (hsm.mpr ⟨hl, fun v hv => hall v (List.mem_of_mem_take hv)⟩) (by simp)
    | true =>
      have hst := hsm.mp rfl
      simp only [↓reduceIte]
      by_cases hlt : j < alloc.vec.Vec.len a.items
      · simp only [hlt, ↓reduceIte]
        have hlt' : j.val < xs.length := by scalar_tac
        obtain ⟨y, hy⟩ : ∃ y, a.items.val[j.val]? = some y :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hyv : y.val = xs[j.val] := by
          have h2 : (a.items.val.map (·.val))[j.val]? = some y.val := by simp [hy]
          rw [ha.1] at h2
          simp [List.getElem?_eq_getElem hlt'] at h2
          exact h2.symm
        rw [vec_index_ok hy, bind_ok]
        obtain ⟨c, hc, hcv⟩ := spec_imp_exists (idSet_contains_spec hb y)
        rw [hc, bind_ok]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        rw [hj1, bind_ok, spec_ok]
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · show j1.val ≤ xs.length
          omega
        · show c = true ↔ xs.length = ys.length ∧ ∀ v ∈ xs.take j1.val, v ∈ ys
          rw [hj1', List.take_succ_eq_append_getElem hlt', hcv, ← hyv]
          simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
          constructor
          · intro hm
            exact ⟨hst.1, fun v hv => hv.elim (hst.2 v) (fun e => e ▸ hm)⟩
          · rintro ⟨-, hall⟩
            exact hall _ (Or.inr rfl)
        · show (if c = true then 1 else 0) + (xs.length - j1.val) < 1 + (xs.length - j.val)
          cases c <;> simp <;> omega
      · simp only [hlt, ↓reduceIte, spec_ok, true_iff]
        have hj' : j.val = xs.length := by scalar_tac
        rw [hj', List.take_length] at hst
        exact hst
  · have e1 : (alloc.vec.Vec.len a.items).val = xs.length := by
      rw [alloc.vec.Vec.len_val]; exact hxl
    have e2 : (alloc.vec.Vec.len b.items).val = ys.length := by
      rw [alloc.vec.Vec.len_val]; exact hyl
    refine ⟨by simp, ?_⟩
    have hz : (0#usize : Usize).val = 0 := by simp
    simp only [decide_eq_true_eq, hz, List.take_zero, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    constructor
    · intro h; have := congrArg UScalar.val h; omega
    · intro h; apply usize_ext; omega

end Lemma.Link.QueryTable
