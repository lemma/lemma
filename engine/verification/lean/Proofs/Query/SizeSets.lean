module

public import Proofs.Query.SizeBase
public import Proofs.Query.DecisionSet

/-! The sizes of the sets, the sets of outcomes and the records of the query of the Rust
(`table.rs`): what a union holds is at most what its two sides hold. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link.QueryTable

/-! ## Sets of ids -/

theorem eval_query_table_IdSet_new :
    Post eval.query.table.IdSet.new fun s => s.items.val = [] := by
  rw [new_ids]
  post_walk
  rfl

theorem eval_query_table_IdSet_insert (s : eval.query.table.IdSet) (id : Usize) :
    Post (eval.query.table.IdSet.insert s id) fun r =>
      r.2.items.val.length ≤ s.items.val.length + 1 ∧
        ∀ v ∈ r.2.items.val, v ∈ s.items.val ∨ v = id := by
  rw [insert_id]
  post_walk
  · next h => simp [h]
  · exact ⟨Nat.le_succ _, fun v h => .inl h⟩

theorem insert_all_direct (s o : eval.query.table.IdSet) :
    Post (eval.query.table.IdSet.try_insert_all directIds s o ()) fun r =>
      (∃ flag, r.1 = .Ok flag) ∧ r.2.1.items.val.length ≤ s.items.val.length + o.items.val.length ∧
        ∀ v ∈ r.2.1.items.val, v ∈ s.items.val ∨ v ∈ o.items.val := by
  unfold eval.query.table.IdSet.try_insert_all eval.query.table.IdSet.try_insert_all_loop
  refine post_loop (fun x => x.2.2.2.val ≤ o.items.val.length ∧
    x.1.items.val.length ≤ s.items.val.length + x.2.2.2.val ∧
      ∀ v ∈ x.1.items.val, v ∈ s.items.val ∨ v ∈ o.items.val)
    ⟨Nat.zero_le _, Nat.le_refl _, fun v h => .inl h⟩ ?_
  rintro ⟨s1, ⟨⟩, b, i⟩ ⟨h1, h2, h3⟩
  simp only [eval.query.table.IdSet.try_insert_all_loop.body,direct_insert_id,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  post_walk
  · exact ⟨⟨_,rfl⟩,by post_done, h3⟩
  · rename_i hi x hx _ s2 hs _ j hj
    refine ⟨by post_done, by post_done, fun v hv => ?_⟩
    rcases hs.2 v hv with h | rfl
    · exact h3 v h
    · exact .inr (List.mem_of_getElem? hx)
  · rename_i hi x hx _ s2 hs _ j hj
    refine ⟨by post_done, by post_done, fun v hv => ?_⟩
    rcases hs.2 v hv with h | rfl
    · exact h3 v h
    · exact .inr (List.mem_of_getElem? hx)

theorem eval_query_table_IdSet_insert_all (s o : eval.query.table.IdSet) :
    Post (eval.query.table.IdSet.insert_all s o) fun r =>
      r.2.items.val.length ≤ s.items.val.length + o.items.val.length ∧
        ∀ v ∈ r.2.items.val, v ∈ s.items.val ∨ v ∈ o.items.val := by
  unfold eval.query.table.IdSet.insert_all
  apply post_bind (insert_all_direct s o)
  rintro ⟨r,t,⟨⟩⟩ ⟨⟨flag,eq⟩,h⟩
  change r = _ at eq
  subst r
  simp only [uncurry,plan.types.copied,bind_ok,post_ok]
  exact h

theorem try_copy_ids_direct (s : eval.query.table.IdSet) :
    Post (eval.query.table.IdSet.try_copy directIds s ()) fun r =>
      ∃ dst, r.1 = .Ok dst ∧ dst.items.val.length ≤ s.items.val.length ∧
        ∀ v ∈ dst.items.val, v ∈ s.items.val := by
  unfold eval.query.table.IdSet.try_copy
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  apply post_bind eval_query_table_IdSet_new
  intro t ht
  apply post_bind (insert_all_direct t s)
  rintro ⟨r,d,⟨⟩⟩ ⟨⟨flag,eq⟩,h⟩
  change r = _ at eq
  subst r
  simpa [uncurry,post_ok,ht] using h

theorem eval_query_table_IdSet_copy (s : eval.query.table.IdSet) :
    Post (eval.query.table.IdSet.copy s) fun r =>
      r.items.val.length ≤ s.items.val.length ∧ ∀ v ∈ r.items.val, v ∈ s.items.val := by
  unfold eval.query.table.IdSet.copy
  apply post_bind (try_copy_ids_direct s)
  rintro ⟨r,⟨⟩⟩ ⟨dst,eq,h⟩
  change r = _ at eq
  subst r
  exact post_ok.mpr h

/-! ## Parts -/

theorem eval_query_table_Parts_empty :
    Post eval.query.table.Parts.empty fun p =>
      p.insts.items.val = [] ∧ p.lists.items.val = [] := by
  rw [Lemma.Link.QueryTable.empty_parts]
  post_walk
  exact ⟨by assumption, by assumption⟩

theorem try_copy_parts_direct (p : eval.query.table.Parts) :
    Post (eval.query.table.Parts.try_copy directIds p ()) fun r =>
      ∃ q, r.1 = .Ok q ∧ q.insts.items.val.length ≤ p.insts.items.val.length ∧
        q.lists.items.val.length ≤ p.lists.items.val.length ∧
          ∀ v ∈ q.lists.items.val, v ∈ p.lists.items.val := by
  unfold eval.query.table.Parts.try_copy
  apply post_bind (try_copy_ids_direct p.lists)
  rintro ⟨r,⟨⟩⟩ ⟨ls,eq,hl⟩
  change r = _ at eq
  subst r
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply post_bind (try_copy_ids_direct p.insts)
  rintro ⟨r,⟨⟩⟩ ⟨ins,eq,hi⟩
  change r = _ at eq
  subst r
  simp only [uncurry,bind_ok]
  apply post_bind (try_copy_ids_direct p.other)
  rintro ⟨r,⟨⟩⟩ ⟨other,eq,-⟩
  change r = _ at eq
  subst r
  simp only [uncurry,bind_ok,post_ok]
  exact ⟨_,rfl,hi.1,hl⟩

theorem eval_query_table_Parts_copy (p : eval.query.table.Parts) :
    Post (eval.query.table.Parts.copy p) fun q =>
      q.insts.items.val.length ≤ p.insts.items.val.length ∧
        q.lists.items.val.length ≤ p.lists.items.val.length ∧
          ∀ v ∈ q.lists.items.val, v ∈ p.lists.items.val := by
  unfold eval.query.table.Parts.copy
  apply post_bind (try_copy_parts_direct p)
  rintro ⟨r,⟨⟩⟩ ⟨dst,eq,h⟩
  change r = _ at eq
  subst r
  exact post_ok.mpr h

/-! ## Sets of outcomes -/

theorem eval_query_table_Rep_empty :
    Post eval.query.table.Rep.empty fun r => ∀ n cells i l, RepIn n cells i l r := by
  rw [Lemma.Link.QueryTable.empty_rep]
  post_walk
  rename_i p hp
  intro n cells i l
  simp [RepIn, hp]

theorem try_copy_rep_direct {n : Nat} {cells : List eval.heap.Cell} {i l : Nat}
    (r : eval.query.table.Rep) (h : RepIn n cells i l r) :
    Post (eval.query.table.Rep.try_copy directIds r ()) fun x =>
      ∃ q, x.1 = .Ok q ∧ RepIn n cells i l q := by
  cases r with
  | Single v => exact post_ok.mpr ⟨_,rfl,h⟩
  | Top p | Plain _ p =>
    unfold eval.query.table.Rep.try_copy
    apply post_bind (try_copy_parts_direct p)
    rintro ⟨r,⟨⟩⟩ ⟨dst,eq,hq⟩
    change r = _ at eq
    subst r
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,post_ok]
    refine ⟨_,rfl,?_⟩
    first
    | exact hq.1.trans h
    | exact ⟨hq.1.trans h.1, hq.2.1.trans h.2.1, fun v hv => h.2.2 v (hq.2.2 v hv)⟩

theorem eval_query_table_Rep_copy {n i l : Nat} {cells : List eval.heap.Cell}
    (r : eval.query.table.Rep) (h : RepIn n cells i l r) :
    Post (eval.query.table.Rep.copy r) fun q => RepIn n cells i l q := by
  unfold eval.query.table.Rep.copy
  apply post_bind (try_copy_rep_direct r h)
  rintro ⟨result,⟨⟩⟩ ⟨dst,eq,hq⟩
  change result = _ at eq
  subst result
  exact post_ok.mpr hq

theorem eval_query_table_Rep_lists {n i l : Nat} {cells : List eval.heap.Cell}
    (r : eval.query.table.Rep) (hr : RepIn n cells i l r) :
    Post (eval.query.table.Rep.lists r) fun v => v.val.length ≤ l ∧
      ListsIn n cells v.val := by
  cases r with
  | Top _ | Single _ => simp [eval.query.table.Rep.lists,post_ok,ListsIn,Std.Array.empty]
  | Plain _ _ => rw [eval.query.table.Rep.lists,post_ok,Lemma.Proofs.deref_val]; exact hr.2

end Lemma.Size
