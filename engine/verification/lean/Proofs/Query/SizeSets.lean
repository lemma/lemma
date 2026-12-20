module

public import Proofs.Query.SizeBase

/-! The sizes of the sets, the sets of outcomes and the records of the query of the Rust
(`table.rs`): what a union holds is at most what its two sides hold. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

/-! ## Sets of ids -/

theorem eval_query_table_IdSet_new :
    Post eval.query.table.IdSet.new fun s => s.items.val = [] := by
  unfold eval.query.table.IdSet.new
  post_walk
  rfl

theorem eval_query_table_IdSet_insert (s : eval.query.table.IdSet) (id : Usize) :
    Post (eval.query.table.IdSet.insert s id) fun r =>
      r.2.items.val.length ≤ s.items.val.length + 1 ∧
        ∀ v ∈ r.2.items.val, v ∈ s.items.val ∨ v = id := by
  unfold eval.query.table.IdSet.insert
  post_walk
  · next h => simp [h]
  · exact ⟨Nat.le_succ _, fun v h => .inl h⟩

theorem eval_query_table_IdSet_insert_all (s o : eval.query.table.IdSet) :
    Post (eval.query.table.IdSet.insert_all s o) fun r =>
      r.2.items.val.length ≤ s.items.val.length + o.items.val.length ∧
        ∀ v ∈ r.2.items.val, v ∈ s.items.val ∨ v ∈ o.items.val := by
  unfold eval.query.table.IdSet.insert_all eval.query.table.IdSet.insert_all_loop
  refine post_loop (fun x => x.2.2.val ≤ o.items.val.length ∧
    x.1.items.val.length ≤ s.items.val.length + x.2.2.val ∧
      ∀ v ∈ x.1.items.val, v ∈ s.items.val ∨ v ∈ o.items.val)
    ⟨Nat.zero_le _, Nat.le_refl _, fun v h => .inl h⟩ ?_
  rintro ⟨s1, b, i⟩ ⟨h1, h2, h3⟩
  simp only [eval.query.table.IdSet.insert_all_loop.body]
  post_walk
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
  · exact ⟨by post_done, h3⟩

theorem eval_query_table_IdSet_copy (s : eval.query.table.IdSet) :
    Post (eval.query.table.IdSet.copy s) fun r =>
      r.items.val.length ≤ s.items.val.length ∧ ∀ v ∈ r.items.val, v ∈ s.items.val := by
  unfold eval.query.table.IdSet.copy
  post_walk
  rename_i s0 h0 _ s1 h1
  simpa [h0] using h1

/-! ## Parts -/

theorem eval_query_table_Parts_empty :
    Post eval.query.table.Parts.empty fun p =>
      p.insts.items.val = [] ∧ p.lists.items.val = [] := by
  unfold eval.query.table.Parts.empty
  post_walk
  exact ⟨by assumption, by assumption⟩

theorem eval_query_table_Parts_copy (p : eval.query.table.Parts) :
    Post (eval.query.table.Parts.copy p) fun q =>
      q.insts.items.val.length ≤ p.insts.items.val.length ∧
        q.lists.items.val.length ≤ p.lists.items.val.length ∧
          ∀ v ∈ q.lists.items.val, v ∈ p.lists.items.val := by
  unfold eval.query.table.Parts.copy
  post_walk
  rename_i l hl i hi o ho
  exact ⟨hi.1, hl⟩

/-! ## Sets of outcomes -/

theorem eval_query_table_Rep_empty :
    Post eval.query.table.Rep.empty fun r => ∀ n cells i l, RepIn n cells i l r := by
  unfold eval.query.table.Rep.empty
  post_walk
  rename_i p hp
  intro n cells i l
  simp [RepIn, hp]

theorem eval_query_table_Rep_copy {n i l : Nat} {cells : List eval.heap.Cell}
    (r : eval.query.table.Rep) (h : RepIn n cells i l r) :
    Post (eval.query.table.Rep.copy r) fun q => RepIn n cells i l q := by
  unfold eval.query.table.Rep.copy
  post_walk
  · rename_i q hq
    exact hq.1.trans h
  · exact h
  · rename_i q hq
    exact ⟨hq.1.trans h.1, hq.2.1.trans h.2.1, fun v hv => h.2.2 v (hq.2.2 v hv)⟩

end Lemma.Size
