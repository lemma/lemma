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

theorem eval_query_table_IdSet_union (a b : eval.query.table.IdSet) :
    Post (eval.query.table.IdSet.union a b) fun r =>
      r.items.val.length ≤ a.items.val.length + b.items.val.length ∧
        ∀ v ∈ r.items.val, v ∈ a.items.val ∨ v ∈ b.items.val := by
  unfold eval.query.table.IdSet.union
  post_walk
  rename_i s0 h0 _ s1 h1
  exact ⟨by omega, fun v hv => (h1.2 v hv).imp_left (h0.2 v)⟩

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

theorem eval_query_table_Parts_join (a b : eval.query.table.Parts) :
    Post (eval.query.table.Parts.join a b) fun q =>
      q.insts.items.val.length ≤ a.insts.items.val.length + b.insts.items.val.length ∧
        q.lists.items.val.length ≤ a.lists.items.val.length + b.lists.items.val.length ∧
          ∀ v ∈ q.lists.items.val, v ∈ a.lists.items.val ∨ v ∈ b.lists.items.val := by
  unfold eval.query.table.Parts.join
  post_walk
  rename_i l hl i hi o ho
  exact ⟨hi.1, hl⟩

theorem eval_query_table_Parts_at_top (p : eval.query.table.Parts) :
    Post (eval.query.table.Parts.at_top p) fun q =>
      q.insts.items.val.length ≤ p.insts.items.val.length := by
  unfold eval.query.table.Parts.at_top
  post_walk
  rename_i l hl i hi o ho
  exact hi.1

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

theorem eval_query_table_Rep_join {n i j l m : Nat} {cells : List eval.heap.Cell}
    (a b : eval.query.table.Rep) (ha : RepIn n cells i l a) (hb : RepIn n cells j m b) :
    Post (eval.query.table.Rep.join a b) fun q => RepIn n cells (i + j) (l + m) q := by
  unfold eval.query.table.Rep.join
  post_walk
  all_goals simp only [RepIn] at *
  all_goals try first | omega | (simp_all; done)
  all_goals
    rename_i q hq
    refine ⟨by omega, by omega, fun v hv => ?_⟩
    exact (hq.2.2 v hv).elim (ha.2.2 v) (hb.2.2 v)

/-- An outcome is no list of more than `n` elements. -/
def OutCap (n : Nat) (cells : List eval.heap.Cell) : eval.outcome.Outcome → Prop
  | .Val v => listLen cells v.val ≤ n
  | .Violation _ => True

theorem eval_query_table_Rep_of_outcome {n : Nat} (h : eval.heap.Heap) (o : eval.outcome.Outcome)
    (ho : OutCap n h.cells.val o) :
    Post (eval.query.table.Rep.of_outcome h o) fun r => RepIn n h.cells.val 1 1 r := by
  unfold eval.query.table.Rep.of_outcome
  post_walk
  all_goals simp only [RepIn, OutCap] at *
  all_goals try (simp_all; done)
  · rename_i p hp _ _ hc _ q hq
    simp only [hp, List.length_nil, List.not_mem_nil, false_or] at hq ⊢
    refine ⟨by omega, by omega, fun v hv => ?_⟩
    obtain rfl := hq.2 v hv
    exact ⟨(List.getElem?_eq_some_iff.mp hc).1, ho⟩
  · rename_i p hp _ _ _ hc _ q hq
    simp only [hp, List.length_nil, List.not_mem_nil, false_or] at hq ⊢
    refine ⟨by omega, by omega, fun v hv => ?_⟩
    obtain rfl := hq.2 v hv
    exact ⟨(List.getElem?_eq_some_iff.mp hc).1, ho⟩

theorem eval_query_table_Rep_add {n i l : Nat} (h : eval.heap.Heap) (r : eval.query.table.Rep)
    (o : eval.outcome.Outcome) (ho : OutCap n h.cells.val o) (hr : RepIn n h.cells.val i l r) :
    Post (eval.query.table.Rep.add h r o) fun q => RepIn n h.cells.val (i + 1) (l + 1) q := by
  unfold eval.query.table.Rep.add
  post_walk
  assumption

end Lemma.Size
