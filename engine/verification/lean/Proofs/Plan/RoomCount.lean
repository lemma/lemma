module
public import Proofs.CommonRust
public import Specification.Link.Functions

/-! Arithmetic of the planner's room check. The sentinel is one past the largest
permitted count. It is also used for evidence trees whose expansion is too large. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.PlanRoom

def Counted (n : Nat) : core.result.Result Usize eval.storage.Stop → Prop
  | .Ok k => k.val = n ∧ k.val ≤ stepRoom
  | .Err s => s = .Index ∧ stepRoom < n

theorem count_spec (n k : Usize) (hn : n.val ≤ stepRoom) :
    plan.room.count n k ⦃ r => Counted (n.val + k.val) r ⦄ := by
  unfold plan.room.count
  step as ⟨m, hm⟩
  have limit : m.val = stepRoom := by scalar_tac
  step as ⟨rest, hr⟩
  by_cases over : k > rest
  · have : rest.val < k.val := over
    simp only [over, ite_true, spec_ok, Counted]
    exact ⟨trivial, by omega⟩
  · have : k.val ≤ rest.val := le_of_not_gt over
    simp only [over, ite_false]
    step as ⟨total, ht⟩
    simp only [Counted]
    exact ⟨by omega, by omega⟩

theorem larger_spec (a b : Usize) :
    plan.room.larger a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold plan.room.larger
  split
  · rename_i h
    simp only [spec_ok]
    exact (max_eq_right (le_of_lt (show a.val < b.val from h))).symm
  · rename_i h
    simp only [spec_ok]
    exact (max_eq_left (le_of_not_gt (show ¬ a.val < b.val from h))).symm

theorem add_size_spec (a b : Usize) :
    plan.room.add_size a b ⦃ r => r.val = min (a.val + b.val) (stepRoom + 1) ⦄ := by
  unfold plan.room.add_size
  step as ⟨m, hm⟩
  have limit : m.val = stepRoom := by scalar_tac
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  step as ⟨sentinel, hs⟩
  by_cases large : a ≥ sentinel
  · have : sentinel.val ≤ a.val := large
    simp only [large, ite_true, spec_ok]
    omega
  · have : a.val < sentinel.val := lt_of_not_ge large
    simp only [large, ite_false]
    step as ⟨left, hl⟩
    by_cases largeB : b ≥ left
    · have : left.val ≤ b.val := largeB
      simp only [largeB, ite_true, spec_ok]
      omega
    · have : b.val < left.val := lt_of_not_ge largeB
      simp only [largeB, ite_false]
      step as ⟨sum, hsum⟩
      omega

/-- A running maximum records precisely which bounds contain the prefix seen so far. -/
def Prefix {α : Type} (xs : List α) (fits : α → Nat → Prop) (i m : Nat) : Prop :=
  ∀ n, m ≤ n ↔ ∀ x ∈ xs.take i, fits x n

theorem Prefix.next {α : Type} {xs : List α} {fits : α → Nat → Prop}
    {i m k : Nat} {x : α} (old : Prefix xs fits i m) (atIndex : xs[i]? = some x)
    (current : ∀ n, k ≤ n ↔ fits x n) : Prefix xs fits (i + 1) (max m k) := by
  intro n
  rw [max_le_iff, old, current, List.take_add_one, atIndex]
  simp [or_imp, forall_and]

theorem largest_id_spec (ds : Slice Usize) :
    plan.room.largest_id ds ⦃ r => ∀ n, r.val ≤ n ↔ ∀ d ∈ ds.val, d.val ≤ n ⦄ := by
  unfold plan.room.largest_id plan.room.largest_id_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => ds.val.length - q.2.val)
    (inv := fun q => Prefix ds.val (fun d n => d.val ≤ n) q.2.val q.1.val)
  · rintro ⟨m, i⟩ prev
    dsimp only at prev ⊢
    unfold plan.room.largest_id_loop.body
    have len : (Slice.len ds).val = ds.val.length := by simp
    by_cases h : i < Slice.len ds
    · have hlt : i.val < ds.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem hlt
      simp only [h, ↓reduceIte, typ_slice_index _ i _ get, bind_ok]
      step with larger_spec m ds.val[i.val] as ⟨next, hn⟩
      step as ⟨j, hj⟩
      refine ⟨?_, by omega⟩
      rw [hj, hn]
      exact prev.next get (fun _ => Iff.rfl)
    · have stop : ds.val.length ≤ i.val := by scalar_tac
      simp only [h, ↓reduceIte, spec_ok]
      simpa only [Prefix, List.take_of_length_le stop] using prev
  · simp [Prefix]

theorem largest_dimension_spec (d : alloc.vec.Vec (Usize × I64)) :
    plan.room.largest_measure (.Dimension d) ⦃ r =>
      ∀ n, r.val ≤ n ↔ ∀ p ∈ d.val, p.1.val ≤ n ⦄ := by
  unfold plan.room.largest_measure plan.room.largest_measure_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => d.val.length - q.2.val)
    (inv := fun q => Prefix d.val (fun p n => p.1.val ≤ n) q.2.val q.1.val)
  · rintro ⟨m, i⟩ prev
    dsimp only at prev ⊢
    unfold plan.room.largest_measure_loop.body
    by_cases h : i < alloc.vec.Vec.len d
    · have hlt : i.val < d.val.length := by scalar_tac
      obtain ⟨⟨a, b⟩, get⟩ : ∃ p, d.val[i.val]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
      simp only [h, ↓reduceIte, vec_at i get, bind_ok]
      step with larger_spec m a as ⟨next, hn⟩
      step as ⟨j, hj⟩
      refine ⟨?_, by omega⟩
      rw [hj, hn]
      exact prev.next get (fun _ => Iff.rfl)
    · have stop : d.val.length ≤ i.val := by scalar_tac
      simp only [h, ↓reduceIte, spec_ok]
      simpa only [Prefix, List.take_of_length_le stop] using prev
  · simp [Prefix]

def rows (t : ir.program.Table) : Nat := t.rows.val.length

theorem count_rows_spec (n : Usize) (ts : Slice ir.program.Table) (hn : n.val ≤ stepRoom) :
    plan.room.count_rows n ts ⦃ r => Counted (n.val + (ts.val.map rows).sum) r ⦄ := by
  unfold plan.room.count_rows plan.room.count_rows_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => ts.val.length - q.2.val)
    (inv := fun q => q.1.val ≤ stepRoom ∧
      q.1.val + ((ts.val.drop q.2.val).map rows).sum = n.val + (ts.val.map rows).sum)
  · rintro ⟨m, i⟩ ⟨room, rest⟩
    dsimp only at room rest ⊢
    unfold plan.room.count_rows_loop.body
    have len : (Slice.len ts).val = ts.val.length := by simp
    by_cases h : i < Slice.len ts
    · have hlt : i.val < ts.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons, rows] at rest
      simp only [h, ↓reduceIte, typ_slice_index _ i _ (List.getElem?_eq_getElem hlt), bind_ok]
      step with count_spec m (alloc.vec.Vec.len ts.val[i.val].rows) room as ⟨r, hr⟩
      cases r with
      | Err s =>
        simp only [Counted, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hr
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Counted]
        exact ⟨hr.1, by omega⟩
      | Ok total =>
        simp only [Counted, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨j, hj⟩
        rw [hj]
        exact ⟨by omega, by omega, by omega⟩
    · have stop : ts.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le stop, List.map_nil, List.sum_nil, Nat.add_zero] at rest
      simp only [h, ↓reduceIte, spec_ok, Counted]
      exact ⟨rest, by omega⟩
  · simp [hn]

def definitionItems (d : ir.program.Definition) : Nat :=
  d.members.val.length + d.tables.val.length + (d.tables.val.map rows).sum

theorem count_definitions_spec (n : Usize) (ds : Slice ir.program.Definition) (hn : n.val ≤ stepRoom) :
    plan.room.count_definitions n ds ⦃ r => Counted (n.val + (ds.val.map definitionItems).sum) r ⦄ := by
  unfold plan.room.count_definitions plan.room.count_definitions_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => ds.val.length - q.2.val)
    (inv := fun q => q.1.val ≤ stepRoom ∧
      q.1.val + ((ds.val.drop q.2.val).map definitionItems).sum = n.val + (ds.val.map definitionItems).sum)
  · rintro ⟨m, i⟩ ⟨room, rest⟩
    dsimp only at room rest ⊢
    unfold plan.room.count_definitions_loop.body
    have len : (Slice.len ds).val = ds.val.length := by simp
    by_cases h : i < Slice.len ds
    · have hlt : i.val < ds.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons, definitionItems] at rest
      simp only [h, ↓reduceIte, typ_slice_index _ i _ (List.getElem?_eq_getElem hlt), bind_ok]
      step with count_spec m (alloc.vec.Vec.len ds.val[i.val].members) room as ⟨r, hr⟩
      cases r with
      | Err s =>
        simp only [Counted, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hr
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Counted]
        exact ⟨hr.1, by omega⟩
      | Ok members =>
        simp only [Counted, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with count_spec members (alloc.vec.Vec.len ds.val[i.val].tables) hr.2 as ⟨r, ht⟩
        cases r with
        | Err s =>
          simp only [Counted, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ht
          simp [
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Counted]
          exact ⟨ht.1, by omega⟩
        | Ok tables =>
          simp only [Counted, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ht
          simp only [bind_ok]
          step with count_rows_spec tables (alloc.vec.Vec.deref ds.val[i.val].tables) ht.2 as ⟨r, hs⟩
          cases r with
          | Err s =>
            simp only [Counted, deref_val] at hs
            simp [
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Counted]
            exact ⟨hs.1, by omega⟩
          | Ok total =>
            simp only [Counted, deref_val] at hs
            simp only [bind_ok]
            step as ⟨j, hj⟩
            rw [hj]
            exact ⟨by omega, by omega, by omega⟩
    · have stop : ds.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le stop, List.map_nil, List.sum_nil, Nat.add_zero] at rest
      simp only [h, ↓reduceIte, spec_ok, Counted]
      exact ⟨rest, by omega⟩
  · simp [hn]

end Lemma.Link.PlanRoom
