module
public import Proofs.Sites.U11Units
public import Proofs.Plan.MeasuresDimSpec
public import Proofs.Plan.MeasuresWideSpec
public import Proofs.Query.RustHnf

/-! `graph::dense`: the entries of a dimension (`Wide` exponents, measures without duplicates) at
columns of measures, 0 where it has none, are the exponents `wval` (`dense_spec`). And a list of
measures and exponents that are not zero, ascending, whose exponents are those of a dimension, has
the measures `Hnf.dimAxes` of the dimension (`keys_eq_dimAxes`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.Meas Lemma.Link.QueryHnf Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-- The measures of a list of measures and exponents. -/
def keysN (l : List (Usize × plan.measures.Wide)) : List Nat := l.map (·.1.val)

theorem wval_nil (m : Nat) : wval [] m = 0 := rfl

theorem wval_cons (p : Usize × plan.measures.Wide) (l : List (Usize × plan.measures.Wide))
    (m : Nat) : wval (p :: l) m = (if p.1.val = m then wint p.2 else 0) + wval l m := by
  unfold wval
  by_cases h : p.1.val = m
  · simp [h]
  · simp [h]

theorem wval_append (l l' : List (Usize × plan.measures.Wide)) (m : Nat) :
    wval (l ++ l') m = wval l m + wval l' m := by
  unfold wval
  simp [List.filter_append]

theorem wval_of_not_mem {l : List (Usize × plan.measures.Wide)} {m : Nat} (h : m ∉ keysN l) :
    wval l m = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [keysN, List.map_cons, List.mem_cons, not_or] at h
    rw [wval_cons, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h.1)), ih h.2]
    simp

theorem wval_of_mem {l : List (Usize × plan.measures.Wide)} (hnd : (keysN l).Nodup)
    {p : Usize × plan.measures.Wide} (hp : p ∈ l) : wval l p.1.val = wint p.2 := by
  induction l with
  | nil => cases hp
  | cons q l ih =>
    simp only [keysN, List.map_cons, List.nodup_cons] at hnd
    rw [wval_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), wval_of_not_mem hnd.1]
      simp
    · have hne : q.1.val ≠ p.1.val := by
        intro he
        exact hnd.1 (he ▸ List.mem_map_of_mem hp)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ih hnd.2 hp]
      simp

/-- An ascending list of measures with exponents that are not zero, whose exponents are those of
a dimension, has the measures of the dimension in order. -/
theorem keys_eq_dimAxes {l : List (Usize × plan.measures.Wide)} {f : Dimension}
    (hs : (keysN l).Pairwise (· < ·)) (hnz : ∀ p ∈ l, wint p.2 ≠ 0)
    (hv : ∀ m, wval l m = f m) : keysN l = dimAxes f := by
  have hnd : (keysN l).Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  unfold dimAxes
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hs.imp Nat.le_of_lt)
    (Finset.pairwise_sort _ _)
  rw [List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup _ _)]
  intro a
  rw [Finset.mem_sort, Finsupp.mem_support_iff, ← hv a]
  constructor
  · intro ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    rw [wval_of_mem hnd hp]
    exact hnz p hp
  · intro ha
    by_contra hn
    exact ha (wval_of_not_mem hn)

/-! ## `dense` -/

/-- The end of a body of a loop over one state: the next index. -/
theorem step_tail2 {α γ : Type} {Q : ControlFlow (α × Usize) γ → Prop} (j : Usize)
    (hj : j.val + 1 ≤ Usize.max) (a : α)
    (hQ : ∀ j1 : Usize, j1.val = j.val + 1 → Q (cont (a, j1))) :
    (do
      let r2 ← j + 1#usize
      ok (cont (a, r2)) : Result (ControlFlow (α × Usize) γ)) ⦃ Q ⦄ := by
  obtain ⟨j1, hj1e, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
  rw [hj1e, bind_ok, spec_ok]
  exact hQ j1 (by simpa using hj1v)

theorem wint_signed (w : plan.measures.Wide) :
    wint w = signedVal w.negative (Natural.value w.magnitude) := by
  unfold wint signedVal; rfl

/-- The inner loop of `dense`: the exponent of the column `col`. -/
theorem dense_inner_spec (dim : Slice (Usize × plan.measures.Wide)) (columns : Slice Usize)
    (hwf : ∀ p ∈ dim.val, Natural.Wf p.2.magnitude) (hnd : (keysN dim.val).Nodup)
    (c : Usize) {col : Usize} (hcol : columns.val[c.val]? = some col)
    (x : eval.query.hnf.Integer) (j : Usize) (hj : j.val ≤ dim.val.length)
    (hx : QueryHnf.IntRep x (wval (dim.val.take j.val) col.val)) :
    eval.query.graph.dense_loop0_loop0 dim columns c x j ⦃ y =>
      QueryHnf.IntRep y (wval dim.val col.val) ⦄ := by
  unfold eval.query.graph.dense_loop0_loop0
  have hdl : dim.val.length ≤ Usize.max := dim.property
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.hnf.Integer × Usize => dim.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ dim.val.length ∧
      QueryHnf.IntRep q.1 (wval (dim.val.take q.2.val) col.val))
  · rintro ⟨x, j⟩ ⟨hj, hx⟩
    dsimp only at hj hx ⊢
    unfold eval.query.graph.dense_loop0_loop0.body
    by_cases hlt : j < Slice.len dim
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < dim.val.length := by scalar_tac
      obtain ⟨⟨i1, w⟩, hp⟩ : ∃ p, dim.val[j.val]? = some p :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hpv : dim.val[j.val] = (i1, w) := (List.getElem?_eq_some_iff.mp hp).2
      rw [slice_at j hp, bind_ok]
      simp only [uncurry_apply_pair]
      rw [slice_at c hcol, bind_ok]
      have htake : dim.val.take (j.val + 1) = dim.val.take j.val ++ [(i1, w)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt', hpv]
        rfl
      by_cases heq : i1 = col
      · simp only [heq, ↓reduceIte]
        rw [natural_clone_eq, bind_ok]
        have hw : Natural.Wf w.magnitude := hwf (i1, w) (List.mem_of_getElem? hp)
        obtain ⟨x1, hx1, hx1v, -⟩ := spec_imp_exists (signed_spec w.negative hw)
        unfold eval.query.hnf.from_sign_magnitude
        rw [hx1, bind_ok]
        refine step_tail2 j (by omega) x1 (fun j1 hj1v => ?_)
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hj1v, htake, wval_append, wval_cons, wval_nil]
        have h0 : wval (dim.val.take j.val) col.val = 0 := by
          apply wval_of_not_mem
          intro hm
          have hnd' := hnd
          rw [keysN, ← List.take_append_drop (j.val) dim.val, List.map_append,
            List.drop_eq_getElem_cons hlt', hpv, List.map_cons] at hnd'
          have := List.disjoint_of_nodup_append hnd'
          exact this (by unfold keysN at hm; simpa using hm) (by simp [heq])
        rw [h0, ite_eq_left_of_eq_true _ _ (eq_true (by rw [heq]))]
        dsimp only
        rw [wint_signed]
        simpa using hx1v
      · simp only [heq, ↓reduceIte, bind_ok]
        refine step_tail2 j (by omega) x (fun j1 hj1v => ?_)
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        have hne : i1.val ≠ col.val := fun h => heq (UScalar.eq_of_val_eq h)
        rw [hj1v, htake, wval_append, wval_cons, wval_nil, ite_eq_right_of_eq_false _ _ (eq_false hne)]
        simpa using hx
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = dim.val.length := by
        have : ¬ j.val < dim.val.length := by scalar_tac
        omega
      rw [this, List.take_length] at hx
      exact hx
  · exact ⟨hj, hx⟩

/-- `dense`: the exponents of the dimension at the columns. -/
theorem dense_spec (dim : Slice (Usize × plan.measures.Wide)) (columns : Slice Usize)
    (hwf : ∀ p ∈ dim.val, Natural.Wf p.2.magnitude) (hnd : (keysN dim.val).Nodup) :
    eval.query.graph.dense dim columns ⦃ v =>
      QueryHnf.RowRep v.val (columns.val.map fun c => wval dim.val c.val) ⦄ := by
  unfold eval.query.graph.dense eval.query.graph.dense_loop0
  have hcl : columns.val.length ≤ Usize.max := columns.property
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.query.hnf.Integer × Usize =>
      columns.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ columns.val.length ∧
      QueryHnf.RowRep q.1.val ((columns.val.take q.2.val).map fun c => wval dim.val c.val))
  · rintro ⟨v, c⟩ ⟨hc, hv⟩
    dsimp only at hc hv ⊢
    unfold eval.query.graph.dense_loop0.body
    by_cases hlt : c < Slice.len columns
    · simp only [hlt, ↓reduceIte]
      have hlt' : c.val < columns.val.length := by scalar_tac
      obtain ⟨col, hcol⟩ : ∃ x, columns.val[c.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hcolv : columns.val[c.val] = col := (List.getElem?_eq_some_iff.mp hcol).2
      obtain ⟨z, hz, hzv⟩ := spec_imp_exists QueryHnf.zero_spec
      rw [hz, bind_ok]
      obtain ⟨x1, hx1, hx1v⟩ := spec_imp_exists (dense_inner_spec dim columns hwf hnd c hcol z
        0#usize (by simp) (by simpa [wval] using hzv))
      rw [hx1, bind_ok]
      have hvl : v.val.length = c.val := by
        have := hv.length_eq; simp at this; omega
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x1 (by omega))
      rw [hv1, bind_ok]
      refine step_tail2 c (by omega) v1 (fun c1 hc1v => ?_)
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hv1v, hc1v, List.take_add_one, List.getElem?_eq_getElem hlt', hcolv]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      exact List.rel_append hv (List.Forall₂.cons hx1v List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : c.val = columns.val.length := by
        have : ¬ c.val < columns.val.length := by scalar_tac
        omega
      rw [this, List.take_length] at hv
      exact hv
  · exact ⟨by simp, by simp [QueryHnf.RowRep, alloc.vec.Vec.with_capacity]⟩

end Lemma.Link.RoomUnit
