module
public import Proofs.Steps.ListsMono
public import Proofs.Steps.PureJunction
public import Proofs.Steps.PureGets

/-! Package S3 part B: `Pure.keep`, the elements of a filter whose condition is true. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `zip` of the first `n` elements of two lists is `zip` of the lists when `n` is at least the
shorter length. -/
theorem lb_zip_take {α β : Type} : ∀ (a : List α) (b : List β) (n : Nat),
    min a.length b.length ≤ n → (a.take n).zip (b.take n) = a.zip b
  | [], b, n, _ => by simp
  | a :: l1, [], n, _ => by simp
  | a :: l1, c :: cs, 0, h => by simp at h
  | a :: l1, c :: cs, n + 1, h => by
    simp only [List.take_succ_cons, List.zip_cons_cons]
    rw [lb_zip_take l1 cs n (by simp at h; omega)]

theorem lb_forall₂_snoc {α β : Type} {R : α → β → Prop} {l : List α} {t : List β} {a : α} {b : β}
    (h : List.Forall₂ R l t) (hab : R a b) : List.Forall₂ R (l ++ [a]) (t ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons hr _ ih => exact .cons hr ih

theorem lb_is_true {nodes : List ir.program.Node} (heap : eval.heap.Heap) {v : Usize} {x : Value}
    (h : ValueRep nodes heap.cells.val v.val x) :
    eval.cells.is_bool_value heap v true = ok x.IsTrue := by
  rw [s1_is_bool_value heap h true]
  cases x with
  | bool b => cases b <;> simp [Value.IsTrue]
  | _ => simp [Value.IsTrue]

theorem lb_keep_snoc (ts : List Thunk) (vs : List Value) (i : Nat) (ht : i < ts.length)
    (hv : i < vs.length) :
    Ir.keep (ts.take (i + 1)) (vs.take (i + 1)) =
      Ir.keep (ts.take i) (vs.take i) ++ (if vs[i].IsTrue then [ts[i]] else []) := by
  unfold Ir.keep
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hv]
  simp only [Option.toList_some]
  rw [List.zip_append (by simp [List.length_take]; omega)]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil]
  cases vs[i].IsTrue <;> simp

theorem lb_keep_loop_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (ts vs : Slice Usize) (ts' : List Thunk) (xs : List Value)
    (hts : List.Forall₂ (ThunkRep nodes heap.cells.val) (ts.val.map (·.val)) ts')
    (hvs : List.Forall₂ (ValueRep nodes heap.cells.val) (vs.val.map (·.val)) xs)
    (kept : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ ts.val.length ∧ i.val ≤ vs.val.length)
    (hk : List.Forall₂ (ThunkRep nodes heap.cells.val) (ids kept)
      (Ir.keep (ts'.take i.val) (xs.take i.val))) :
    eval.lists.keep_loop heap ts vs kept i ⦃ r =>
      List.Forall₂ (ThunkRep nodes heap.cells.val) (ids r) (Ir.keep ts' xs) ⦄ := by
  have hlt := hts.length_eq
  have hlv := hvs.length_eq
  simp only [List.length_map] at hlt hlv
  unfold eval.lists.keep_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => ts.val.length - q.2.val)
    (inv := fun q => (q.2.val ≤ ts.val.length ∧ q.2.val ≤ vs.val.length) ∧
      List.Forall₂ (ThunkRep nodes heap.cells.val) (ids q.1)
        (Ir.keep (ts'.take q.2.val) (xs.take q.2.val)))
  · rintro ⟨c, j⟩ ⟨⟨hj1, hj2⟩, hc⟩
    simp only at hj1 hj2 hc ⊢
    unfold eval.lists.keep_loop.body
    dsimp only
    by_cases h1 : j.val < ts.val.length
    · have h1' : j < Slice.len ts := by
        have := Slice.len_val ts
        show j.val < (Slice.len ts).val
        scalar_tac
      by_cases h2 : j.val < vs.val.length
      · have h2' : j < Slice.len vs := by
          have := Slice.len_val vs
          show j.val < (Slice.len vs).val
          scalar_tac
        simp only [h1', h2', ↓reduceIte]
        step as ⟨vj, hvj⟩
        have hvjr : ValueRep nodes heap.cells.val vj.val xs[j.val] := by
          obtain ⟨y, hy, hr⟩ := s1_forall₂_getElem hvs (i := j.val) (by simpa using h2)
          have hxs : xs[j.val]? = some xs[j.val] := List.getElem?_eq_getElem (by omega)
          rw [hxs] at hy
          have := Option.some.inj hy
          subst this
          simpa [hvj] using hr
        rw [lb_is_true heap hvjr]
        simp only [Std.bind_ok]
        have hjt : j.val < ts'.length := by omega
        have hjx : j.val < xs.length := by omega
        obtain ⟨y, hy, hr⟩ := s1_forall₂_getElem hts (i := j.val) (by simpa using h1)
        have hy' : ts'[j.val]? = some ts'[j.val] := List.getElem?_eq_getElem hjt
        rw [hy'] at hy
        have hyeq := Option.some.inj hy
        subst hyeq
        by_cases hT : (xs[j.val]).IsTrue = true
        · simp only [hT, ↓reduceIte]
          step as ⟨ti, hti⟩
          have hcl : c.val.length < Usize.max := by
            have h0 := hc.length_eq
            simp only [ids, List.length_map] at h0
            have h3 : (Ir.keep (ts'.take j.val) (xs.take j.val)).length ≤ j.val := by
              unfold Ir.keep
              exact (List.length_filterMap_le _ _).trans (by simp)
            have := ts.property
            scalar_tac
          step as ⟨c', hc'⟩
          step as ⟨j', hj'⟩
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hj', lb_keep_snoc ts' xs j.val hjt hjx]
          simp only [hT, ↓reduceIte]
          have hids : ids c' = ids c ++ [ts.val[j.val].val] := by
            simp only [ids, hc', hti, List.map_append, List.map_cons, List.map_nil]
            rfl
          rw [hids]
          exact lb_forall₂_snoc hc (by have := hr; rw [List.getElem_map] at this; exact this)
        · have hT' : (xs[j.val]).IsTrue = false := by simpa using hT
          simp only [hT', Bool.false_eq_true, ↓reduceIte]
          step as ⟨j', hj'⟩
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hj', lb_keep_snoc ts' xs j.val hjt hjx]
          simp only [hT', Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact hc
      · have h2' : ¬ j < Slice.len vs := by
          have := Slice.len_val vs
          intro h; have : j.val < (Slice.len vs).val := h
          scalar_tac
        simp only [h1', h2', ↓reduceIte, spec_ok]
        have hj : j.val = vs.val.length := by omega
        have := lb_zip_take ts' xs j.val (by omega)
        unfold Ir.keep at hc ⊢
        rw [this] at hc
        exact hc
    · have h1' : ¬ j < Slice.len ts := by
        have := Slice.len_val ts
        intro h; have : j.val < (Slice.len ts).val := h
        scalar_tac
      simp only [h1', ↓reduceIte, spec_ok]
      have hj : j.val = ts.val.length := by omega
      have := lb_zip_take ts' xs j.val (by omega)
      unfold Ir.keep at hc ⊢
      rw [this] at hc
      exact hc
  · exact ⟨hi, hk⟩

theorem pure_keep : Pure.keep := by
  intro ctx heap c ts vs ts' xs _ hts hvs
  obtain ⟨r, hr, hp⟩ := spec_imp_exists (lb_keep_loop_spec heap ts vs ts' xs hts hvs
    (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp [ids, Ir.keep]))
  exact ⟨r, hr, hp⟩

end Lemma.Link
