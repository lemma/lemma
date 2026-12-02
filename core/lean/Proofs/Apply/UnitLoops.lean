module
public import Proofs.Apply.Rule
public import Proofs.Steps.ListsMemo
public import Proofs.F1.Kit

/-! Package R4: the loops of `step_unit`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Lemma.Link.Lists

theorem factors_forall₂ {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) :
    List.Forall₂ (fun (f : ir.program.Factor) (x : Expr × Nat × Nat × Int) =>
      ExprRep nodes f.instance.val x.1 ∧ NatRep f.measure x.2.1 ∧ NatRep f.unit x.2.2.1 ∧
        IntRep f.exponent x.2.2.2) fs fl := by
  induction fs generalizing fl with
  | nil => cases h; exact .nil
  | cons f fs ih =>
    cases h with
    | cons he hm hu hz hr => exact .cons ⟨he, hm, hu, hz⟩ (ih hr)

theorem take_succ_map {α β : Type} (f : α → β) (l : List α) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).map f = (l.take k).map f ++ [f l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.map_append]
  simp

theorem unit_loop0_spec (factors : Slice ir.program.Factor) (exprs : alloc.vec.Vec Usize)
    (names : alloc.vec.Vec (Usize × Usize)) (exps : alloc.vec.Vec I64)
    (mexps : alloc.vec.Vec (Usize × I64)) (i : Usize) (hi : i.val ≤ factors.val.length)
    (h1 : exprs.val = (factors.val.take i.val).map (·.instance))
    (h2 : names.val = (factors.val.take i.val).map fun f => (f.measure, f.unit))
    (h3 : exps.val = (factors.val.take i.val).map (·.exponent))
    (h4 : mexps.val = (factors.val.take i.val).map fun f => (f.measure, f.exponent)) :
    eval.steps.step_unit_loop0 factors exprs names exps mexps i ⦃ r =>
      r.1.val = factors.val.map (·.instance) ∧
      r.2.1.val = factors.val.map (fun f => (f.measure, f.unit)) ∧
      r.2.2.1.val = factors.val.map (·.exponent) ∧
      r.2.2.2.val = factors.val.map (fun f => (f.measure, f.exponent)) ⦄ := by
  unfold eval.steps.step_unit_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec I64 ×
      alloc.vec.Vec (Usize × I64) × Usize) => factors.val.length - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ factors.val.length ∧
      q.1.val = (factors.val.take q.2.2.2.2.val).map (·.instance) ∧
      q.2.1.val = (factors.val.take q.2.2.2.2.val).map (fun f => (f.measure, f.unit)) ∧
      q.2.2.1.val = (factors.val.take q.2.2.2.2.val).map (·.exponent) ∧
      q.2.2.2.1.val = (factors.val.take q.2.2.2.2.val).map (fun f => (f.measure, f.exponent)))
  · rintro ⟨e, n, x, m, k⟩ ⟨hk, g1, g2, g3, g4⟩
    simp only at hk g1 g2 g3 g4 ⊢
    unfold eval.steps.step_unit_loop0.body
    dsimp only
    by_cases hlt : k < Slice.len factors
    · have hlt' : k.val < factors.val.length := by
        have := Slice.len_val factors
        scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [slice_index_ok factors k _ (List.getElem?_eq_getElem hlt')]
      simp only [bind_ok]
      have hlen : k.val < Usize.max := by scalar_tac
      have l1 : e.val.length < Usize.max := by rw [g1]; simp; omega
      have l2 : n.val.length < Usize.max := by rw [g2]; simp; omega
      have l3 : x.val.length < Usize.max := by rw [g3]; simp; omega
      have l4 : m.val.length < Usize.max := by rw [g4]; simp; omega
      step as ⟨e', he'⟩
      step as ⟨n', hn'⟩
      step as ⟨x', hx'⟩
      step as ⟨m', hm'⟩
      step as ⟨k', hk'⟩
      have hk1 : k'.val = k.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩ <;> rw [hk1, take_succ_map _ _ _ hlt']
      · rw [he', g1]
      · rw [hn', g2]
      · rw [hx', g3]
      · rw [hm', g4]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = factors.val.length := by
        have := Slice.len_val factors
        scalar_tac
      rw [this, List.take_length] at g1 g2 g3 g4
      exact ⟨g1, g2, g3, g4⟩
  · exact ⟨hi, h1, h2, h3, h4⟩

theorem unit_loop1_spec (reads sizes : alloc.vec.Vec eval.outcome.Place) (k : Usize)
    (hk : k.val ≤ sizes.val.length)
    (hroom : reads.val.length + sizes.val.length < Usize.max) :
    eval.steps.step_unit_loop1 reads sizes k ⦃ r =>
      r.val = reads.val ++ sizes.val.drop k.val ⦄ := by
  unfold eval.steps.step_unit_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => sizes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ sizes.val.length ∧
      q.1.val ++ sizes.val.drop q.2.val = reads.val ++ sizes.val.drop k.val ∧
      q.1.val.length ≤ reads.val.length + q.2.val)
  · rintro ⟨r, j⟩ ⟨hj, hq, hl⟩
    simp only at hj hq hl ⊢
    unfold eval.steps.step_unit_loop1.body
    by_cases hlt : j < alloc.vec.Vec.len sizes
    · have hlt' : j.val < sizes.val.length := by
        have := alloc.vec.Vec.len_val sizes
        scalar_tac
      simp only [hlt, ↓reduceIte]
      have hx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Place)
          sizes j = ok sizes.val[j.val] := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
          List.getElem?_eq_getElem hlt']
      rw [hx]
      simp only [bind_ok]
      have hl2 : r.val.length < Usize.max := by omega
      step as ⟨r', hr'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by rw [hr']; simp; omega, by scalar_tac⟩
      rw [hj', hr', ← hq, List.drop_eq_getElem_cons hlt']
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = sizes.val.length := by
        have := alloc.vec.Vec.len_val sizes
        scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hk, rfl, by show reads.val.length ≤ reads.val.length + k.val; omega⟩

theorem unit_loop2_spec (os all : alloc.vec.Vec eval.outcome.Outcome) (k : Usize)
    (hk : k.val ≤ os.val.length) (hroom : all.val.length + os.val.length < Usize.max) :
    eval.steps.step_unit_loop2 os all k ⦃ r => r.val = all.val ++ os.val.drop k.val ⦄ := by
  unfold eval.steps.step_unit_loop2
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Outcome × Usize) => os.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ os.val.length ∧
      q.1.val ++ os.val.drop q.2.val = all.val ++ os.val.drop k.val ∧
      q.1.val.length ≤ all.val.length + q.2.val)
  · rintro ⟨r, j⟩ ⟨hj, hq, hl⟩
    simp only at hj hq hl ⊢
    unfold eval.steps.step_unit_loop2.body
    by_cases hlt : j < alloc.vec.Vec.len os
    · have hlt' : j.val < os.val.length := by
        have := alloc.vec.Vec.len_val os
        scalar_tac
      simp only [hlt, ↓reduceIte]
      have hx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Outcome)
          os j = ok os.val[j.val] := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
          List.getElem?_eq_getElem hlt']
      rw [hx]
      simp only [bind_ok]
      obtain ⟨o1, ho1, rfl⟩ := s1_spec_exists (s1_copy_outcome os.val[j.val])
      rw [ho1]
      simp only [bind_ok]
      have hl2 : r.val.length < Usize.max := by omega
      step as ⟨r', hr'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by rw [hr']; simp; omega, by scalar_tac⟩
      rw [hj', hr', ← hq, List.drop_eq_getElem_cons hlt']
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = os.val.length := by
        have := alloc.vec.Vec.len_val os
        scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hk, rfl, by show all.val.length ≤ all.val.length + k.val; omega⟩

theorem copy_tail_spec (a : Slice Usize) (from' : Usize) (hf : from'.val ≤ a.val.length) :
    eval.copies.copy_tail a from' ⦃ r => r.val = a.val.drop from'.val ⦄ := by
  unfold eval.copies.copy_tail eval.copies.copy_tail_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧ from'.val ≤ q.2.val ∧
      q.1.val ++ a.val.drop q.2.val = a.val.drop from'.val)
  · rintro ⟨r, j⟩ ⟨hj, hfj, hq⟩
    simp only at hj hfj hq ⊢
    unfold eval.copies.copy_tail_loop.body
    by_cases hlt : j < Slice.len a
    · have hlt' : j.val < a.val.length := by
        have := Slice.len_val a
        scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [slice_index_ok a j _ (List.getElem?_eq_getElem hlt')]
      simp only [bind_ok]
      have hl2 : r.val.length < Usize.max := by
        have := congrArg List.length hq
        simp only [List.length_append, List.length_drop] at this
        have := a.property
        omega
      step as ⟨r', hr'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [hj', hr', ← hq, List.drop_eq_getElem_cons hlt']
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = a.val.length := by
        have := Slice.len_val a
        scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hf, le_refl _, by simp⟩

end Lemma.Link.Apply
