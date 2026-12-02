module
public import Specification.Link.Steps

/-! `Heap::find` and `Heap::intern` (`core/src/eval/heap.rs`) for a cell whose comparison with the
cells of the heap ends (package S2). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The first cell that the comparison says is the cell. -/
theorem given_find_loop (heap : eval.heap.Heap) (cell : eval.heap.Cell)
    (P : eval.heap.Cell → Bool)
    (hP : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell = ok (P c))
    (found : Option Usize) (i : Usize) (hi : i.val ≤ heap.cells.val.length)
    (hf : found.map (·.val) = (heap.cells.val.findIdx? P).bind (Option.guard fun k => decide (k < i.val))) :
    eval.heap.Heap.find_loop heap cell found i
      ⦃ r => r.map (·.val) = heap.cells.val.findIdx? P ⦄ := by
  unfold eval.heap.Heap.find_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => heap.cells.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ heap.cells.val.length ∧
      q.1.map (·.val) = (heap.cells.val.findIdx? P).bind (Option.guard fun k => decide (k < q.2.val)))
  · rintro ⟨fnd, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.heap.Heap.find_loop.body
    generalize hF : heap.cells.val.findIdx? P = F at hq ⊢
    by_cases hn : fnd.isSome
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hn
      simp only [core.option.Option.is_none, hk, Option.isNone_some]
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      subst hk
      cases F with
      | none => simp at hq
      | some f =>
        by_cases hfj : f < j.val
        · simp [Option.guard, hfj] at hq
          simp [hq]
        · simp [Option.guard, hfj] at hq
    · have hn' : fnd = none := by simpa using hn
      subst hn'
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hF1 : ∀ k, F = some k → ∃ h : k < heap.cells.val.length,
          P (heap.cells.val[k]) = true ∧ ∀ (i : ℕ) (hi : i < k), ¬ P (heap.cells.val[i]'(by omega)) = true := by
        intro k hk
        rw [← hF] at hk
        exact List.findIdx?_eq_some_iff_getElem.mp hk
      have hF0 : F = none → ∀ x ∈ heap.cells.val, P x = false := by
        intro h
        rw [← hF] at h
        exact List.findIdx?_eq_none_iff.mp h
      have hge : ∀ f, F = some f → j.val ≤ f := by
        intro f hf'
        by_contra hlt
        rw [hf'] at hq
        simp [Option.guard, show f < j.val by omega] at hq
      step*
      · rename_i hlt
        subst c_post
        have hj' : j.val < heap.cells.val.length := by scalar_tac
        rw [hP _ (List.getElem_mem hj')]
        simp only [Aeneas.Std.bind_ok]
        split
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [Option.map_some]
          cases hFc : F with
          | none =>
            have := hF0 hFc _ (List.getElem_mem hj')
            simp [hl] at this
          | some f =>
            obtain ⟨hfl, hfp, hfb⟩ := hF1 f hFc
            have hjf := hge f hFc
            have : f = j.val := by
              by_contra hne
              exact hfb j.val (by omega) (by simpa using hl)
            subst this
            simp [Option.guard, hi2]
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [Option.map_none]
          cases hFc : F with
          | none => rfl
          | some f =>
            obtain ⟨hfl, hfp, hfb⟩ := hF1 f hFc
            have hjf := hge f hFc
            have : f ≠ j.val := by
              intro heq
              subst heq
              exact hl (by simpa using hfp)
            simp only [Option.bind_some, Option.guard, hi2]
            simp [show ¬ f < j.val + 1 by omega]
      · rename_i hlt
        have hj' : j.val = heap.cells.val.length := by scalar_tac
        cases hFc : F with
        | none => rfl
        | some f =>
          obtain ⟨hfl, _, _⟩ := hF1 f hFc
          have := hge f hFc
          omega
  · exact ⟨hi, hf⟩

/-- `Heap::find`: the first cell that the comparison says is the cell. -/
theorem given_find (heap : eval.heap.Heap) (cell : eval.heap.Cell) (P : eval.heap.Cell → Bool)
    (hP : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell = ok (P c)) :
    eval.heap.Heap.find heap cell ⦃ r => r.map (·.val) = heap.cells.val.findIdx? P ⦄ := by
  unfold eval.heap.Heap.find
  apply given_find_loop heap cell P hP none 0#usize (by simp)
  cases heap.cells.val.findIdx? P <;> simp [Option.guard]

/-- `Heap::intern`: the id of the first equal cell, and the same heap; or the id of the cell that is
added at the end. -/
theorem given_intern (heap : eval.heap.Heap) (cell : eval.heap.Cell) (P : eval.heap.Cell → Bool)
    (hP : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell = ok (P c))
    (hlen : heap.cells.val.length < Usize.max) :
    eval.heap.Heap.intern heap cell ⦃ r =>
      (heap.cells.val.findIdx? P = some r.1.val ∧ r.2 = heap) ∨
        (heap.cells.val.findIdx? P = none ∧ r.1.val = heap.cells.val.length ∧
          r.2.cells.val = heap.cells.val ++ [cell]) ⦄ := by
  unfold eval.heap.Heap.intern
  have hf := given_find heap cell P hP
  step with hf as ⟨o, ho⟩
  cases o with
  | some id =>
    simp only [spec_ok]
    left
    exact ⟨by simpa using ho.symm, trivial⟩
  | none =>
    step*
    right
    refine ⟨by simpa using ho.symm, ?_, ?_⟩
    · simp_all
    · simp_all

end Lemma.Link
