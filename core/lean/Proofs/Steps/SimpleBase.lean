module
public import Specification.Link.Steps
public import Proofs.Math.Link

/-! Package S1: the loops and copies that the simple rules use. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_copy_ids_loop (a : Slice Usize) (copy : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ a.val.length) (h : copy.val = a.val.take i.val) :
    eval.copies.copy_ids_loop a copy i ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids_loop eval.copies.copy_ids_loop.body
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧ q.1.val = a.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by
        have := Slice.len_val a
        scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj']
      rw [List.take_add_one, List.getElem?_eq_getElem hlt', hx]
      simp
    · simp only [spec_ok]
      have : j.val = a.val.length := by
        have := Slice.len_val a
        scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

end Lemma.Link
