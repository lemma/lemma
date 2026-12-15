module
public import Specification.Link.Functions
public import Proofs.Math.Basic

/-! Copies of lists of ids and of code points (`engine/src/core/eval/copies.rs`): what the loops give. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

theorem kd_vec_index {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxe⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [hx, hxe]

theorem kd_vec_index_spec {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val] ⦄ := by
  rw [kd_vec_index v i h, spec_ok]

theorem kd_copy_ids_loop_spec (a : Slice Usize) (copy : alloc.vec.Vec Usize) (i : Usize)
    (hb : copy.val.length + a.val.length ≤ Usize.max) :
    eval.copies.copy_ids_loop a copy i ⦃ r => r.val = copy.val ++ a.val.drop i.val ⦄ := by
  unfold eval.copies.copy_ids_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.1.val ++ a.val.drop q.2.val = copy.val ++ a.val.drop i.val)
  · rintro ⟨c, j⟩ hc
    simp only at hc ⊢
    unfold eval.copies.copy_ids_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by simpa using hlt
      have hl := congrArg List.length hc
      simp only [List.length_append, List.length_drop] at hl
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨?_, by scalar_tac⟩
      rw [hc', hj', ← hc, List.drop_eq_getElem_cons hlt', hx]
      simp
    · have hlt' : ¬ j.val < a.val.length := by simpa using hlt
      simp only [spec_ok]
      rw [← hc, List.drop_of_length_le (by omega)]
      simp
  · rfl

theorem kd_copy_ids_spec (a : Slice Usize) :
    eval.copies.copy_ids a ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids
  have := kd_copy_ids_loop_spec a (alloc.vec.Vec.new Usize) 0#usize (by simp [alloc.vec.Vec.new])
  simpa using this

theorem kd_copy_tail_loop_spec (a : Slice Usize) (copy : alloc.vec.Vec Usize) (i : Usize)
    (hb : copy.val.length + a.val.length ≤ Usize.max) :
    eval.copies.copy_tail_loop a copy i ⦃ r => r.val = copy.val ++ a.val.drop i.val ⦄ := by
  unfold eval.copies.copy_tail_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.1.val ++ a.val.drop q.2.val = copy.val ++ a.val.drop i.val)
  · rintro ⟨c, j⟩ hc
    simp only at hc ⊢
    unfold eval.copies.copy_tail_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by simpa using hlt
      have hl := congrArg List.length hc
      simp only [List.length_append, List.length_drop] at hl
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨?_, by scalar_tac⟩
      rw [hc', hj', ← hc, List.drop_eq_getElem_cons hlt', hx]
      simp
    · have hlt' : ¬ j.val < a.val.length := by simpa using hlt
      simp only [spec_ok]
      rw [← hc, List.drop_of_length_le (by omega)]
      simp
  · rfl

theorem kd_copy_tail_spec (a : Slice Usize) (k : Usize) :
    eval.copies.copy_tail a k ⦃ r => r.val = a.val.drop k.val ⦄ := by
  unfold eval.copies.copy_tail
  have := kd_copy_tail_loop_spec a (alloc.vec.Vec.new Usize) k (by simp [alloc.vec.Vec.new])
  simpa using this

theorem kd_copy_words_loop_spec (a : Slice U32) (copy : alloc.vec.Vec U32) (i : Usize)
    (hb : copy.val.length + a.val.length ≤ Usize.max) :
    eval.copies.copy_words_loop a copy i ⦃ r => r.val = copy.val ++ a.val.drop i.val ⦄ := by
  unfold eval.copies.copy_words_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U32 × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.1.val ++ a.val.drop q.2.val = copy.val ++ a.val.drop i.val)
  · rintro ⟨c, j⟩ hc
    simp only at hc ⊢
    unfold eval.copies.copy_words_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by simpa using hlt
      have hl := congrArg List.length hc
      simp only [List.length_append, List.length_drop] at hl
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨?_, by scalar_tac⟩
      rw [hc', hj', ← hc, List.drop_eq_getElem_cons hlt', hx]
      simp
    · have hlt' : ¬ j.val < a.val.length := by simpa using hlt
      simp only [spec_ok]
      rw [← hc, List.drop_of_length_le (by omega)]
      simp
  · rfl

theorem kd_copy_words_spec (a : Slice U32) :
    eval.copies.copy_words a ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_words
  have := kd_copy_words_loop_spec a (alloc.vec.Vec.new U32) 0#usize (by simp [alloc.vec.Vec.new])
  simpa using this

end Lemma.Proofs
