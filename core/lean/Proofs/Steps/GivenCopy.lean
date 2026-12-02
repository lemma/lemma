module
public import Proofs.Steps.GivenAt

/-! Package S2: `copy_ty` and `copy_elem` copy (`core/src/eval/copies.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gv_copy_dimension_loop (a : Slice (Usize × I64)) (copy : alloc.vec.Vec (Usize × I64))
    (i : Usize) (hi : i.val ≤ a.val.length) (h : copy.val = a.val.take i.val) :
    eval.copies.copy_dimension_loop a copy i ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_dimension_loop eval.copies.copy_dimension_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => a.val.length - q.2.val)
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

theorem gv_copy_dimension (d : alloc.vec.Vec (Usize × I64)) :
    eval.copies.copy_dimension (alloc.vec.Vec.deref d) ⦃ r => r = d ⦄ := by
  unfold eval.copies.copy_dimension
  have := gv_copy_dimension_loop (alloc.vec.Vec.deref d) (alloc.vec.Vec.new (Usize × I64)) 0#usize
    (by simp) (by simp [alloc.vec.Vec.new])
  apply spec_mono this
  intro r hr
  exact gv_vec_ext (by simpa [alloc.vec.Vec.deref] using hr)

theorem gv_copy_meas (m : ir.syntax.Meas) : eval.copies.copy_meas m = ok m := by
  unfold eval.copies.copy_meas
  cases m with
  | Ratio => rfl
  | Dimension d =>
    obtain ⟨r, hr, hp⟩ := gv_spec_ok (gv_copy_dimension d)
    simp only [hr, bind_ok]
    rw [hp]

theorem gv_copy_range_of (m : ir.syntax.RangeOf) : eval.copies.copy_range_of m = ok m := by
  unfold eval.copies.copy_range_of
  cases m with
  | Number => rfl
  | Measure x => simp [gv_copy_meas]

theorem gv_copy_part (m : ir.syntax.Part) : eval.copies.copy_part m = ok m := by
  unfold eval.copies.copy_part
  cases m <;> first | rfl | simp [gv_copy_meas]

theorem gv_copy_key_part (m : ir.syntax.KeyPart) : eval.copies.copy_key_part m = ok m := by
  unfold eval.copies.copy_key_part
  cases m <;> simp [gv_copy_part]

theorem gv_copy_ids' (d : alloc.vec.Vec Usize) :
    eval.copies.copy_ids (alloc.vec.Vec.deref d) = ok d := by
  obtain ⟨r, hr, hp⟩ := gv_spec_ok (gv_copy_ids (alloc.vec.Vec.deref d))
  rw [hr]
  congr 1
  exact gv_vec_ext (by simpa [alloc.vec.Vec.deref] using hp)

theorem gv_copy_elem (e : ir.syntax.Elem) : eval.copies.copy_elem e = ok e := by
  unfold eval.copies.copy_elem
  cases e with
  | Boolean => rfl
  | Number => rfl
  | Text => rfl
  | Measure m => simp [gv_copy_meas]
  | Range r => simp [gv_copy_range_of]
  | Inst ds => simp [gv_copy_ids']
  | Row d => rfl

theorem gv_copy_ty_loop (parts copy : alloc.vec.Vec ir.syntax.KeyPart) (i : Usize)
    (hi : i.val ≤ parts.val.length) (h : copy.val = parts.val.take i.val) :
    eval.copies.copy_ty_loop parts copy i ⦃ r => r.val = parts.val ⦄ := by
  unfold eval.copies.copy_ty_loop eval.copies.copy_ty_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec ir.syntax.KeyPart × Usize) => parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.val.length ∧ q.1.val = parts.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    by_cases hlt : j.val < parts.val.length
    · have hcmp : j < alloc.vec.Vec.len parts := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : parts.val[j.val]? = some parts.val[j.val] := List.getElem?_eq_getElem hlt
      rw [gv_index_ok hx]
      simp only [bind_ok]
      rw [gv_copy_key_part]
      simp only [bind_ok]
      step as ⟨c', hc'⟩
      have hl : List.take j.val parts.val ++ [parts.val[j.val]] =
          List.take (j.val + 1) parts.val := List.take_append_getElem hlt
      step as ⟨j', hj'⟩
      refine ⟨by omega, by rw [hc', hc, hj']; exact hl, by omega⟩
    · have hcmp : ¬ (j < alloc.vec.Vec.len parts) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = parts.val.length := by omega
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

theorem gv_copy_ty (t : ir.syntax.Ty) : eval.copies.copy_ty t = ok t := by
  unfold eval.copies.copy_ty
  cases t with
  | Elem e => simp [gv_copy_elem]
  | List e => simp [gv_copy_elem]
  | Keyed ds parts =>
    have h := gv_copy_ty_loop parts (alloc.vec.Vec.new ir.syntax.KeyPart) 0#usize (by simp)
      (by simp [alloc.vec.Vec.new])
    obtain ⟨r, hr, hp⟩ := gv_spec_ok h
    dsimp only
    rw [hr]
    simp only [bind_ok, gv_copy_ids']
    have : r = parts := gv_vec_ext hp
    rw [this]

theorem gvCopyTy_proof : GvCopyTy := fun t => gv_copy_ty t

end Lemma.Link
