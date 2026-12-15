module
public import Proofs.Heap.Index

/-! The copies of `engine/src/core/eval/copies.rs` are the identity: `copy_ty t = ok t`, which `put_req`
uses for the type of a `Shape` requirement. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

theorem vec_eq_of_val {α : Type} {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b :=
  (alloc.vec.Vec.eq_iff a b).mpr h

theorem copy_dimension_loop_spec (a : Slice (Usize × I64)) (copy : alloc.vec.Vec (Usize × I64))
    (i : Usize) (hi : i.val ≤ a.val.length) (h : copy.val = a.val.take i.val) :
    eval.copies.copy_dimension_loop a copy i ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_dimension_loop eval.copies.copy_dimension_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧ q.1.val = a.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    have hlen := Slice.len_val a
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt', hx]
      simp
    · simp only [spec_ok]
      have : j.val = a.val.length := by scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

theorem copy_meas_ok (m : ir.syntax.Meas) : eval.copies.copy_meas m = ok m := by
  unfold eval.copies.copy_meas
  cases m with
  | Ratio => rfl
  | Dimension d =>
    obtain ⟨r, hr, hp⟩ := spec_imp_exists (copy_dimension_loop_spec (alloc.vec.Vec.deref d)
      (alloc.vec.Vec.new (Usize × I64)) 0#usize (by simp) (by simp [alloc.vec.Vec.new]))
    simp only [eval.copies.copy_dimension, hr, bind_ok]
    rw [vec_eq_of_val (a := r) (b := d) (by simpa [alloc.vec.Vec.deref] using hp)]

theorem copy_range_of_ok (m : ir.syntax.RangeOf) : eval.copies.copy_range_of m = ok m := by
  unfold eval.copies.copy_range_of
  cases m with
  | Number => rfl
  | Measure x => simp [copy_meas_ok]

theorem copy_part_ok (m : ir.syntax.Part) : eval.copies.copy_part m = ok m := by
  unfold eval.copies.copy_part
  cases m with
  | Measure x => simp [copy_meas_ok]
  | _ => rfl

theorem copy_key_part_ok (m : ir.syntax.KeyPart) : eval.copies.copy_key_part m = ok m := by
  unfold eval.copies.copy_key_part
  cases m <;> simp [copy_part_ok]

theorem copy_ids_loop_spec (a : Slice Usize) (copy : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ a.val.length) (h : copy.val = a.val.take i.val) :
    eval.copies.copy_ids_loop a copy i ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids_loop eval.copies.copy_ids_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧ q.1.val = a.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    have hlen := Slice.len_val a
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt', hx]
      simp
    · simp only [spec_ok]
      have : j.val = a.val.length := by scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

theorem copy_ids_ok (d : alloc.vec.Vec Usize) :
    eval.copies.copy_ids (alloc.vec.Vec.deref d) = ok d := by
  obtain ⟨r, hr, hp⟩ := spec_imp_exists (copy_ids_loop_spec (alloc.vec.Vec.deref d)
    (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp [alloc.vec.Vec.new]))
  simp only [eval.copies.copy_ids, hr]
  rw [vec_eq_of_val (a := r) (b := d) (by simpa [alloc.vec.Vec.deref] using hp)]

theorem copy_elem_ok (e : ir.syntax.Elem) : eval.copies.copy_elem e = ok e := by
  unfold eval.copies.copy_elem
  cases e with
  | Measure m => simp [copy_meas_ok]
  | Range r => simp [copy_range_of_ok]
  | Inst ds => simp [copy_ids_ok]
  | _ => rfl

theorem copy_ty_loop_spec (parts copy : alloc.vec.Vec ir.syntax.KeyPart) (i : Usize)
    (hi : i.val ≤ parts.val.length) (h : copy.val = parts.val.take i.val) :
    eval.copies.copy_ty_loop parts copy i ⦃ r => r.val = parts.val ⦄ := by
  unfold eval.copies.copy_ty_loop eval.copies.copy_ty_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec ir.syntax.KeyPart × Usize) => parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.val.length ∧ q.1.val = parts.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    have hlen := alloc.vec.Vec.len_val parts
    split_ifs with hlt
    · have hlt' : j.val < parts.val.length := by scalar_tac
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok, copy_key_part_ok, bind_ok]
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj']
      exact List.take_append_getElem hlt'
    · simp only [spec_ok]
      have : j.val = parts.val.length := by scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

/-- `copy_ty` copies a type. -/
theorem copy_ty_ok (t : ir.syntax.Ty) : eval.copies.copy_ty t = ok t := by
  unfold eval.copies.copy_ty
  cases t with
  | Elem e => simp [copy_elem_ok]
  | List e => simp [copy_elem_ok]
  | Keyed ds parts =>
    obtain ⟨r, hr, hp⟩ := spec_imp_exists (copy_ty_loop_spec parts
      (alloc.vec.Vec.new ir.syntax.KeyPart) 0#usize (by simp) (by simp [alloc.vec.Vec.new]))
    dsimp only
    rw [hr]
    simp only [bind_ok, copy_ids_ok]
    rw [vec_eq_of_val hp]

end Lemma.Link.HeapSpec
