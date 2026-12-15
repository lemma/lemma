module
public import Proofs.Steps.SimpleSame

/-! Package S1: equality of the types of the IR (`engine/src/core/ir/syntax.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_vec_eq {α : Type} (x y : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref x).val = (alloc.vec.Vec.deref y).val ↔ x = y := by
  rw [deref_val, deref_val]
  exact (alloc.vec.Vec.eq_iff x y).symm

theorem s1_same_meas (a b : ir.syntax.Meas) :
    ir.syntax.same_meas a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Ratio => cases b <;> simp [ir.syntax.same_meas]
  | Dimension x =>
    cases b with
    | Ratio => simp [ir.syntax.same_meas]
    | Dimension y =>
      unfold ir.syntax.same_meas
      simp only
      apply spec_mono (s1_same_dimension _ _)
      intro r hr
      rw [hr, s1_vec_eq]
      simp

theorem s1_same_range_of (a b : ir.syntax.RangeOf) :
    ir.syntax.same_range_of a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Number => cases b <;> simp [ir.syntax.same_range_of]
  | Measure x =>
    cases b with
    | Number => simp [ir.syntax.same_range_of]
    | Measure y =>
      unfold ir.syntax.same_range_of
      simp only
      apply spec_mono (s1_same_meas _ _)
      intro r hr
      rw [hr]
      simp

theorem s1_same_part (a b : ir.syntax.Part) :
    ir.syntax.same_part a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Measure x =>
    cases b with
    | Measure y =>
      unfold ir.syntax.same_part
      simp only
      apply spec_mono (s1_same_meas _ _)
      intro r hr
      rw [hr]
      simp
    | _ => simp [ir.syntax.same_part]
  | _ => cases b <;> simp [ir.syntax.same_part]

theorem s1_same_key_part (a b : ir.syntax.KeyPart) :
    ir.syntax.same_key_part a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Plain x =>
    cases b with
    | Plain y =>
      unfold ir.syntax.same_key_part
      simp only
      apply spec_mono (s1_same_part _ _)
      intro r hr
      rw [hr]
      simp
    | Range y => simp [ir.syntax.same_key_part]
  | Range x =>
    cases b with
    | Plain y => simp [ir.syntax.same_key_part]
    | Range y =>
      unfold ir.syntax.same_key_part
      simp only
      apply spec_mono (s1_same_part _ _)
      intro r hr
      rw [hr]
      simp

theorem s1_same_key_parts (a b : Slice ir.syntax.KeyPart) :
    ir.syntax.same_key_parts a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.syntax.same_key_parts ir.syntax.same_key_parts_loop
  have hb : ∀ s i, ir.syntax.same_key_parts_loop.body a b s i =
      s1_same_body a b ir.syntax.same_key_part s i := by
    intro s i
    unfold ir.syntax.same_key_parts_loop.body s1_same_body
    rfl
  simp only [hb]
  have := s1_same_start a b ir.syntax.same_key_part (fun x y => x = y) s1_same_key_part
  exact spec_mono this (fun r hr => hr.trans (s1_agree_eq a b))

theorem s1_same_elem (a b : ir.syntax.Elem) :
    ir.syntax.same_elem a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Measure x =>
    cases b with
    | Measure y =>
      unfold ir.syntax.same_elem
      simp only
      apply spec_mono (s1_same_meas _ _)
      intro r hr
      rw [hr]
      simp
    | _ => simp [ir.syntax.same_elem]
  | Range x =>
    cases b with
    | Range y =>
      unfold ir.syntax.same_elem
      simp only
      apply spec_mono (s1_same_range_of _ _)
      intro r hr
      rw [hr]
      simp
    | _ => simp [ir.syntax.same_elem]
  | Inst x =>
    cases b with
    | Inst y =>
      unfold ir.syntax.same_elem
      simp only
      apply spec_mono (s1_same_ids _ _)
      intro r hr
      rw [hr, s1_vec_eq]
      simp
    | _ => simp [ir.syntax.same_elem]
  | Row x =>
    cases b with
    | Row y => simp [ir.syntax.same_elem, lift, core.cmp.impls.PartialEqUsize.eq]
    | _ => simp [ir.syntax.same_elem]
  | _ => cases b <;> simp [ir.syntax.same_elem]

theorem s1_same_ty (a b : ir.syntax.Ty) :
    ir.syntax.same_ty a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Elem x =>
    cases b with
    | Elem y =>
      unfold ir.syntax.same_ty
      simp only
      apply spec_mono (s1_same_elem _ _)
      intro r hr
      rw [hr]
      simp
    | _ => simp [ir.syntax.same_ty]
  | List x =>
    cases b with
    | List y =>
      unfold ir.syntax.same_ty
      simp only
      apply spec_mono (s1_same_elem _ _)
      intro r hr
      rw [hr]
      simp
    | _ => simp [ir.syntax.same_ty]
  | Keyed s p =>
    cases b with
    | Keyed t q =>
      unfold ir.syntax.same_ty
      simp only
      step with s1_same_ids _ _ as ⟨b1, hb1⟩
      split_ifs with hb
      · apply spec_mono (s1_same_key_parts _ _)
        intro r hr
        rw [hr, s1_vec_eq]
        have := hb1.mp hb
        rw [deref_val, deref_val] at this
        have hst : s = t := (alloc.vec.Vec.eq_iff s t).mpr this
        simp [hst]
      · simp only [spec_ok]
        simp only [hb] at hb1
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          injection h with h1 h2
          exact absurd (hb1.mpr (by rw [deref_val, deref_val]; rw [h1])) (by simp)
    | _ => simp [ir.syntax.same_ty]
  
end Lemma.Link
