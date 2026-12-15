module
public import Proofs.Plan.TypesSame

/-! Package PT-T: the `same_*` functions on types are equality of the Rust values, and for
representatives it is equality of what they stand for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_same_meas (a b : ir.syntax.Meas) :
    ir.syntax.same_meas a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Ratio => cases b <;> simp [ir.syntax.same_meas]
  | Dimension x =>
    cases b with
    | Ratio => simp [ir.syntax.same_meas]
    | Dimension y =>
      unfold ir.syntax.same_meas
      simp only
      refine spec_mono (Tt_same_dimension_eq (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref y)) ?_
      intro r hr
      rw [hr]
      simp [alloc.vec.Vec.deref, ir.syntax.Meas.Dimension.injEq, alloc.vec.Vec.eq_iff, alloc.vec.Vec.val]

theorem Tt_same_range_of (a b : ir.syntax.RangeOf) :
    ir.syntax.same_range_of a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Number => cases b <;> simp [ir.syntax.same_range_of]
  | Measure x =>
    cases b with
    | Number => simp [ir.syntax.same_range_of]
    | Measure y =>
      unfold ir.syntax.same_range_of
      refine spec_mono (Tt_same_meas x y) ?_
      intro r hr
      simp [hr]

theorem Tt_same_part (a b : ir.syntax.Part) :
    ir.syntax.same_part a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Measure x =>
    cases b with
    | Measure y =>
      unfold ir.syntax.same_part
      refine spec_mono (Tt_same_meas x y) ?_
      intro r hr
      simp [hr]
    | _ => simp [ir.syntax.same_part]
  | _ => cases b <;> simp [ir.syntax.same_part]

theorem Tt_same_key_part (a b : ir.syntax.KeyPart) :
    ir.syntax.same_key_part a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Plain x =>
    cases b with
    | Plain y =>
      unfold ir.syntax.same_key_part
      refine spec_mono (Tt_same_part x y) ?_
      intro r hr
      simp [hr]
    | Range y => simp [ir.syntax.same_key_part]
  | Range x =>
    cases b with
    | Plain y => simp [ir.syntax.same_key_part]
    | Range y =>
      unfold ir.syntax.same_key_part
      refine spec_mono (Tt_same_part x y) ?_
      intro r hr
      simp [hr]

theorem Tt_same_key_parts_eq (a b : Slice ir.syntax.KeyPart) :
    ir.syntax.same_key_parts a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.syntax.same_key_parts ir.syntax.same_key_parts_loop
  have hb : ∀ s i, ir.syntax.same_key_parts_loop.body a b s i =
      Tt_body a b ir.syntax.same_key_part s i := by
    intro s i
    unfold ir.syntax.same_key_parts_loop.body Tt_body
    rfl
  simp only [hb]
  have := Tt_start a b ir.syntax.same_key_part (fun x y => x = y) (fun x y => Tt_same_key_part x y)
  exact spec_mono this (fun r hr => hr.trans (Tt_agree_eq a b))

theorem Tt_same_elem (a b : ir.syntax.Elem) :
    ir.syntax.same_elem a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Measure x =>
    cases b with
    | Measure y =>
      unfold ir.syntax.same_elem
      refine spec_mono (Tt_same_meas x y) ?_
      intro r hr
      simp [hr]
    | _ => simp [ir.syntax.same_elem]
  | Range x =>
    cases b with
    | Range y =>
      unfold ir.syntax.same_elem
      refine spec_mono (Tt_same_range_of x y) ?_
      intro r hr
      simp [hr]
    | _ => simp [ir.syntax.same_elem]
  | Inst x =>
    cases b with
    | Inst y =>
      unfold ir.syntax.same_elem
      simp only
      refine spec_mono (Tt_same_ids (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref y)) ?_
      intro r hr
      rw [hr]
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.eq_iff, alloc.vec.Vec.val]
    | _ => simp [ir.syntax.same_elem]
  | Row x =>
    cases b with
    | Row y =>
      simp [ir.syntax.same_elem, core.cmp.impls.PartialEqUsize.eq, lift]
    | _ => simp [ir.syntax.same_elem]
  | _ => cases b <;> simp [ir.syntax.same_elem]

theorem Tt_same_ty (a b : ir.syntax.Ty) :
    ir.syntax.same_ty a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Elem x =>
    cases b with
    | Elem y =>
      unfold ir.syntax.same_ty
      refine spec_mono (Tt_same_elem x y) ?_
      intro r hr
      simp [hr]
    | _ => simp [ir.syntax.same_ty]
  | List x =>
    cases b with
    | List y =>
      unfold ir.syntax.same_ty
      refine spec_mono (Tt_same_elem x y) ?_
      intro r hr
      simp [hr]
    | _ => simp [ir.syntax.same_ty]
  | Keyed s p =>
    cases b with
    | Keyed t q =>
      unfold ir.syntax.same_ty
      simp only
      step with Tt_same_ids (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref t) as ⟨b1, hb1⟩
      split_ifs with h
      · refine spec_mono (Tt_same_key_parts_eq (alloc.vec.Vec.deref p) (alloc.vec.Vec.deref q)) ?_
        intro r hr
        rw [hr]
        have h1 : s.val = t.val := by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hb1.mp h
        simp only [ir.syntax.Ty.Keyed.injEq, alloc.vec.Vec.eq_iff, h1, true_and]
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      · simp only [spec_ok]
        simp [ir.syntax.Ty.Keyed.injEq, alloc.vec.Vec.eq_iff, alloc.vec.Vec.val]
        intro h2
        exact absurd (hb1.mpr (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using h2)) h
    | _ => simp [ir.syntax.same_ty]

end Lemma.Link
