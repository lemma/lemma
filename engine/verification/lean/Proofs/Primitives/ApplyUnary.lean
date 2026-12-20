module
public import Proofs.Primitives.ApplyNumbers

/-! The primitives of one operand (`primitives::function`, `number`, `ratio`, `unary`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

theorem function_prim_spec (op : ir.syntax.Op) {a : math.rationals.Rational} (ha : Rational.Valid a) :
    primitives.function op a ⦃ r => r.Rep
      (match op with
        | .Sqrt => some (Ir.approximate δRust .num .sqrt (Rational.toQ a) 0)
        | .Sin => some (Ir.approximate δRust .num .sin (Rational.toQ a) 0)
        | .Cos => some (Ir.approximate δRust .num .cos (Rational.toQ a) 0)
        | .Tan => some (Ir.approximate δRust .num .tan (Rational.toQ a) 0)
        | .Asin => some (Ir.approximate δRust .num .asin (Rational.toQ a) 0)
        | .Acos => some (Ir.approximate δRust .num .acos (Rational.toQ a) 0)
        | .Atan => some (Ir.approximate δRust .num .atan (Rational.toQ a) 0)
        | .Log => some (Ir.approximate δRust .num .log (Rational.toQ a) 0)
        | .Exp => some (Ir.approximate δRust .num .exp (Rational.toQ a) 0)
        | _ => none) ⦄ := by
  unfold primitives.function
  cases op
  case Sqrt =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_sqrt_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  case Sin =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_sin_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  case Cos =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_cos_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  case Tan =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_tan_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  case Asin =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_asin_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  case Acos =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_acos_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  case Atan =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_atan_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  case Log =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_log_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  case Exp =>
    obtain ⟨r, hr, hv, hres⟩ := approximate_exp_ok ha
    rw [hr]
    simp only [bind_ok]
    rw [hres]
    exact approximated_spec .Num r hv
  all_goals simp [primitives.Applied.Rep]

theorem number_prim_spec (op : ir.syntax.Op) {a : math.rationals.Rational} (d : Slice (Usize × I64))
    (ha : Rational.Valid a) (hd : DimShape d.val) (hbd : DimBound d.val) :
    primitives.number op a d ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr
      [Ir.make (.num (Rational.toQ a)) (dimOf d.val)]) ⦄ := by
  unfold primitives.number
  obtain ⟨one, hone, hone1, hone2⟩ := rationals_one_ok
  rw [hone]
  simp only [bind_ok]
  have hst : ∀ rounding : primitives.Rounding, primitives.stepped .Num d rounding a one ⦃ r =>
      r.Rep (some (Ir.stepped Ir.Sc.num (dimOf d.val) rounding.toFn (Rational.toQ a) 1)) ⦄ :=
    fun rounding => by
      have := stepped_spec .Num d rounding ha hone1 hd hbd (by simp)
      rwa [hone2] at this
  cases op
  case Abs =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    obtain ⟨r, hr, hr1, hr2⟩ := rationals_absolute_ok ha
    rw [hr]
    simp only [bind_ok]
    step with copied_spec d as ⟨v, hv⟩
    have := made_spec .Num v hr1 (by rw [hv]; exact hd)
    rw [hr2, hv] at this
    exact this
  case Round =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    exact hst .Nearest
  case Floor =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    exact hst .Down
  case Ceil =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    exact hst .Up
  case ToRatio =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    by_cases h : d.val = []
    · simp only [h, ite_true, dimOf]
      rw [rational_clone_eq]
      simp only [bind_ok]
      exact made_spec .Ratio _ ha DimShape.nil
    · have h0 : dimOf d.val ≠ 0 := fun h0 => h ((dimOf_eq_zero_iff hd).mp h0)
      simp [h, h0, primitives.Applied.Rep]
  all_goals
    refine spec_mono (function_prim_spec _ ha) ?_
    intro r hr
    simpa [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num] using hr

theorem ratio_prim_spec (op : ir.syntax.Op) {a : math.rationals.Rational} (ha : Rational.Valid a) :
    primitives.ratio op a ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr
      [.amt (Rational.toQ a) .ratio]) ⦄ := by
  unfold primitives.ratio
  obtain ⟨one, hone, hone1, hone2⟩ := rationals_one_ok
  rw [hone]
  simp only [bind_ok]
  have hst : ∀ rounding : primitives.Rounding, (do
      let s ← lift (Std.Array.empty (Usize × I64)).to_slice
      primitives.stepped .Ratio s rounding a one) ⦃ r =>
      r.Rep (some (Ir.stepped Ir.Sc.ratio 0 rounding.toFn (Rational.toQ a) 1)) ⦄ :=
    fun rounding => by
      simp only [lift, bind_ok]
      have := stepped_spec .Ratio (Array.to_slice (Std.Array.empty (Usize × I64))) rounding ha
        hone1 DimShape.nil DimBound.nil (fun _ => rfl)
      rwa [hone2] at this
  cases op
  case Abs =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_ratio]
    obtain ⟨r, hr, hr1, hr2⟩ := rationals_absolute_ok ha
    rw [hr]
    simp only [bind_ok]
    have := made_spec .Ratio (alloc.vec.Vec.new (Usize × I64)) hr1 DimShape.nil
    rw [hr2] at this
    exact this
  case Round =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_ratio]
    exact hst .Nearest
  case Floor =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_ratio]
    exact hst .Down
  case Ceil =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_ratio]
    exact hst .Up
  case ToNumber =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_ratio]
    rw [rational_clone_eq]
    simp only [bind_ok]
    exact plain_spec ha
  all_goals simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_ratio, primitives.Applied.Rep]

end Lemma.Proofs
