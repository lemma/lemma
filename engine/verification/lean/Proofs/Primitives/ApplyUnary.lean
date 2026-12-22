module
public import Proofs.Primitives.PrimitiveStorage

/-! The primitives of one operand (`primitives::function`, `try_number`, `try_ratio`, `try_unary`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open Lemma.Link Lemma.Ir.Execution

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

/-- Unary operations whose only arithmetic is exact. -/
def exactUnary : ir.syntax.Op → Prop
  | .Abs | .Round | .Floor | .Ceil | .ToRatio | .ToNumber | .TextLength | .Not => True
  | _ => False

private theorem abs_result {a : math.rationals.Rational} (ha : Rational.Valid a) :
    ∃ r, Rational.Valid r ∧ Rational.toQ r = |Rational.toQ a| ∧
      LimbResult (fun slot state => math.rationals.try_absolute slot state a) r (rationalWrites a) := by
  obtain ⟨r,wf,value,checked⟩ := absolute_checked ha.wf
  exact ⟨r,⟨wf,by rw [value]; exact (fits_abs).mpr (Operand.fits ha)⟩,value,checked⟩

theorem number_prim_spec (op : ir.syntax.Op) {a : math.rationals.Rational} (d : Slice (Usize × I64))
    (ha : Rational.Valid a) (hd : DimShape d.val) (hbd : DimBound d.val) :
    PrimitiveSpec (exactUnary op) d.val.length
      (fun limbs dims state => primitives.try_number limbs dims state op a d)
      (Ir.Op.apply δRust op.toIr [Ir.make (.num (Rational.toQ a)) (dimOf d.val)]) := by
  obtain ⟨one, hone, hone1, hone2⟩ := rationals_one_ok
  obtain ⟨copy,len⟩ := rational_writes ha
  obtain ⟨res,fn,meaning⟩ := spec_imp_exists (function_prim_spec op ha)
  cases op
  case Abs =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_number,hone]
    obtain ⟨v,hv,dimension⟩ := dimension_copy_checked d
    obtain ⟨r,valid,value,checked⟩ := abs_result ha
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (made_spec .Num v valid (by rw [hv]; exact hd))
    rw [value,hv] at rep
    apply PrimitiveSpec.dimension dimension checked (fun _ => .copy (le_refl _) copy len) rep
    · intro M limbs dims state t u first second
      simp [first,second,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t u reason first second
      simp [first,second,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro M limbs dims state t reason first
      simp [first,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Round =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_number,hone]
    have round := PrimitiveSpec.stepped (covered := exactUnary .Round) .Num d .Nearest ha
      hone1 hd hbd (by simp) (le_refl _)
    rw [hone2] at round
    exact round
  case Floor =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_number,hone]
    have round := PrimitiveSpec.stepped (covered := exactUnary .Floor) .Num d .Down ha
      hone1 hd hbd (by simp) (le_refl _)
    rw [hone2] at round
    exact round
  case Ceil =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_number,hone]
    have round := PrimitiveSpec.stepped (covered := exactUnary .Ceil) .Num d .Up ha
      hone1 hd hbd (by simp) (le_refl _)
    rw [hone2] at round
    exact round
  case ToRatio =>
    simp [ir.syntax.Op.toIr,Ir.Op.apply,Ir.view_make_num,primitives.try_number,hone]
    by_cases h : d.val = []
    · simp only [h,ite_true,dimOf]
      obtain ⟨out,finish,rep⟩ := spec_imp_exists
        (made_spec .Ratio (alloc.vec.Vec.new (Usize × I64)) ha DimShape.nil)
      apply PrimitiveSpec.arithmetic (rational_copy_checked a)
        (fun _ => .copy (Nat.zero_le 0) copy len) rep
      · intro M limbs dims state t grant
        simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
      · intro M limbs dims state t reason deny
        simp [deny,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · have h0 : dimOf d.val ≠ 0 := fun h0 => h ((dimOf_eq_zero_iff hd).mp h0)
      simp [h,h0]
      exact PrimitiveSpec.undefined
  all_goals
    refine ⟨res,?_,?_,?_⟩
    · simpa [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num] using meaning
    · simp [directPrimitive,primitives.try_number,hone,fn]
    · first
      | exact fun h => False.elim h
      | simp [exactUnary]
        refine ⟨fun _ => [],fun _ => .immediate,?_⟩
        intro M trace limbs dims state prior stride numbers dimensions live
        simp [primitives.try_number,hone,fn]
        exact CopyTrace.done _ live

theorem ratio_prim_spec (op : ir.syntax.Op) {width : Nat} {a : math.rationals.Rational}
    (ha : Rational.Valid a) :
    PrimitiveSpec (exactUnary op) width
      (fun limbs dims state => primitives.try_ratio limbs dims state op a)
      (Ir.Op.apply δRust op.toIr [.amt (Rational.toQ a) .ratio]) := by
  obtain ⟨one, hone, hone1, hone2⟩ := rationals_one_ok
  obtain ⟨copy,len⟩ := rational_writes ha
  cases op
  case Abs =>
    simp [ir.syntax.Op.toIr,Ir.Op.apply,Ir.view_ratio,primitives.try_ratio,hone]
    obtain ⟨r,valid,value,checked⟩ := abs_result ha
    obtain ⟨out,finish,rep⟩ := spec_imp_exists
      (made_spec .Ratio (alloc.vec.Vec.new (Usize × I64)) valid DimShape.nil)
    rw [value] at rep
    apply PrimitiveSpec.arithmetic checked
      (fun _ => .copy (Nat.zero_le width) copy len) rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason deny
      simp [deny,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Round =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratio,hone,lift]
    have round := PrimitiveSpec.stepped (covered := exactUnary .Round) .Ratio
      (Array.to_slice (Std.Array.empty (Usize × I64))) .Nearest ha hone1 DimShape.nil DimBound.nil
      (fun _ => rfl) (Nat.zero_le width)
    rw [hone2] at round
    exact round
  case Floor =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratio,hone,lift]
    have round := PrimitiveSpec.stepped (covered := exactUnary .Floor) .Ratio
      (Array.to_slice (Std.Array.empty (Usize × I64))) .Down ha hone1 DimShape.nil DimBound.nil
      (fun _ => rfl) (Nat.zero_le width)
    rw [hone2] at round
    exact round
  case Ceil =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratio,hone,lift]
    have round := PrimitiveSpec.stepped (covered := exactUnary .Ceil) .Ratio
      (Array.to_slice (Std.Array.empty (Usize × I64))) .Up ha hone1 DimShape.nil DimBound.nil
      (fun _ => rfl) (Nat.zero_le width)
    rw [hone2] at round
    exact round
  case ToNumber =>
    simp [ir.syntax.Op.toIr,Ir.Op.apply,Ir.view_ratio,primitives.try_ratio,hone]
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (plain_spec ha)
    apply PrimitiveSpec.arithmetic (rational_copy_checked a)
      (fun _ => .copy (Nat.zero_le width) copy len) rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason deny
      simp [deny,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  all_goals
    simp [ir.syntax.Op.toIr,Ir.Op.apply,Ir.view_ratio,primitives.try_ratio,hone]
    exact PrimitiveSpec.undefined

end Lemma.Proofs
