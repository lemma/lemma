module
public import Proofs.Primitives.PrimitiveStorage

/-! The primitives of two ratios and of a ratio and a number (`primitives::try_ratios`,
`try_ratio_and_number`, `try_number_and_ratio`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open Lemma.Link Lemma.Ir.Execution

theorem new_dim_ok : DimShape ([] : List (Usize × I64)) ∧ dimOf ([] : List (Usize × I64)) = 0 :=
  ⟨DimShape.nil, rfl⟩

theorem ratios_spec (op : ir.syntax.Op) {width : Nat} {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    PrimitiveSpec (op ≠ .Pow) width (fun limbs dims state => primitives.try_ratios limbs dims state op a b)
      (Ir.Op.apply δRust op.toIr
      [.amt (Rational.toQ a) .ratio, .amt (Rational.toQ b) .ratio]) := by
  obtain ⟨o,events,call,ord⟩ := compare_checked ha hb
  obtain ⟨out,finish,rep⟩ := spec_imp_exists (compared_spec op ord)
  cases op
  case Add =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    obtain ⟨x,events,valueOf,writes,call⟩ := sum_signed_checked ha hb false
    rw [signed_false] at valueOf
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Ratio (some (alloc.vec.Vec.new (Usize × I64))) x (exactly_is valueOf)
      0 (fun dv h => by cases h; exact new_dim_ok) (by simp))
    apply PrimitiveSpec.arithmetic call (fun _ => .sum (Nat.zero_le width) writes) rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Sub =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    obtain ⟨x,events,valueOf,writes,call⟩ := sum_signed_checked ha hb true
    rw [signed_true,← sub_eq_add_neg] at valueOf
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Ratio (some (alloc.vec.Vec.new (Usize × I64))) x (exactly_is valueOf)
      0 (fun dv h => by cases h; exact new_dim_ok) (by simp))
    apply PrimitiveSpec.arithmetic call (fun _ => .sum (Nat.zero_le width) writes) rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Mul =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    obtain ⟨x,events,valueOf,writes,call⟩ := product_checked ha hb false (by simp)
    simp only [Bool.false_eq_true,↓reduceIte] at valueOf
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Ratio (some (alloc.vec.Vec.new (Usize × I64))) x (exactly_is valueOf)
      0 (fun dv h => by cases h; exact new_dim_ok) (by simp))
    apply PrimitiveSpec.arithmetic call (fun _ => .product (Nat.zero_le width) writes) rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Div =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    obtain ⟨out,events,rep,writes,call⟩ := quotient_checked .Ratio (some (alloc.vec.Vec.new (Usize × I64))) ha hb
      0 (fun dv h => by cases h; exact new_dim_ok) (by simp)
    apply PrimitiveSpec.arithmetic call (fun _ => .quotient (Nat.zero_le width) writes) rep
    · intro M limbs dims state t grant
      exact grant
    · intro M limbs dims state t reason grant
      exact grant
  case Round =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    simp only [lift,bind_ok]
    exact PrimitiveSpec.stepped .Ratio (Array.to_slice (Std.Array.empty (Usize × I64)))
      .Nearest ha hb DimShape.nil DimBound.nil (fun _ => rfl) (Nat.zero_le _)
  case Floor =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    simp only [lift,bind_ok]
    exact PrimitiveSpec.stepped .Ratio (Array.to_slice (Std.Array.empty (Usize × I64)))
      .Down ha hb DimShape.nil DimBound.nil (fun _ => rfl) (Nat.zero_le _)
  case Ceil =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    simp only [lift,bind_ok]
    exact PrimitiveSpec.stepped .Ratio (Array.to_slice (Std.Array.empty (Usize × I64)))
      .Up ha hb DimShape.nil DimBound.nil (fun _ => rfl) (Nat.zero_le _)
  case Lt | Le | Gt | Ge | Is =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    apply PrimitiveSpec.arithmetic call.call (fun _ => .compare call.writes) rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Pow =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    obtain ⟨r, hr, valid, hres⟩ := approximate_power_ok ha hb
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (approximated_spec .Ratio r valid)
    rw [hres]
    apply PrimitiveSpec.approximation (by simp) (Approximate.power_checked ha hb) hr rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason denied
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  all_goals
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_ratio,primitives.try_ratios]
    exact PrimitiveSpec.undefined

theorem number_and_ratio_spec (op : ir.syntax.Op) {width : Nat} {a b : math.rationals.Rational}
    (d : Slice (Usize × I64)) (ha : Rational.Valid a) (hb : Rational.Valid b)
    (hd : DimShape d.val) (size : d.val.length ≤ width) :
    PrimitiveSpec (op ≠ .Pow) width (fun limbs dims state => primitives.try_number_and_ratio limbs dims state op a d b)
      (Ir.Op.apply δRust op.toIr
      [Ir.make (.num (Rational.toQ a)) (dimOf d.val), .amt (Rational.toQ b) .ratio]) := by
  cases op
  case Mul =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num, Ir.view_ratio,primitives.try_number_and_ratio]
    obtain ⟨v,vd,copy⟩ := dimension_copy_checked d
    obtain ⟨x,events,valueOf,writes,call⟩ := product_checked ha hb false (by simp)
    simp only [Bool.false_eq_true,↓reduceIte] at valueOf
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Num (some v) x (exactly_is valueOf)
      _ (fun dv h => by cases h; rw [vd]; exact ⟨hd,rfl⟩) (by simp))
    apply PrimitiveSpec.dimension copy call (fun _ => .product size writes) rep
    · intro M limbs dims state t u copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t u reason copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro M limbs dims state t reason copy
      simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Div =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num, Ir.view_ratio,primitives.try_number_and_ratio]
    obtain ⟨v,vd,copy⟩ := dimension_copy_checked d
    obtain ⟨out,events,rep,writes,call⟩ := quotient_checked .Num (some v) ha hb
      _ (fun dv h => by cases h; rw [vd]; exact ⟨hd,rfl⟩) (by simp)
    apply PrimitiveSpec.dimension copy call (fun _ => .quotient size writes) rep
    · intro M limbs dims state t u copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M limbs dims state t u reason copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M limbs dims state t reason copy
      simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Pow =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num, Ir.view_ratio,primitives.try_number_and_ratio]
    obtain ⟨r, hr, valid, hres⟩ := approximate_power_ok ha hb
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (approximated_spec .Num r valid)
    rw [hres]
    apply PrimitiveSpec.approximation (by simp) (Approximate.power_checked ha hb) hr rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason denied
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  all_goals
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num, Ir.view_ratio,primitives.try_number_and_ratio]
    exact PrimitiveSpec.undefined

theorem ratio_and_number_spec (op : ir.syntax.Op) {width : Nat} {a b : math.rationals.Rational}
    (e : Slice (Usize × I64)) (ha : Rational.Valid a) (hb : Rational.Valid b)
    (he : DimShape e.val) (size : e.val.length ≤ width) :
    PrimitiveSpec (op ≠ .Pow) width (fun limbs dims state => primitives.try_ratio_and_number limbs dims state op a b e)
      (Ir.Op.apply δRust op.toIr
      [.amt (Rational.toQ a) .ratio, Ir.make (.num (Rational.toQ b)) (dimOf e.val)]) := by
  cases op
  case Mul =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num, Ir.view_ratio,primitives.try_ratio_and_number]
    obtain ⟨v,vd,copy⟩ := dimension_copy_checked e
    obtain ⟨x,events,valueOf,writes,call⟩ := product_checked ha hb false (by simp)
    simp only [Bool.false_eq_true,↓reduceIte] at valueOf
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Num (some v) x (exactly_is valueOf)
      _ (fun dv h => by cases h; rw [vd]; exact ⟨he,rfl⟩) (by simp))
    apply PrimitiveSpec.dimension copy call (fun _ => .product size writes) rep
    · intro M limbs dims state t u copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t u reason copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro M limbs dims state t reason copy
      simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Div =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num, Ir.view_ratio,primitives.try_ratio_and_number]
    by_cases h : e.val = []
    · simp only [h,ite_true,dimOf]
      obtain ⟨out,events,rep,writes,call⟩ := quotient_checked .Ratio
        (some (alloc.vec.Vec.new (Usize × I64))) ha hb 0 (fun dv h => by cases h; exact new_dim_ok) (by simp)
      apply PrimitiveSpec.arithmetic call (fun _ => .quotient (Nat.zero_le width) writes) rep
      · intro M limbs dims state t grant
        exact grant
      · intro M limbs dims state t reason grant
        exact grant
    · have h0 : dimOf e.val ≠ 0 := fun h0 => h ((dimOf_eq_zero_iff he).mp h0)
      simp [h,h0]
      exact PrimitiveSpec.undefined
  case Pow =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num, Ir.view_ratio,primitives.try_ratio_and_number]
    obtain ⟨r, hr, valid, hres⟩ := approximate_power_ok ha hb
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (approximated_spec .Ratio r valid)
    rw [hres]
    apply PrimitiveSpec.approximation (by simp) (Approximate.power_checked ha hb) hr rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason denied
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  all_goals
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num, Ir.view_ratio,primitives.try_ratio_and_number]
    exact PrimitiveSpec.undefined

end Lemma.Proofs
