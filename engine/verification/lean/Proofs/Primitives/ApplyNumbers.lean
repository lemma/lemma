module
public import Proofs.Primitives.PrimitiveStorage

/-! The primitives of two numbers that have dimensions (`primitives::try_numbers`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open Lemma.Link Lemma.Ir.Execution

theorem numbers_spec (op : ir.syntax.Op) {a b : math.rationals.Rational}
    (d e : Slice (Usize × I64)) (ha : Rational.Valid a) (hb : Rational.Valid b)
    (hd : DimShape d.val) (he : DimShape e.val) (hbd : DimBound d.val) (hbe : DimBound e.val)
    (hlen : d.val.length + e.val.length < Usize.max)
    (hv : ∀ v, Ir.Op.apply δRust op.toIr [Ir.make (.num (Rational.toQ a)) (dimOf d.val),
      Ir.make (.num (Rational.toQ b)) (dimOf e.val)] = some (.ok v) → ValueBounded v) :
    PrimitiveSpec (op ≠ .Pow) (d.val.length + e.val.length) (fun limbs dims state => primitives.try_numbers limbs dims state op a d b e)
      (Ir.Op.apply δRust op.toIr
      [Ir.make (.num (Rational.toQ a)) (dimOf d.val),
        Ir.make (.num (Rational.toQ b)) (dimOf e.val)]) := by
  obtain ⟨o,events,call,ord⟩ := compare_checked ha hb
  obtain ⟨out,finish,rep⟩ := spec_imp_exists (compared_spec op ord)
  cases op
  case Add =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers]
    refine PrimitiveSpec.sameDimension hd he fun _ => ?_
    obtain ⟨v,vd,copy⟩ := dimension_copy_checked d
    obtain ⟨x,events,valueOf,writes,call⟩ := sum_signed_checked ha hb false
    rw [signed_false] at valueOf
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Num (some v) x (exactly_is valueOf)
      _ (fun dv h => by cases h; rw [vd]; exact ⟨hd,rfl⟩) (by simp))
    apply PrimitiveSpec.dimension copy call (fun _ => .sum (Nat.le_add_right _ _) writes) rep
    · intro M limbs dims state t u copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t u reason copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro M limbs dims state t reason copy
      simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Sub =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers]
    refine PrimitiveSpec.sameDimension hd he fun _ => ?_
    obtain ⟨v,vd,copy⟩ := dimension_copy_checked d
    obtain ⟨x,events,valueOf,writes,call⟩ := sum_signed_checked ha hb true
    rw [signed_true,← sub_eq_add_neg] at valueOf
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Num (some v) x (exactly_is valueOf)
      _ (fun dv h => by cases h; rw [vd]; exact ⟨hd,rfl⟩) (by simp))
    apply PrimitiveSpec.dimension copy call (fun _ => .sum (Nat.le_add_right _ _) writes) rep
    · intro M limbs dims state t u copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t u reason copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro M limbs dims state t reason copy
      simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Mul =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers]
    obtain ⟨v,shape,value,_,copy⟩ := dim_combined_checked hd he hbd hbe hlen false
    have dim : dimOf v.val = dimOf d.val + dimOf e.val := by
      simpa [sgn] using value
    change DimensionResult _ _ (freshEvents (d.val.length + e.val.length)) at copy
    obtain ⟨x,events,valueOf,writes,call⟩ := product_checked ha hb false (by simp)
    simp only [Bool.false_eq_true,↓reduceIte] at valueOf
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Num (some v) x (exactly_is valueOf)
      _ (fun dv h => by cases h; exact ⟨shape,dim⟩) (by simp))
    apply PrimitiveSpec.dimension copy call (fun _ => .product (le_refl _) writes) rep
    · intro M limbs dims state t u copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t u reason copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro M limbs dims state t reason copy
      simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Div =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers]
    obtain ⟨v,shape,value,_,copy⟩ := dim_combined_checked hd he hbd hbe hlen true
    have dim : dimOf v.val = dimOf d.val - dimOf e.val := by
      simpa [sgn,sub_eq_add_neg] using value
    change DimensionResult _ _ (freshEvents (d.val.length + e.val.length)) at copy
    obtain ⟨out,events,rep,writes,call⟩ := quotient_checked .Num (some v) ha hb
      _ (fun dv h => by cases h; exact ⟨shape,dim⟩) (by simp)
    apply PrimitiveSpec.dimension copy call (fun _ => .quotient (le_refl _) writes) rep
    · intro M limbs dims state t u copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M limbs dims state t u reason copy grant
      simp [copy,grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M limbs dims state t reason copy
      simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Mod =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers]
    obtain ⟨r,events,rep,writes,call⟩ := remainder_checked ha hb
    apply PrimitiveSpec.arithmetic call (fun _ => .remainder writes) rep
    · exact fun _ _ _ _ h => h
    · exact fun _ _ _ _ _ h => h
  case Round =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers,primitives.try_stepped_numbers]
    refine PrimitiveSpec.sameDimension hd he fun _ => ?_
    exact PrimitiveSpec.stepped .Num d .Nearest ha hb hd hbd (by simp) (Nat.le_add_right _ _)
  case Floor =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers,primitives.try_stepped_numbers]
    refine PrimitiveSpec.sameDimension hd he fun _ => ?_
    exact PrimitiveSpec.stepped .Num d .Down ha hb hd hbd (by simp) (Nat.le_add_right _ _)
  case Ceil =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers,primitives.try_stepped_numbers]
    refine PrimitiveSpec.sameDimension hd he fun _ => ?_
    exact PrimitiveSpec.stepped .Num d .Up ha hb hd hbd (by simp) (Nat.le_add_right _ _)
  case Lt | Le | Gt | Ge | Is =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers]
    refine PrimitiveSpec.sameDimension hd he fun _ => ?_
    apply PrimitiveSpec.arithmetic call.call (fun _ => .compare call.writes) rep
    · intro M limbs dims state t grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason grant
      simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  case Pow =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers] at hv ⊢
    by_cases h : e.val = []
    · simp only [h, ite_true, dimOf] at hv ⊢
      obtain ⟨out,finish,rep⟩ := spec_imp_exists (powered_spec ha hb d hd (fun v h' => hv v trivial h'))
      exact PrimitiveSpec.power rep (by simp [directPrimitive,finish])
    · have h0 : dimOf e.val ≠ 0 := fun h0 => h ((dimOf_eq_zero_iff he).mp h0)
      simp [h, h0]
      exact PrimitiveSpec.undefined
  all_goals
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Ir.view_make_num,primitives.try_numbers]
    exact PrimitiveSpec.undefined

end Lemma.Proofs
