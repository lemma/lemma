module
public import Proofs.Primitives.ApplyRatios

/-! The primitives of two numbers that have dimensions (`primitives::numbers`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- A primitive that needs the same dimension of its operands. -/
theorem dim_branch {d e : Slice (Usize × I64)} (hd : DimShape d.val) (he : DimShape e.val)
    {X : Result primitives.Applied} {Y : Option Ir.Res}
    (hX : dimOf d.val = dimOf e.val → X ⦃ r => r.Rep Y ⦄) :
    (do
      let b1 ← ir.syntax.same_dimension d e
      if b1 = true then X else ok primitives.Applied.Undefined) ⦃ r =>
        r.Rep (if dimOf d.val = dimOf e.val then Y else none) ⦄ := by
  step with same_dimension_spec hd he as ⟨b1, hb1⟩
  by_cases h : dimOf d.val = dimOf e.val
  · have hb1' : b1 = true := hb1.mpr h
    simp only [hb1', ite_true]
    rw [ite_eq_left h]
    exact hX h
  · have hb1' : b1 = false := by simpa using mt hb1.mp h
    simp only [hb1', Bool.false_eq_true, ite_false]
    rw [ite_eq_right h]
    simp [primitives.Applied.Rep]

theorem numbers_spec (op : ir.syntax.Op) {a b : math.rationals.Rational}
    (d e : Slice (Usize × I64)) (ha : Rational.Valid a) (hb : Rational.Valid b)
    (hd : DimShape d.val) (he : DimShape e.val) (hbd : DimBound d.val) (hbe : DimBound e.val)
    (hlen : d.val.length + e.val.length < Usize.max)
    (hv : ∀ v, Ir.Op.apply δRust op.toIr [Ir.make (.num (Rational.toQ a)) (dimOf d.val),
      Ir.make (.num (Rational.toQ b)) (dimOf e.val)] = some (.ok v) → ValueBounded v) :
    primitives.numbers op a d b e ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr
      [Ir.make (.num (Rational.toQ a)) (dimOf d.val),
        Ir.make (.num (Rational.toQ b)) (dimOf e.val)]) ⦄ := by
  unfold primitives.numbers primitives.stepped_numbers
  have hdv : ∀ v : alloc.vec.Vec (Usize × I64), v.val = d.val →
      ∀ dv, some v = some dv → DimShape dv.val ∧ dimOf dv.val = dimOf d.val := fun v hv dv h => by
    cases h; rw [hv]; exact ⟨hd, rfl⟩
  have hcmp : ∀ (o : math.orders.Order) (hO : OrderOf (Rational.toQ a) (Rational.toQ b) o)
      (op' : ir.syntax.Op), (primitives.compared op' o) ⦃ r => r.Rep
        (match op' with
        | .Lt => some (Ir.holds (Rational.toQ a < Rational.toQ b))
        | .Le => some (Ir.holds (Rational.toQ a ≤ Rational.toQ b))
        | .Gt => some (Ir.holds (Rational.toQ b < Rational.toQ a))
        | .Ge => some (Ir.holds (Rational.toQ b ≤ Rational.toQ a))
        | .Is => some (Ir.holds (Rational.toQ a = Rational.toQ b))
        | _ => none) ⦄ := fun o hO op' => compared_spec op' hO
  cases op
  case Add =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    step with copied_spec d as ⟨v, hv⟩
    obtain ⟨x, hx, hX⟩ := rationals_add_ok ha hb
    rw [hx]
    simp only [bind_ok]
    exact exact_spec .Num _ x hX _ (hdv v hv) (by simp)
  case Sub =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    step with copied_spec d as ⟨v, hv⟩
    obtain ⟨x, hx, hX⟩ := rationals_subtract_ok ha hb
    rw [hx]
    simp only [bind_ok]
    exact exact_spec .Num _ x hX _ (hdv v hv) (by simp)
  case Mod =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    exact remainder_spec ha hb
  case Mul =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    step with dimension_sum_spec hd he hbd hbe hlen as ⟨o, out, ho, hs, hdo⟩
    subst ho
    obtain ⟨x, hx, hX⟩ := rationals_multiply_ok ha hb
    rw [hx]
    simp only [bind_ok]
    exact exact_spec .Num _ x hX _ (fun dv h => by cases h; exact ⟨hs, hdo⟩) (by simp)
  case Div =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    step with dimension_difference_spec hd he hbd hbe hlen as ⟨o, out, ho, hs, hdo⟩
    subst ho
    exact quotient_spec .Num _ ha hb _ (fun dv h => by cases h; exact ⟨hs, hdo⟩) (by simp)
  case Round =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    exact stepped_spec .Num d .Nearest ha hb hd hbd (by simp)
  case Floor =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    exact stepped_spec .Num d .Down ha hb hd hbd (by simp)
  case Ceil =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    exact stepped_spec .Num d .Up ha hb hd hbd (by simp)
  case Lt =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact hcmp o hO .Lt
  case Le =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact hcmp o hO .Le
  case Gt =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact hcmp o hO .Gt
  case Ge =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact hcmp o hO .Ge
  case Is =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num]
    refine dim_branch hd he fun _ => ?_
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact hcmp o hO .Is
  case Pow =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num] at hv ⊢
    by_cases h : e.val = []
    · simp only [h, ite_true, dimOf] at hv ⊢
      exact powered_spec ha hb d hd (fun v h' => hv v trivial h')
    · have h0 : dimOf e.val ≠ 0 := fun h0 => h ((dimOf_eq_zero_iff he).mp h0)
      simp [h, h0, primitives.Applied.Rep]
  all_goals simp [ir.syntax.Op.toIr, Ir.Op.apply, Lemma.Ir.view_make_num, primitives.Applied.Rep]

end Lemma.Proofs
