module
public import Proofs.Math.RootFits
public import Proofs.Primitives.ApplyUnary

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

theorem apply_root {a : math.rationals.Rational} (ha : Rational.Valid a)
    {ops : Slice primitives.Operand} {dim : alloc.vec.Vec (Usize × I64)}
    (input : ops.val = [⟨.Num a,dim⟩]) :
    primitives.apply .Sqrt ops ⦃ r => r.Rep (some (Ir.squareRoot (Rational.toQ a))) ⦄ := by
  have hn : Slice.len ops = 1#usize := by
    apply UScalar.eq_of_val_eq
    have hl : (Slice.len ops).val = ops.val.length := Slice.len_val ops
    rw [hl, input]
    rfl
  unfold primitives.apply
  rw [ite_eq_left hn]
  step as ⟨o, ho⟩
  have he : o = ⟨.Num a,dim⟩ := by rw [ho]; simp [input]
  obtain ⟨one,hone,_,_⟩ := rationals_one_ok
  simp only [he, primitives.unary, primitives.number, hone, bind_ok, primitives.function]
  exact square_root_spec ha

/-- An admitted operand returns a typed exact value or a domain violation.
No precision parameter, rounding decision or success premise is needed. -/
theorem apply_root_result {a : math.rationals.Rational} (ha : Rational.Valid a)
    {ops : Slice primitives.Operand} {dim : alloc.vec.Vec (Usize × I64)}
    (input : ops.val = [⟨.Num a,dim⟩]) :
    ∃ r, primitives.apply .Sqrt ops = ok r ∧
      (if Rational.toQ a < 0 then r = .Fault .OutsideDomain else
       ∃ o : primitives.Operand, r = .Done o ∧ o.Ok ∧ o.toValue.OfElem .number ∧
         ((∃ q, o.toValue = .num q ∧ (q : ℝ) = Real.sqrt (Rational.toQ a)) ∨
          ∃ x, o.toValue = .radical x 0 ∧ x.value = Real.sqrt (Rational.toQ a) ∧
            Irrational (Real.sqrt (Rational.toQ a)))) := by
  obtain ⟨r, hr, h⟩ := spec_imp_exists (apply_root ha input)
  refine ⟨r,hr,?_⟩
  split
  next hn =>
    rw [Ir.squareRoot, ite_eq_left hn] at h
    cases r with
    | Fault c => cases c <;> simp_all [primitives.Applied.Rep, primitives.Cause.Rep]
    | _ => contradiction
  next hn =>
    obtain ⟨v,hv,meaning⟩ : ∃ v, Ir.squareRoot (Rational.toQ a) = .ok v ∧
        ((∃ q, v = .num q ∧ (q : ℝ) = Real.sqrt (Rational.toQ a)) ∨
          ∃ x, v = .radical x 0 ∧ x.value = Real.sqrt (Rational.toQ a) ∧
            Irrational (Real.sqrt (Rational.toQ a))) := by
      rcases squareRoot_value (not_lt.mp hn) with ⟨q,hq,eq⟩ | ⟨x,hx,eq,hi⟩
      · exact ⟨_,hq,.inl ⟨q,rfl,eq⟩⟩
      · exact ⟨_,hx,.inr ⟨x,rfl,eq,hi⟩⟩
    rw [hv] at h
    cases r with
    | Done o =>
      obtain ⟨hok,rfl⟩ := h
      exact ⟨o,rfl,hok,Ir.squareRoot_num_ok ha.fits hv,meaning⟩
    | _ => contradiction

end Lemma.Proofs
