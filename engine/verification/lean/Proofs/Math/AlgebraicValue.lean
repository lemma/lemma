module
public import Proofs.Math.Biquadratic
public import Proofs.Math.Symbolic

@[expose] public section

namespace Lemma.Ir

variable {d e : ℚ}

theorem Quadratic.inBasis_value (hd : 0 ≤ d) (he : 0 ≤ e)
    {x : Quadratic e} {y : Quadratic d} (h : x.inBasis d = some y) :
    y.constant = x.constant ∧ y.value = x.value := by
  unfold inBasis at h
  split at h
  · cases h
    subst e
    exact ⟨rfl,rfl⟩
  split at h
  · rename_i hz
    cases h
    rcases hz with h | h <;> simp [value,rational,h]
  split at h
  · rename_i hk
    cases h
    have eq := hk.2.2.choose_spec.1
    have nn : 0 ≤ hk.2.2.choose := by
      exact_mod_cast (show (0 : ℝ) ≤ hk.2.2.choose by rw [eq]; positivity)
    have sq : hk.2.2.choose ^ 2 = e / d := by
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_pow,eq,Real.sq_sqrt (by exact_mod_cast div_nonneg he hd)]
    refine ⟨rfl, rebase_value (k := hk.2.2.choose) ?_⟩
    unfold rebase
    rw [ite_eq_left (congrArg (· * d) sq |>.trans (div_mul_cancel₀ _ hk.1)).symm, abs_of_nonneg nn]
  contradiction

def arithmeticValue (op : Op) (a b z : ℝ) : Prop :=
  match op with
  | .add => z = a + b
  | .sub => z = a - b
  | .mul => z = a * b
  | .div => b ≠ 0 ∧ z = a / b
  | _ => False

theorem Quadratic.combine_value (hd : 0 ≤ d) {op : Op} {x y : Quadratic d}
    {z : Radical} (h : combine op x y = some z) : arithmeticValue op x.value y.value z.value := by
  unfold combine at h
  split at h <;> (try split at h) <;> cases h
  · exact add_value x y
  · exact sub_value x y
  · exact mul_value hd x y
  · rename_i fit
    exact fit.correct hd

theorem Quadratic.arithmetic_value (hd : 0 ≤ d) (he : 0 ≤ e) {op : Op}
    {x : Quadratic d} {y : Quadratic e} {z : Radical} (h : arithmetic op x y = some z) :
    arithmeticValue op x.value y.value z.value := by
  unfold arithmetic at h
  split at h
  · rename_i y' hy
    rw [← (inBasis_value hd he hy).2]
    exact combine_value hd h
  split at h
  · rename_i hop
    dsimp only at h
    split at h <;> cases h
    rcases hop with rfl | rfl <;> simp [arithmeticValue,Radical.value,Biquadratic.pair_value]
  contradiction

theorem Biquadratic.product_value {r s : ℚ} (hd : 0 ≤ d) (he : 0 ≤ e)
    {x : Biquadratic d e} {y : Biquadratic r s} {z : Radical} (h : x.product y = some z) :
    z.value = x.value * y.value := by
  unfold product at h
  split at h
  · rename_i eq
    rcases eq with ⟨rfl,rfl⟩
    dsimp only at h
    split at h <;> cases h
    exact mul_value hd he x y
  contradiction

end Lemma.Ir
