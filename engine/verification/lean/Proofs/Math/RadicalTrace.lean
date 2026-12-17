module
public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.Analysis.Real.Sqrt

/-! A basis-independent projection for the numeric key. The normalized trace
fixes rationals and kills irrational square roots, even if other roots used
in the same expression generate overlapping fields. -/
@[expose] public section

namespace Lemma.Ir.RadicalOrder

open Polynomial Algebra
noncomputable abbrev K := algebraicClosure ℚ ℝ

theorem extend_trace :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x : K, f (x : ℝ) = normalizedTrace ℚ K x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective K.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr K.val.injective)
  refine ⟨(normalizedTrace ℚ K).comp g, fun x => ?_⟩
  have hx : g (x : ℝ) = x := LinearMap.congr_fun hg x
  rw [LinearMap.comp_apply,hx]

noncomputable def component : ℝ →ₗ[ℚ] ℚ := extend_trace.choose

theorem component_rat (q : ℚ) : component (q : ℝ) = q := by
  have h := extend_trace.choose_spec (algebraMap ℚ K q)
  rw [normalizedTrace_algebraMap_apply_eq_self] at h
  simpa [component] using h

theorem component_mul (q : ℚ) (x : ℝ) : component (q * x) = q * component x := by
  rw [← Rat.smul_def,map_smul,smul_eq_mul]

theorem component_root {d : ℚ} (hd : 0 ≤ d)
    (hi : ¬ ∃ q : ℚ, (q : ℝ) = √(d : ℝ)) : component √(d : ℝ) = 0 := by
  have sq : (√(d : ℝ)) ^ 2 = algebraMap ℚ ℝ d := by
    simpa using Real.sq_sqrt (by exact_mod_cast hd : 0 ≤ (d : ℝ))
  have mem : √(d : ℝ) ∈ K := mem_algebraicClosure_iff.mpr
    (IsIntegral.of_pow (by decide : 0 < 2) (sq.symm ▸ isIntegral_algebraMap)).isAlgebraic
  let x : K := ⟨_,mem⟩
  have root : x ^ 2 = algebraMap ℚ K d := by
    apply K.val.injective
    rw [map_pow]
    change (x : ℝ) ^ 2 = K.val (algebraMap ℚ K d)
    rw [AlgHom.commutes]
    exact sq
  have no : ∀ q : ℚ, q ^ 2 ≠ d := by
    intro q h
    apply hi
    refine ⟨|q|,?_⟩
    rw [← h,Rat.cast_pow,Real.sqrt_sq_eq_abs,Rat.cast_abs]
  have poly := minpoly.eq_of_irreducible_of_monic
    (irreducible_X_pow_sub_C_of_prime Nat.prime_two no)
    (by simp [root] : aeval x (X^2 - C d) = 0) (monic_X_pow_sub_C d (by decide))
  change component (x : ℝ) = 0
  rw [component,extend_trace.choose_spec,normalizedTrace_minpoly,← poly,
    nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_sub_C]; decide)]
  simp [coeff_X_pow]

end Lemma.Ir.RadicalOrder
