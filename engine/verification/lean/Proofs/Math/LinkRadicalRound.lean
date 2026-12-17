module
public import Proofs.Math.RadicalRound
public import Proofs.Math.LinkQuadratic
public import Proofs.Math.ApproximateTrigonometry
public import Proofs.Math.ApproximateRoots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Quadratic

private theorem sqrt_width {n k : ℕ} (hk : k ≠ 0) (hn : n < base ^ k) :
    WithinLimbs k (Nat.sqrt n : ℚ) := by
  unfold WithinLimbs
  simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  exact ⟨lt_of_le_of_lt (Nat.sqrt_le_self _) hn, Nat.one_lt_pow hk (by decide)⟩

theorem term_floor_spec {d : ℚ} {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (h : Rep x a) :
    math.quadratic.term_floor x ⦃ r => WorkNumber (1024 + 1024 + 1024) r ∧
      Rational.value r = (⌊|(a.coefficient : ℝ) * √(d : ℝ)|⌋ : ℚ) ⦄ := by
  unfold math.quadratic.term_floor
  step with parts_operand h.k as ⟨k, hk, _, ek⟩
  step with parts_operand h.basis as ⟨b, hb, _, eb⟩
  step with multiply_sized hk.numerator hk.numerator (by decide) as ⟨i, hi, ei⟩
  step with multiply_sized hi hb.numerator (by decide) as ⟨n, hn, en⟩
  step with multiply_sized hk.denominator hk.denominator (by decide) as ⟨j, hj, ej⟩
  step with multiply_sized hj hb.denominator (by decide) as ⟨m, hm, em⟩
  have pos : 0 < Natural.value m := by
    rw [em, ej]
    exact Nat.mul_pos (Nat.mul_pos hk.wf.pos hk.wf.pos) hb.wf.pos
  step with divide_sized hn hm.wf pos (by decide) as ⟨q, hq, _, eq, _⟩
  step with Approximate.square_root_spec (hq.mono (by decide)) as ⟨r, hr, er⟩
  step with whole_spec false hr as ⟨z, hz, ez⟩
  have ed : (0 : ℝ) ≤ d := by exact_mod_cast h.nonneg
  have square : ((a.coefficient : ℝ) * √(d : ℝ)) * (a.coefficient * √(d : ℝ)) =
      (Natural.value n : ℝ) / Natural.value m := by
    have mag : (Natural.value n : ℝ) / Natural.value m =
        Approximate.magnitude k * Approximate.magnitude k * Approximate.magnitude b := by
      rw [en, ei, em, ej]
      unfold Approximate.magnitude
      push_cast
      rw [div_mul_div_comm, div_mul_div_comm]
    change Parts.value k = Rational.toQ x.coefficient at ek
    change Parts.value b = Rational.toQ x.radicand at eb
    rw [mag, Approximate.magnitude_eq, Approximate.magnitude_eq, ek, eb, h.k_eq,
        h.basis_eq, abs_of_nonneg ed, abs_mul_abs_self, mul_mul_mul_comm, Real.mul_self_sqrt ed]
  have width : WithinLimbs (1024 + 1024 + 1024) (Rational.value z) := by
    rw [ez, signed_false, er]
    exact sqrt_width (by decide) hq.lt
  refine ⟨⟨hz,width⟩, ?_⟩
  rw [ez, signed_false, er, eq, ← Ir.Quadratic.term_floor _ _ pos _ square, Int.cast_natCast]

/-- Both integer estimates come from the Rust operand. The root may be
dependent, zero, or irrational. Only the exact comparison selects the floor. -/
theorem floor_bracket {d : ℚ} {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (h : Rep x a) :
    ∃ i j, math.rationals.floor_integer x.constant = ok i ∧
      math.quadratic.term_floor x = ok j ∧
      Rational.Valid i ∧ Rational.toQ i = ⌊a.constant⌋ ∧
      WorkNumber (1024 + 1024 + 1024) j ∧ Rational.toQ j = a.termFloor ∧
      let low := if a.coefficient < 0 then Rational.toQ i - Rational.toQ j - 1
        else Rational.toQ i + Rational.toQ j
      (if (low : ℝ) + 1 ≤ a.value then low + 1 else low) = (⌊a.value⌋ : ℚ) := by
  obtain ⟨i,hi,vi,ei⟩ := rationals_floor_integer_ok h.c
  obtain ⟨j,hj,vj,ej⟩ := spec_imp_exists (term_floor_spec h)
  rw [h.c_eq] at ei
  refine ⟨i,j,hi,hj,vi,ei,vj,ej,?_⟩
  change Rational.toQ j = _ at ej
  have eq : ⌊(a.constant : ℝ)⌋ = ⌊a.constant⌋ := by simp
  rw [← eq] at ei
  rw [ei,ej]
  have hs : (0 : ℝ) ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have f := Ir.Quadratic.floor_candidates (a.constant : ℝ) (a.coefficient * √(d : ℝ))
    _ _ rfl rfl
  by_cases zero : √(d : ℝ) = 0
  · have left := Int.floor_le (a.constant : ℝ)
    have right := Int.lt_floor_add_one (a.constant : ℝ)
    simp [Ir.Quadratic.value, zero]
    rw [eq] at left right
    split <;> split <;> push_cast at * <;> linarith
  have neg : (a.coefficient : ℝ) * √(d : ℝ) < 0 ↔ a.coefficient < 0 := by
    have hp := lt_of_le_of_ne hs (Ne.symm zero)
    constructor
    · intro hn
      by_contra! hnn
      exact hn.not_ge (mul_nonneg (by exact_mod_cast hnn) hs)
    · intro hn
      exact mul_neg_of_neg_of_pos (by exact_mod_cast hn) hp
  have cast := congrArg (fun z : ℤ => (z : ℚ)) f
  dsimp only
  by_cases hn : a.coefficient < 0 <;>
    simpa [Ir.Quadratic.value, neg, hn] using cast

end Lemma.Link.Quadratic
