module
public import Proofs.Math.RationalsForms

@[expose] public section

namespace Lemma.Proofs

/-- A time or date fits the signed microsecond result precisely when the
stored seconds scale to that integer without rounding. -/
def ExactMicros (seconds : math.rationals.Rational) (us : ℤ) : Prop :=
  Rational.value seconds * 1000000 = us ∧ -(2^63) ≤ us ∧ us < 2^63

private theorem scale_parts {q : ℚ} {us : ℤ} (value : q * 1000000 = us) :
    (q.den : ℤ) ∣ 1000000 ∧ q.num * (1000000 / (q.den : ℤ)) = us := by
  have cross : q.num * 1000000 = (q.den : ℤ) * us := by
    have e : (q.num : ℚ) * 1000000 = (q.den : ℚ) * us := by
      rw [← Rat.den_mul_eq_num q, mul_assoc, value]
    exact_mod_cast e
  have dvd : (q.den : ℤ) ∣ 1000000 := by
    have h : (q.den : ℤ) ∣ q.num * 1000000 := ⟨us,cross⟩
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast] at h
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact q.reduced.symm.dvd_of_dvd_mul_left h
  refine ⟨dvd,Int.eq_of_mul_eq_mul_left (a := (q.den : ℤ)) (by exact_mod_cast q.den_ne_zero) ?_⟩
  rw [mul_left_comm, Int.mul_ediv_cancel' dvd,cross]

theorem exact_micros_iff {a : math.rationals.Rational} (valid : Rational.Wf a) (us : ℤ) :
    ExactMicros a us ↔ ∃ x, a = .Small x ∧ x.denominator.val ∣ 1000000 ∧
      x.numerator.val * (1000000 / x.denominator.val) = us ∧ -(2^63) ≤ us ∧ us < 2^63 := by
  constructor
  · rintro ⟨eq,lo,hi⟩
    obtain ⟨dvd,mul⟩ := scale_parts eq
    have pos := (Rational.value a).den_pos
    have le : ((Rational.value a).den : ℤ) ≤ 1000000 :=
      Int.le_of_dvd (by decide) dvd
    have nonzero : 1000000 / ((Rational.value a).den : ℤ) ≠ 0 := by
      intro zero
      have := Int.ediv_mul_cancel dvd
      rw [zero,zero_mul] at this
      contradiction
    have num := Nat.le_mul_of_pos_right (Rational.value a).num.natAbs
      (Int.natAbs_pos.mpr nonzero)
    rw [← Int.natAbs_mul,mul,valid.num] at num
    rw [valid.den] at le
    have bounds : Rational.numeratorOf a < smallBound ∧ Rational.denominatorOf a < smallBound := by
      unfold smallBound
      split at num <;> omega
    obtain ⟨x,rfl⟩ := valid.small_iff.mpr bounds
    have px : 0 < x.denominator.val := Small.Wf.pos valid
    have den : ((Rational.value (.Small x)).den : ℤ) = x.denominator.val := by
      rw [valid.den]
      change (x.denominator.val.natAbs : ℤ) = _
      omega
    have n : (Rational.value (.Small x)).num = x.numerator.val := by
      rw [valid.num]
      simp only [Rational.negativeOf,Rational.numeratorOf,decide_eq_true_eq]
      split <;> omega
    rw [den] at dvd mul
    rw [n] at mul
    exact ⟨x,rfl,dvd,mul,lo,hi⟩
  · rintro ⟨x,rfl,dvd,rfl,lo,hi⟩
    have pos := Small.Wf.pos valid
    refine ⟨?_,lo,hi⟩
    simp only [Rational.value,Small.value,Int.cast_mul]
    rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast pos.ne'),mul_assoc]
    have h := congrArg (fun z : ℤ => (z : ℚ)) (Int.ediv_mul_cancel dvd)
    simpa only [Int.cast_mul,Int.cast_ofNat] using congrArg (fun z => (x.numerator.val : ℚ) * z) h.symm

end Lemma.Proofs
