module
public import Specification.Ir.Soundness
public import Proofs.Math.FitsOne

@[expose] public section

namespace Lemma.Ir

theorem fits_of_square {q : ℚ} (h : Fits (q ^ 2)) : Fits q := by
  unfold Fits at h
  rw [Rat.num_pow, Int.natAbs_pow, Rat.den_pow] at h
  exact ⟨lt_of_le_of_lt (Nat.le_self_pow (by decide) _) h.1,
    lt_of_le_of_lt (Nat.le_self_pow (by decide) _) h.2⟩

theorem squareRoot_num_ok {a : ℚ} {v : Value} (ha : Fits a)
    (hv : squareRoot a = .ok v) : v.OfElem .number := by
  unfold squareRoot at hv
  split at hv
  · contradiction
  next h =>
    split at hv
    next hex =>
      cases hv
      have he : hex.choose ^ 2 = a := by
        apply Rat.cast_injective (α := ℝ)
        rw [Rat.cast_pow, hex.choose_spec, Real.sq_sqrt (by exact_mod_cast not_lt.mp h)]
      exact fits_of_square (he.symm ▸ ha : Fits (hex.choose ^ 2))
    next =>
      cases hv
      exact ⟨rfl, not_lt.mp h, ha, ⟨by simp, by simpa using FUnit.fits_one.2⟩, FUnit.fits_one⟩

end Lemma.Ir
