module
public import Specification.Link.Plan
public import Proofs.Math.Basic

/-! The saturating arithmetic of `plan::bound`: a count is a `u128` that is at most `2^100`
(`CAP`, above every `usize`), and `sat_add` and `sat_mul` are the sum and the product of naturals,
clamped at `CAP`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

theorem CAP_spec : plan.bound.CAP ⦃ r => r.val = planCap ⦄ := by
  unfold plan.bound.CAP planCap
  have h := UScalar.ShiftLeft_IScalar_spec (1#u128) (100#i32) (UScalar.size .U128) (by simp)
    (by simp) rfl
  simp only [HShiftLeft.hShiftLeft] at h ⊢
  refine spec_mono h ?_
  intro z hz
  rw [hz.1]
  have : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  simp [IScalar.toNat, this]
  decide

theorem planCap_lt : planCap + planCap < U128.max := by
  unfold planCap
  simp [U128.max, U128.numBits]

@[step]
theorem sat_add_spec (a b : U128) (hb : b.val ≤ planCap) :
    plan.bound.sat_add a b ⦃ r => r.val = min (a.val + b.val) planCap ⦄ := by
  unfold plan.bound.sat_add
  step with CAP_spec as ⟨c, hc⟩
  step as ⟨d, hd⟩
  split
  · have h1 : d.val < a.val := by scalar_tac
    simp only [spec_ok]; omega
  · have h1 : ¬ d.val < a.val := by scalar_tac
    step as ⟨e, he⟩
    omega

@[step]
theorem sat_mul_spec (a b : U128) :
    plan.bound.sat_mul a b ⦃ r => r.val = min (a.val * b.val) planCap ⦄ := by
  unfold plan.bound.sat_mul
  split
  · have : a.val = 0 := by scalar_tac
    simp [spec_ok, this]
  · split
    · have : b.val = 0 := by scalar_tac
      simp [spec_ok, this]
    · have ha : 0 < a.val := by scalar_tac
      have hb : 0 < b.val := by scalar_tac
      step with CAP_spec as ⟨c, hc⟩
      step as ⟨d, hd⟩
      split
      · have h1 : d.val < a.val := by scalar_tac
        simp only [spec_ok]
        have : planCap < a.val * b.val := by
          have h2 : c.val / b.val < a.val := by omega
          have := Nat.lt_mul_of_div_lt (by omega : c.val / b.val < a.val) hb
          rw [← hc] at *
          omega
        omega
      · have h1 : ¬ d.val < a.val := by scalar_tac
        have : a.val * b.val ≤ planCap := by
          have := Nat.mul_le_of_le_div _ _ _ (by omega : a.val ≤ c.val / b.val)
          omega
        have := planCap_lt
        step as ⟨e, he⟩
        omega

end Lemma.Link
