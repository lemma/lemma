module
public import Proofs.Steps.GivenSpecs
public import Proofs.Math.Rationals
public import Proofs.Steps.PureHas

/-! Package R6: `ratio_unit_size` (`engine/src/core/eval/request.rs`) gives the size of the unit of a
ratio, from the one and the hundred or the thousand that are small natural numbers. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gvc_ratio_small (x : U32) (hx : 0 < x.val) :
    (do let n ← math.naturals.one
        let n1 ← math.naturals.small x
        math.rationals.ratio false n n1) ⦃ r => Rational.Valid r ∧
      Rational.toQ r = 1 / x.val ⦄ := by
  step as ⟨n, hn, hnv⟩
  step as ⟨n1, hn1, hn1v⟩
  have hl1 : LimbsWithin 1 n := LimbsWithin.of_lt hn (by rw [hnv]; decide)
  have hl2 : LimbsWithin 1 n1 := LimbsWithin.of_lt hn1 (by
    rw [hn1v]; have := x.hBounds; simp [UScalarTy.numBits] at this; unfold Lemma.Proofs.base; omega)
  step with ratio_spec false hl1 hl2 (by rw [hn1v]; exact hx) (by decide) as ⟨r, hr, hrv⟩
  have hq : Rational.value r = 1 / (x.val : ℚ) := by
    rw [hrv, hnv, hn1v, signed_false]; simp
  have hxb : x.val < 2 ^ 32 := by
    have := x.hBounds; simpa [UScalarTy.numBits] using this
  refine ⟨⟨hr, ?_⟩, hq⟩
  rw [hq]
  have hxz : ((x.val : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : (1 / (x.val : ℚ)) = ((1 : ℤ) : ℚ) / ((x.val : ℤ) : ℚ) := by push_cast; rfl
  have hc : Nat.Coprime (1 : ℤ).natAbs (x.val : ℤ).natAbs := by simp
  have h1 := Rat.num_div_eq_of_coprime (a := (1 : ℤ)) (b := (x.val : ℤ)) (by exact_mod_cast hx) hc
  have h2 := Rat.den_div_eq_of_coprime (a := (1 : ℤ)) (b := (x.val : ℤ)) (by exact_mod_cast hx) hc
  rw [he]
  unfold InLimit
  rw [h1]
  have h3 : ((((x.val : ℤ) : ℚ)⁻¹ : ℚ)) = 0 ∨ True := Or.inr trivial
  have h2' : (((1 : ℤ) : ℚ) / ((x.val : ℤ) : ℚ)).den = x.val := by exact_mod_cast h2
  rw [h2']
  constructor
  · simp
  · rw [Nat.size_le]; calc x.val < 2 ^ 32 := hxb
      _ ≤ 2 ^ 32768 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

theorem gvRatioUnitSize_proof : GvRatioUnitSize := by
  intro u
  cases u
  · have h := gvc_ratio_small 100#u32 (by decide)
    obtain ⟨r, hr, hv, hq⟩ := s1_spec_exists h
    refine ⟨r, ?_, hv, ?_⟩
    · unfold eval.request.ratio_unit_size; exact hr
    · rw [hq]; simp [ratioUnitIr, RatioUnit.size]
  · have h := gvc_ratio_small 1000#u32 (by decide)
    obtain ⟨r, hr, hv, hq⟩ := s1_spec_exists h
    refine ⟨r, ?_, hv, ?_⟩
    · unfold eval.request.ratio_unit_size; exact hr
    · rw [hq]; simp [ratioUnitIr, RatioUnit.size]

end Lemma.Link
