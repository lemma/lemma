module
public import Proofs.Plan.TypingRustNeeds
public import Proofs.Plan.MeasuresWide2
public import Proofs.Math.LinkExact
public import Proofs.Plan.OccParts

/-! `literal_of` against `LitRep` (`NeedLiteralOf`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir Lemma.Link

namespace Lemma.Link

theorem literalOf_proof : NeedLiteralOf := by
  intro q hq
  have hwf := hq
  have hnum := hwf.num
  have hden := hwf.den
  apply spec_ex
  unfold plan.types.literal_of
  step with is_integer_spec hwf as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    have hden1 : (Rational.toQ q).den = 1 := by
      obtain ⟨n, hn⟩ := hb.mp hbt
      show (Rational.value q).den = 1
      rw [hn]; exact Rat.den_intCast n
    have hle : (alloc.vec.Vec.len q.numerator.limbs ≤ 2#usize) ↔ q.numerator.limbs.val.length ≤ 2 := by
      rw [UScalar.le_equiv]
      simp
    by_cases hi64 : q.numerator.limbs.val.length ≤ 2
    · have hi64' : (alloc.vec.Vec.len q.numerator.limbs ≤ 2#usize) := hle.mpr hi64
      simp only [hi64', ↓reduceIte]
      have hl2 := hi64
      have hv64 : Natural.value q.numerator < 2 ^ 64 := by
        have := (Natural.length_iff hwf.numerator (k := 2)).mp hl2
        have h2 : base ^ 2 = 2 ^ 64 := by unfold base; norm_num
        omega
      step with Meas.wide_low_u64_spec q.numerator as ⟨lo, hlo⟩
      have hlov : lo.val = Natural.value q.numerator := by
        rw [hlo, ← Meas.nat_two hl2]; rfl
      step with UScalar.hcast_inBounds_spec IScalarTy.I128 lo (by scalar_tac) as ⟨mg, hmg⟩
      have hnabs : (Rational.toQ q).num = if q.negative = true then -(Natural.value q.numerator : ℤ)
          else (Natural.value q.numerator : ℤ) := hnum
      by_cases hneg : q.negative = true
      · simp only [hneg, ↓reduceIte]
        step as ⟨i2, hi2⟩
        refine ⟨Rational.toQ q, rfl, hden1, ?_⟩
        rw [hnabs]
        simp only [hneg, ↓reduceIte]
        omega
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
        refine (spec_ok _).mpr ?_
        refine ⟨Rational.toQ q, rfl, hden1, ?_⟩
        rw [hnabs]
        simp only [hneg, Bool.false_eq_true, ↓reduceIte]
        omega
    · have hi64' : ¬ (alloc.vec.Vec.len q.numerator.limbs ≤ 2#usize) := fun h => hi64 (hle.mp h)
      simp only [hi64', ↓reduceIte]
      refine (spec_ok _).mpr ?_
      refine ⟨Rational.toQ q, rfl, hden1, ?_⟩
      have h1 : ¬ Natural.value q.numerator < base ^ 2 := by
        intro h; apply hi64
        rw [Natural.length_iff hwf.numerator]
        have h2 : base ^ 2 = 2 ^ 64 := by unfold base; norm_num
        omega
      have h2 : (Rational.toQ q).num.natAbs = Natural.value q.numerator := by
        show (Rational.value q).num.natAbs = _
        rw [hnum]; split_ifs <;> simp
      rw [h2]
      have : base ^ 2 = 2 ^ 64 := by unfold base; norm_num
      omega
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    refine (spec_ok _).mpr ?_
    refine ⟨Rational.toQ q, rfl, ?_⟩
    intro h1
    apply hbt
    apply hb.mpr
    exact ⟨(Rational.toQ q).num, ((Rat.den_eq_one_iff _).mp h1).symm⟩

end Lemma.Link
