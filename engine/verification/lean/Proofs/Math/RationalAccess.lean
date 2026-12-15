module
public import Proofs.Math.LinkExact

/-! Reading the stored fraction through the public functions of `engine/src/core/math/rationals.rs`. -/

@[expose] public section

open Aeneas.Std Result

namespace Lemma.Proofs

/-- For either representation the three reads give the canonical parts, including the sign
reported by `is_negative`. Interpreting the returned limbs recovers the exact stored value. -/
theorem rationals_parts_ok {a : math.rationals.Rational} (ha : Rational.Wf a) :
    ∃ p s n d, math.rationals.parts a = ok p ∧
      math.rationals.Parts.is_negative p = ok s ∧
      math.rationals.Parts.impl.numerator p = ok n ∧
      math.rationals.Parts.impl.denominator p = ok d ∧
      math.rationals.is_negative a = ok s ∧ PartsOf a ⟨s, n, d⟩ ∧
      signed s ((Natural.value n : ℚ) / Natural.value d) = Rational.toQ a := by
  obtain ⟨p, hp, h⟩ := spec_imp_exists (parts_spec ha)
  obtain ⟨s, hs, hsign⟩ := spec_imp_exists (is_negative_spec ha)
  have he : s = p.negative := by
    rw [h.negative, Bool.eq_iff_iff, hsign, ha.negative_iff]
  exact ⟨p, p.negative, p.numerator, p.denominator, hp, rfl, rfl, rfl, he ▸ hs, h, h.value ha⟩

/-- Rebuilding a valid operand from the three reads returns the original Rust representation. -/
theorem rationals_parts_roundtrip {a : math.rationals.Rational} (ha : Rational.Valid a) :
    (do
      let p ← math.rationals.parts a
      let s ← math.rationals.Parts.is_negative p
      let n ← math.rationals.Parts.impl.numerator p
      let d ← math.rationals.Parts.impl.denominator p
      math.rationals.ratio s n d) = ok a := by
  obtain ⟨p, s, n, d, hp, hs, hn, hd, _, h, hv⟩ := rationals_parts_ok ha.wf
  have ho := h.operand ha
  obtain ⟨r, hr, hw, he⟩ := spec_imp_exists
    (ratio_spec s ho.numerator ho.denominator ho.wf.pos (by decide))
  have eq := (Rational.eq_iff hw ha.wf).mpr (he.trans hv)
  simp only [hp, bind_ok, hs, hn, hd, hr, eq]

end Lemma.Proofs
