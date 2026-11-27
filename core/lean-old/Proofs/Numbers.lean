import Proofs.Rationals

/-! Numbers within the limit of exact arithmetic, as the rules read them. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open Specification

theorem limbs_eq (l : List U32) : limbs l = nat l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [limbs, nat, ih, base_eq]; norm_num

theorem natural_eq (n : math.naturals.Natural) : natural n = Natural.value n := limbs_eq _

theorem rational_eq (r : math.rationals.Rational) : rational r = Rational.value r := by
  unfold rational Rational.value signed
  rw [natural_eq, natural_eq]
  split_ifs <;> ring

theorem within_iff {n : Nat} : Within n ↔ n < limit := by
  rw [Within, limit, exactBits, limitBits]

theorem fits_iff {q : ℚ} : Fits q ↔ InLimit q := by
  unfold Fits InLimit
  rw [within_iff, within_iff, lt_limit_iff, lt_limit_iff]
  rfl

theorem trimmed_iff (n : math.naturals.Natural) : Trimmed n ↔ Natural.Wf n := by
  unfold Trimmed Natural.Wf NoZero
  cases h : n.limbs.val.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at h
    simp [h]
  | some x =>
    have hne : n.limbs.val ≠ [] := by
      intro hx; rw [hx] at h; simp at h
    have hx : n.limbs.val.getLast hne = x := by
      rw [List.getLast?_eq_getLast_of_ne_nil hne] at h
      exact Option.some.inj h
    simp only [ne_eq, Option.some.injEq, hne, not_false_eq_true, forall_true_left, hx]
    constructor
    · intro h1 h2; exact h1 (by scalar_tac)
    · intro h1 h2; rw [h2] at h1; simp at h1

theorem exact_iff (r : math.rationals.Rational) : Exact r ↔ Operand r := by
  constructor
  · intro h
    have hw : Rational.Wf r := by
      refine ⟨(trimmed_iff _).mp h.numerator, (trimmed_iff _).mp h.denominator, ?_, ?_, ?_⟩
      · rw [← natural_eq]; exact Nat.pos_of_ne_zero h.nonzero
      · rw [← natural_eq, ← natural_eq]; exact h.coprime
      · intro hn h0
        rw [← natural_eq] at h0
        rw [h.sign h0] at hn
        simp at hn
    refine ⟨hw, hw.fits_iff.mpr ?_⟩
    rw [← natural_eq, ← natural_eq, ← within_iff, ← within_iff]
    exact h.within
  · intro h
    refine ⟨(trimmed_iff _).mpr h.wf.numerator, (trimmed_iff _).mpr h.wf.denominator, ?_, ?_, ?_,
      ?_⟩
    · rw [natural_eq]; exact h.wf.pos.ne'
    · rw [natural_eq, natural_eq]; exact h.wf.coprime
    · intro h0
      rw [natural_eq] at h0
      by_contra hn
      exact h.wf.sign (by simpa using hn) h0
    · rw [natural_eq, natural_eq, within_iff, within_iff]; exact h.wf.fits_iff.mp h.fits

@[step]
theorem is_trimmed_natural_spec (n : math.naturals.Natural) :
    math.naturals.is_trimmed n ⦃ b => b = true ↔ Natural.Wf n ⦄ := by
  unfold math.naturals.is_trimmed
  step as ⟨e, he⟩
  split_ifs with h
  · have h0 : n.limbs.val = [] := by
      rw [he] at h
      simpa using h
    simp [Natural.Wf, NoZero, h0]
  · have h0 : n.limbs.val ≠ [] := by
      intro hx
      apply h
      rw [he]
      simp [hx]
    have hl : 0 < n.limbs.val.length := List.length_pos_iff.mpr h0
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    simp only [Natural.Wf, NoZero, h0, ne_eq, not_false_eq_true, forall_true_left]
    have hlast : n.limbs.val.getLast h0 = x := by
      rw [List.getLast_eq_getElem, hx]
      congr 1
      scalar_tac
    rw [hlast]
    constructor
    · intro hb
      have : x ≠ 0#u32 := by simpa using hb
      scalar_tac
    · intro hb
      have : x ≠ 0#u32 := by scalar_tac
      simpa using this

theorem is_lowest_spec (r : math.rationals.Rational) (hn : Natural.Wf r.numerator)
    (hd : Natural.Wf r.denominator) (hnl : Natural.value r.numerator < limit)
    (hdl : Natural.value r.denominator < limit) :
    math.rationals.is_lowest r ⦃ b => b = true ↔
      (r.negative = true → Natural.value r.numerator ≠ 0) ∧
      (Natural.value r.numerator).Coprime (Natural.value r.denominator) ⦄ := by
  unfold math.rationals.is_lowest
  have h1 := (Natural.lt_limit hn).mpr hnl
  have h2 := (Natural.lt_limit hd).mpr hdl
  have hg : (do
      let n ← math.naturals.gcd r.numerator r.denominator
      math.naturals.is_one n) ⦃ b => b = true ↔
        (Natural.value r.numerator).Coprime (Natural.value r.denominator) ⦄ := by
    have hgs := gcd_spec hn hd (by scalar_tac) (by scalar_tac)
    step with hgs as ⟨g, hgw, hgv⟩
    have ho := is_one_spec hgw
    step with ho as ⟨o, ho'⟩
    rw [ho', hgv]
  split_ifs with hneg
  · have hz := is_zero_spec hn
    step with hz as ⟨z, hz'⟩
    split_ifs with hzt
    · have := hz'.mp hzt
      simp [this, hneg]
    · have hne : Natural.value r.numerator ≠ 0 := fun h => hzt (hz'.mpr h)
      refine spec_mono hg fun b hb => ?_
      rw [hb]
      simp [hne]
  · refine spec_mono hg fun b hb => ?_
    rw [hb]
    simp [hneg]

@[step]
theorem is_exact_spec (r : math.rationals.Rational) :
    math.rationals.is_exact r ⦃ b => b = true ↔ Exact r ⦄ := by
  rw [exact_iff]
  unfold math.rationals.is_exact
  have ht : math.rationals.is_trimmed r ⦃ b => b = true ↔
      Natural.Wf r.numerator ∧ Natural.Wf r.denominator ⦄ := by
    unfold math.rationals.is_trimmed
    step as ⟨a, ha⟩
    split_ifs with h
    · step as ⟨b, hb⟩
      rw [hb]
      simp [ha.mp h]
    · have : ¬ Natural.Wf r.numerator := fun hx => h (ha.mpr hx)
      simp [this]
  step with ht as ⟨a, ha⟩
  split_ifs with h
  · obtain ⟨hn, hd⟩ := ha.mp h
    have hl : math.rationals.is_limited r ⦃ b => b = true ↔ Natural.value r.numerator < limit ∧
        Natural.value r.denominator < limit ∧ Natural.value r.denominator ≠ 0 ⦄ := by
      unfold math.rationals.is_limited
      have h1 := within_natural_spec hn
      have h2 := within_natural_spec hd
      have h3 := is_zero_spec hd
      step with h1 as ⟨x, hx⟩
      split_ifs with hx'
      · step with h2 as ⟨y, hy⟩
        split_ifs with hy'
        · step with h3 as ⟨z, hz⟩
          have h4 := hx.mp hx'
          have h5 := hy.mp hy'
          cases z with
          | true => simp [hz.mp rfl]
          | false =>
            have : Natural.value r.denominator ≠ 0 := fun h0 => by simpa using hz.mpr h0
            simp [h4, h5, this]
        · have : ¬ Natural.value r.denominator < limit := fun h0 => hy' (hy.mpr h0)
          simp [this]
      · have : ¬ Natural.value r.numerator < limit := fun h0 => hx' (hx.mpr h0)
        simp [this]
    step with hl as ⟨b, hb⟩
    split_ifs with hb'
    · obtain ⟨hnl, hdl, hd0⟩ := hb.mp hb'
      have hlow := is_lowest_spec r hn hd hnl hdl
      step with hlow as ⟨c, hc⟩
      rw [hc]
      constructor
      · rintro ⟨hs, hcop⟩
        have hw : Rational.Wf r := ⟨hn, hd, Nat.pos_of_ne_zero hd0, hcop, hs⟩
        exact ⟨hw, hw.fits_iff.mpr ⟨hnl, hdl⟩⟩
      · intro ho
        exact ⟨ho.wf.sign, ho.wf.coprime⟩
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro ho
      apply hb'
      rw [hb]
      have := ho.wf.fits_iff.mp ho.fits
      exact ⟨this.1, this.2, ho.wf.pos.ne'⟩
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro ho
    exact h (ha.mpr ⟨ho.wf.numerator, ho.wf.denominator⟩)

end Lemma.Proofs
