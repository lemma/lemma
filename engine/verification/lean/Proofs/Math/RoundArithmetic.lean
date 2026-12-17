module
public import Proofs.Math.RoundFinish

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.quadratic
open Lemma.Ir.Quadratic (roundFits lower scaled thresholdFits)

namespace Lemma.Link.Quadratic

variable {d : ℚ} {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
  {lo unit step : R}

private theorem choose_floor {out : ℚ} {p : Prop} (hx : Rep x a)
    (vl : Rational.Valid lo) (vu : Rational.Valid unit) (eu : Rational.toQ unit = 1)
    (hb : (if (Rational.toQ lo : ℝ) + 1 ≤ a.value then Rational.toQ lo + 1 else Rational.toQ lo) =
      (⌊a.value⌋ : ℚ))
    (f : R → Result (Option R))
    (hf : ∀ n, Rational.Valid n → Rational.toQ n = ⌊a.value⌋ → Rounded (f n) out p) :
    Rounded (do
      let e ← math.rationals.add lo unit
      let v ← rational_value e
      match v with
      | none => ok none
      | some next =>
        let q ← rational next x
        let o ← less_or_equal q x
        match o with
        | none => ok none
        | some b =>
          let n ← if b then ok next else ok lo
          f n) out (Ir.Fits (Rational.toQ lo + 1) ∧ a.thresholdFits (Rational.toQ lo + 1) ∧ p) := by
  obtain ⟨e,he,h⟩ := rationals_add_ok vl vu
  rw [eu] at h
  rw [he,bind_ok]
  refine checked_step h _ ?_
  intro next vn en
  rw [← en]
  refine threshold_step vn hx _ ?_
  intro b h
  rw [en] at h
  push_cast at h
  cases b
  · simp only [Bool.false_eq_true,false_iff] at h
    rw [ite_eq_right h] at hb
    simp only [Bool.false_eq_true,ite_false,bind_ok]
    exact hf _ vl hb
  · simp only [true_iff] at h
    rw [ite_eq_left h] at hb
    simp only [ite_true,bind_ok]
    exact hf _ vn (en.trans hb)

theorem rounded_spec (mode : math.rationals.Rounding) (hx : Rep x a)
    (vs : Rational.Valid step) (pos : 0 < Rational.toQ step) :
    let b := a.scaled (Rational.toQ step)
    Rounded (rounded x step mode)
      (b.multiple (roundingOp mode) ⌊b.value⌋ * Rational.toQ step)
      (b.roundFits (roundingOp mode) (Rational.toQ step)) := by
  classical
  intro b
  have scaledCall := divide_coefficients hx vs pos
  obtain ⟨c,hc,-⟩ := rationals_divide_ok hx.c vs pos.ne'
  obtain ⟨k,hk,-⟩ := rationals_divide_ok hx.k vs pos.ne'
  simp only [hc,hk,bind_ok] at scaledCall
  simp only [rounded,rational_clone_eq,bind_ok,hc,hk,copy_ok]
  by_cases room : b.coefficientsFit
  case neg =>
    simp only [scaledCall.2 room,bind_ok,roundFits,room,false_and,Rounded,not_false_eq_true,
      implies_true, true_and, false_implies]
  obtain ⟨z,hz,vz⟩ := scaledCall.1 room
  change Rep z b at vz
  obtain ⟨u,hu,vu,eu⟩ := rationals_one_ok
  obtain ⟨i,j,hi,hj,vi,ei,vj,ej,hb⟩ := floor_bracket vz
  obtain ⟨neg,hn,en⟩ := rationals_is_negative_ok vz.k.wf
  rw [vz.k_eq] at en
  simp only [hz,bind_ok,hu,hi,hj,hn,roundFits,room,true_and,lower,← ei,← ej,← en] at hb ⊢
  cases neg
  · obtain ⟨e,he,ve⟩ := wide_sum vi vj false
    simp only [math.rationals.add,he,bind_ok,Bool.false_eq_true,ite_false,false_implies,true_and] at hb ve ⊢
    refine checked_step ve _ ?_
    intro lo vl el
    rw [← el] at hb ⊢
    refine choose_floor vz vl vu eu hb _ ?_
    intro n vn eq
    rw [← eq]
    exact finish_round mode vz vn vu eu vs
  · obtain ⟨e,he,ve⟩ := wide_sum vi vj true
    simp only [math.rationals.subtract,he,bind_ok,ite_true,true_implies] at hb ve ⊢
    refine checked_step ve _ ?_
    intro t vt et
    obtain ⟨f,hf,vf⟩ := rationals_subtract_ok vt vu
    rw [eu,et] at vf
    rw [math.rationals.subtract] at hf
    rw [hf,bind_ok]
    refine checked_step vf _ ?_
    intro lo vl el
    rw [← el] at hb ⊢
    refine choose_floor vz vl vu eu hb _ ?_
    intro n vn eq
    rw [← eq]
    exact finish_round mode vz vn vu eu vs

end Lemma.Link.Quadratic

namespace Lemma.Ir.Quadratic

/-- An admitted reduction rounds the real value in units of the given step.
For irrational inputs neither an integer nor a half-step tie is possible. -/
theorem round_value {d step : ℚ} {a : Quadratic d} (ha : Irrational a.value)
    (hs : 0 < step) :
    let b := a.scaled step
    let x := a.value / (step : ℝ)
    b.multiple .floor ⌊b.value⌋ = (⌊x⌋ : ℚ) ∧
    b.multiple .ceil ⌊b.value⌋ = (⌈x⌉ : ℚ) ∧
    b.multiple .round ⌊b.value⌋ =
      ((if 0 ≤ x then ⌊x + 1 / 2⌋ else ⌈x - 1 / 2⌉ : ℤ) : ℚ) := by
  intro b x
  have eq : b.value = x := by
    unfold b scaled x value
    push_cast
    ring
  obtain ⟨up,near⟩ := rounding_choices (ha.div_ratCast hs.ne')
  change ⌊x⌋ + 1 = ⌈x⌉ at up
  change (if (⌊x⌋ : ℝ) + 1 / 2 ≤ x then ⌊x⌋ + 1 else ⌊x⌋) = _ at near
  simp only [multiple,increment,eq]
  rw [← up,← near]
  simp only [reduceCtorEq, false_and, false_or, true_and, true_or, ite_true, ite_false,
    Rat.cast_intCast, Int.cast_ite, Int.cast_add, Int.cast_one]

end Lemma.Ir.Quadratic
