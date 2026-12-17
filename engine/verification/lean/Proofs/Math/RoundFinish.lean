module
public import Proofs.Math.RoundReduction

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.quadratic
open Lemma.Ir.Quadratic (increment multiple finishFits thresholdFits)

namespace Lemma.Link.Quadratic

def roundingOp : math.rationals.Rounding → Ir.Op
  | .Down => .floor
  | .Up => .ceil
  | .Nearest => .round

variable {d : ℚ} {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
  {n unit step : R}

theorem finish_round (mode : math.rationals.Rounding) (hx : Rep x a)
    (vn : Rational.Valid n) (vu : Rational.Valid unit) (eu : Rational.toQ unit = 1)
    (vs : Rational.Valid step) :
    Rounded (do
      match mode with
      | .Down =>
        let e ← math.rationals.multiply n step
        rational_value e
      | .Up =>
        let e ← math.rationals.add n unit
        let v ← rational_value e
        match v with
        | none => ok none
        | some z =>
          let e' ← math.rationals.multiply z step
          rational_value e'
      | .Nearest =>
        let two ← math.rationals.from_i64 2#i64
        let e ← math.rationals.divide unit two
        let v ← rational_value e
        match v with
        | none => ok none
        | some half =>
          let m ← math.rationals.add n half
          let w ← rational_value m
          match w with
          | none => ok none
          | some mid =>
            let z ← rational mid x
            let o ← less_or_equal z x
            match o with
            | none => ok none
            | some up =>
              if up then
                let t ← math.rationals.add n unit
                let u ← rational_value t
                match u with
                | none => ok none
                | some i =>
                  let y ← math.rationals.multiply i step
                  rational_value y
              else
                let y ← math.rationals.multiply n step
                rational_value y)
        (a.multiple (roundingOp mode) (Rational.toQ n) * Rational.toQ step)
        (a.finishFits (roundingOp mode) (Rational.toQ n) (Rational.toQ step)) := by
  classical
  cases mode with
  | Down =>
    simpa [roundingOp,finishFits,multiple,increment] using finish_product vn vs
  | Up =>
    simp [roundingOp,finishFits,multiple,increment]; exact increment_product vn vu eu vs
  | Nearest =>
    obtain ⟨two,ht,vt,et⟩ := rationals_from_i64_ok 2#i64
    have e2 : Rational.toQ two = 2 := by rw [et]; norm_num
    obtain ⟨e,he,h⟩ := rationals_divide_ok vu vt (by rw [e2]; norm_num)
    rw [eu,e2] at h
    have fit : Ir.Fits (1 / 2) := by unfold Ir.Fits; decide +kernel
    cases e with
    | TooLarge => exact (h fit).elim
    | Value half =>
      obtain ⟨vh,eh,-⟩ := h
      obtain ⟨m,hm,vm⟩ := rationals_add_ok vn vh
      rw [eh] at vm
      simp only [ht,bind_ok,he,rational_value,hm,roundingOp,finishFits,true_implies,
        and_assoc]
      refine checked_step vm _ ?_
      intro mid v eq
      rw [← eq]
      refine threshold_step v hx _ ?_
      intro up hup
      rw [eq] at hup
      push_cast at hup
      simp only [one_div] at hup
      cases up
      · simp only [Bool.false_eq_true, false_iff] at hup
        simp [increment,multiple,hup]; exact finish_product vn vs
      · simp only [true_iff] at hup
        simp [increment,multiple,hup]; exact increment_product vn vu eu vs

end Lemma.Link.Quadratic
