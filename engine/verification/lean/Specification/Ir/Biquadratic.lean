module
public import Specification.Ir.Quadratic

/-! Exact arithmetic in two square roots. The second coefficient carries
the mixed radical term. The radicands need not be independent. -/

@[expose] public section

namespace Lemma.Ir

namespace Biquadratic

variable {d e : ℚ}

noncomputable def value (x : Biquadratic d e) : ℝ :=
  x.constant.value + x.coefficient.value * Real.sqrt e

def pair (x : Quadratic d) (y : Quadratic e) (subtract : Bool) : Biquadratic d e :=
  let offset := Quadratic.rational (d := d) y.constant
  ⟨if subtract then x.sub offset else x.add offset,
   Quadratic.rational (if subtract then -y.coefficient else y.coefficient)⟩

def mul (x y : Biquadratic d e) : Biquadratic d e :=
  ⟨(x.constant.mul y.constant).add
      ((x.coefficient.mul y.coefficient).mul (Quadratic.rational e)),
   (x.constant.mul y.coefficient).add (x.coefficient.mul y.constant)⟩

def dropsSecond (x : Biquadratic d e) : Prop :=
  e = 0 ∨ (x.coefficient.constant = 0 ∧ x.coefficient.coefficient = 0)

end Biquadratic
end Lemma.Ir
