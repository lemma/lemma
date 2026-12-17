module
public import Specification.Ir.RadicalRound
public import Specification.Ir.Biquadratic
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

namespace Lemma.Ir

namespace Quadratic

variable {d e : ℚ}

def conjugate (x : Quadratic d) : Quadratic d := ⟨x.constant, -x.coefficient⟩

def norm (x : Quadratic d) : ℚ := (x.mul x.conjugate).constant

def quotient (x y : Quadratic d) : Quadratic d :=
  let n := x.mul y.conjugate
  ⟨n.constant / y.norm, n.coefficient / y.norm⟩

def productFits (a b : Quadratic d) : Prop :=
  (Fits (a.constant * b.constant) ∧
    (Fits (a.coefficient * b.coefficient) ∧ Fits (a.coefficient * b.coefficient * d)) ∧
    Fits (a.mul b).constant) ∧
  (Fits (a.constant * b.coefficient) ∧ Fits (a.coefficient * b.constant) ∧
    Fits (a.mul b).coefficient)

def conjugateFits (a b : Quadratic d) : Prop :=
  productFits b b.conjugate ∧ b.norm ≠ 0 ∧ productFits a b.conjugate ∧ coefficientsFit (a.quotient b)

/-- Cancel proportional operands only when the divisor itself is nonzero.
A nonzero divisor can have a zero conjugate when the root is rational. -/
def cancels (a b : Quadratic d) : Prop :=
  b.coefficient ≠ 0 ∧ Fits (a.coefficient / b.coefficient) ∧
  a.coefficient / b.coefficient * b.constant = a.constant ∧
  b.value ≠ 0

open Classical in
noncomputable def divisionResult (a b : Quadratic d) : Quadratic d :=
  if a.cancels b then rational (a.coefficient / b.coefficient) else a.quotient b

def divisionFits (a b : Quadratic d) : Prop :=
  a.cancels b ∨ a.conjugateFits b

def rebaseFits (a : Quadratic d) (e : ℚ) : Prop :=
  d = e ∨ a.coefficient = 0 ∨ d = 0 ∨
    (e ≠ 0 ∧ Fits (d / e) ∧ ∃ k : ℚ, (k : ℝ) = √((d / e : ℚ) : ℝ) ∧
      Fits (a.coefficient * k))

open Classical in
/-- Preserve the constant term when changing the basis of the radical term. -/
noncomputable def inBasis (x : Quadratic e) (d : ℚ) : Option (Quadratic d) :=
  if e = d then some ⟨x.constant, x.coefficient⟩
  else if x.coefficient = 0 ∨ e = 0 then some (rational x.constant)
  else if h : d ≠ 0 ∧ Fits (e / d) ∧ ∃ k : ℚ, (k : ℝ) = √((e / d : ℚ) : ℝ) ∧
      Fits (x.coefficient * k) then some ⟨x.constant, x.coefficient * h.2.2.choose⟩
  else none

open Classical in
noncomputable def combine (op : Op) (a b : Quadratic d) : Option Radical :=
  match op with
  | .add => if (a.add b).coefficientsFit then some (.single d (a.add b)) else none
  | .sub => if (a.sub b).coefficientsFit then some (.single d (a.sub b)) else none
  | .mul => if a.productFits b then some (.single d (a.mul b)) else none
  | .div => if a.divisionFits b then some (.single d (a.divisionResult b)) else none
  | _ => none

open Classical in
noncomputable def arithmetic (op : Op) (a : Quadratic d) (b : Quadratic e) : Option Radical :=
  match b.inBasis d with
  | some y => combine op a y
  | none =>
    if op = .add ∨ op = .sub then
      let z := Biquadratic.pair a b (decide (op = .sub))
      if z.constant.coefficientsFit then some (.pair d e z) else none
    else none

end Quadratic

namespace Biquadratic

variable {d e : ℚ}

def productFits (a b : Biquadratic d e) : Prop :=
  (Quadratic.productFits a.constant b.constant ∧
    (Quadratic.productFits a.coefficient b.coefficient ∧
      Quadratic.productFits (a.coefficient.mul b.coefficient) (Quadratic.rational e)) ∧
    Quadratic.coefficientsFit (a.mul b).constant) ∧
  (Quadratic.productFits a.constant b.coefficient ∧
    Quadratic.productFits a.coefficient b.constant ∧ Quadratic.coefficientsFit (a.mul b).coefficient)

open Classical in
noncomputable def product {r s : ℚ} (a : Biquadratic d e) (b : Biquadratic r s) : Option Radical :=
  if h : r = d ∧ s = e then
    let y : Biquadratic d e := h.1 ▸ h.2 ▸ b
    if a.productFits y then some (.pair d e (a.mul y)) else none
  else none

end Biquadratic

end Lemma.Ir
