module
public import Specification.Ir.Quadratic

@[expose] public section

namespace Lemma.Ir.Quadratic

variable {d : ℚ}

def coefficientsFit (a : Quadratic d) : Prop := Fits a.constant ∧ Fits a.coefficient

def signFits (a : Quadratic d) : Prop :=
  (a.constant < 0 ↔ a.coefficient < 0) ∨
    (Fits (a.constant ^ 2) ∧ Fits (a.coefficient ^ 2) ∧ Fits (a.coefficient ^ 2 * d))

def thresholdFits (a : Quadratic d) (q : ℚ) : Prop :=
  (a.sub (rational q)).coefficientsFit ∧ (a.sub (rational q)).signFits

def scaled (a : Quadratic d) (step : ℚ) : Quadratic d :=
  ⟨a.constant / step, a.coefficient / step⟩

noncomputable def termFloor (a : Quadratic d) : ℚ :=
  ⌊|(a.coefficient : ℝ) * √(d : ℝ)|⌋

noncomputable def lower (a : Quadratic d) : ℚ :=
  if a.coefficient < 0 then ⌊a.constant⌋ - a.termFloor - 1 else ⌊a.constant⌋ + a.termFloor

noncomputable def increment (a : Quadratic d) (op : Op) (n : ℚ) : Prop :=
  op = .ceil ∨ (op = .round ∧ (n : ℝ) + 1 / 2 ≤ a.value)

open Classical in
noncomputable def multiple (a : Quadratic d) (op : Op) (n : ℚ) : ℚ :=
  if a.increment op n then n + 1 else n

def finishFits (a : Quadratic d) (op : Op) (n step : ℚ) : Prop :=
  (op = .round → Fits (n + 1/2) ∧ a.thresholdFits (n + 1/2)) ∧
  (a.increment op n → Fits (n + 1)) ∧ Fits (a.multiple op n * step)

/-- The floor is determined by one exact threshold test. The negative term
uses a subtraction before the lower endpoint is shifted down by one. -/
def roundFits (a : Quadratic d) (op : Op) (step : ℚ) : Prop :=
  a.coefficientsFit ∧
  (a.coefficient < 0 → Fits (⌊a.constant⌋ - a.termFloor)) ∧
  Fits a.lower ∧ Fits (a.lower + 1) ∧ a.thresholdFits (a.lower + 1) ∧
  a.finishFits op ⌊a.value⌋ step

end Lemma.Ir.Quadratic
