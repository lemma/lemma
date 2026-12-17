module
public import Specification.Ir.Values
public import Mathlib.Analysis.Real.Sqrt

/-! Exact arithmetic in one square root. A common radicand is required by the
type of addition, subtraction and multiplication. A rational can be lifted into any such context. -/

@[expose] public section

namespace Lemma.Ir

namespace Quadratic

variable {d : ℚ}

def rational (a : ℚ) : Quadratic d := ⟨a, 0⟩

def root (d : ℚ) : Quadratic d := ⟨0, 1⟩

noncomputable def value (x : Quadratic d) : ℝ :=
  x.constant + x.coefficient * Real.sqrt d

def add (x y : Quadratic d) : Quadratic d :=
  ⟨x.constant + y.constant, x.coefficient + y.coefficient⟩

def sub (x y : Quadratic d) : Quadratic d :=
  ⟨x.constant - y.constant, x.coefficient - y.coefficient⟩

def mul (x y : Quadratic d) : Quadratic d :=
  ⟨x.constant * y.constant + x.coefficient * y.coefficient * d,
    x.constant * y.coefficient + x.coefficient * y.constant⟩

/-- Express a root in another basis after checking a rational square factor. -/
def rebase {e : ℚ} (x : Quadratic e) (d k : ℚ) : Option (Quadratic d) :=
  if e = k ^ 2 * d then some ⟨x.constant, x.coefficient * |k|⟩ else none

/-- The limit applies to the stored reduced coefficients. Intermediate
products need their own workspace, even if they cancel. -/
def within (x : Quadratic d) : Prop :=
  0 ≤ d ∧ Fits d ∧ Fits x.constant ∧ Fits x.coefficient

/-- Compare the two magnitudes only when their signs require it. -/
def nonnegative (x : Quadratic d) : Prop :=
  if 0 ≤ x.coefficient then
    0 ≤ x.constant ∨ x.constant ^ 2 ≤ x.coefficient ^ 2 * d
  else
    0 ≤ x.constant ∧ x.coefficient ^ 2 * d ≤ x.constant ^ 2

def le (x y : Quadratic d) : Prop := (y.sub x).nonnegative

/-- Isolate the radical on the right, then compare squared magnitudes in
the field on the left. The sign of the coefficient fixes the direction
even when the right radicand is zero. -/
def leAcross {e : ℚ} (x : Quadratic d) (y : Quadratic e) : Prop :=
  let u := x.sub (rational y.constant)
  let square := rational (d := d) (y.coefficient ^ 2 * e)
  if 0 ≤ y.coefficient then
    u.le (rational 0) ∨ (u.mul u).le square
  else
    u.le (rational 0) ∧ square.le (u.mul u)

def sameValue {e : ℚ} (x : Quadratic d) (y : Quadratic e) : Prop :=
  x.leAcross y ∧ y.leAcross x

/-- Key for a value known to be irrational. Absorbing the squared coefficient
identifies equivalent roots without factoring either radicand. Rational
results use the reduced fraction instead. -/
def irrationalKey (x : Quadratic d) : ℚ × Bool × ℚ :=
  (x.constant, decide (x.coefficient < 0), x.coefficient ^ 2 * d)

/-- A candidate preview is an integer in units of 10⁻²⁸. Test the complete
value against both rounding boundaries before displaying it. -/
def certifies (x : Quadratic d) (n : ℤ) : Prop :=
  (rational (((n : ℚ) - 1 / 2) / 10 ^ 28)).le x ∧
  ¬ (rational (((n : ℚ) + 1 / 2) / 10 ^ 28)).le x

open Classical in
/-- A negative radicand fails before any algebraic cancellation can occur. -/
noncomputable def checked (x : Quadratic d) : Except Cause (Quadratic d) :=
  if d < 0 then .error .outsideDomain
  else if x.within then .ok x
  else .error .beyondExact

/-- Two separate root evaluations, the intermediate offset, and the final product
all have to succeed. -/
noncomputable def reconstruction (d offset : ℚ) : Except Cause (Quadratic d) := do
  let a ← (root d).checked
  let x ← (a.add (rational offset)).checked
  let y ← (root d).checked
  let difference ← (x.sub (rational offset)).checked
  (difference.mul y).checked

end Quadratic
end Lemma.Ir
