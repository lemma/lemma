module
public import Aeneas
public import Generated.LemmaCore
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Lemmas
public import Specification.Ir.Primitives
public import Specification.Ir.Representable

/-! The numbers of the Rust (`core/src/math`) as the numbers of the specification.

A `Natural` is limbs, least first, in base `2^32`; a `Rational` is a sign, a numerator and a
denominator. `Rational.toQ` is the rational number that a representation stands for, and
`Rational.Valid` says that it is the one the functions of `math::rationals` accept and give: in
lowest terms, with a denominator that is not zero, zero not negative, limbs without a zero at their
end, and within the limit of exact arithmetic. The representation of a number is then the only one
(`Proofs.Math.LinkExact`).

`δRust` is the working precision that the Rust decides: the approximate functions of
`core/src/math/approximate.rs` do not return `NotDecided`.

These definitions are kept in the namespace `Lemma.Proofs`, where the proofs of `core/src/math`
(`Proofs/Math`) had them, so that those proofs keep their names. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs

/-! ### Natural numbers -/

/-- The base of the limbs. -/
def base : ℕ := 4294967296

/-- The number of a list of limbs. -/
def nat : List U32 → ℕ
  | [] => 0
  | x :: l => x.val + base * nat l

/-- The natural number that limbs stand for. -/
def Natural.value (a : math.naturals.Natural) : ℕ := nat a.limbs.val

/-- No limb at the end is zero. -/
def NoZero (l : List U32) : Prop := ∀ h : l ≠ [], (l.getLast h).val ≠ 0

/-- Well formed: no limb at the end is zero. -/
def Natural.Wf (a : math.naturals.Natural) : Prop := NoZero a.limbs.val

/-! ### Rational numbers -/

/-- A number with a sign. -/
def signed (negative : Bool) (x : ℚ) : ℚ := if negative then -x else x

/-- The rational number that a representation stands for. -/
def Rational.value (a : math.rationals.Rational) : ℚ :=
  signed a.negative ((Natural.value a.numerator : ℚ) / Natural.value a.denominator)

/-- Well formed: in lowest terms, with a denominator that is not zero, and zero not negative. -/
structure Rational.Wf (a : math.rationals.Rational) : Prop where
  numerator : Natural.Wf a.numerator
  denominator : Natural.Wf a.denominator
  pos : 0 < Natural.value a.denominator
  coprime : Nat.Coprime (Natural.value a.numerator) (Natural.value a.denominator)
  sign : a.negative = true → Natural.value a.numerator ≠ 0

/-- Within the limit: the numerator and the denominator, in lowest terms, have
at most 32768 bits. -/
def InLimit (q : ℚ) : Prop := Nat.size q.num.natAbs ≤ 32768 ∧ Nat.size q.den ≤ 32768

/-- An operand: a well formed number within the limit. -/
structure Operand (a : math.rationals.Rational) : Prop where
  wf : Rational.Wf a
  fits : InLimit (Rational.value a)

/-- The rational number that a representation stands for. -/
def Rational.toQ (a : math.rationals.Rational) : ℚ := Rational.value a

/-- A representation that the functions of `math::rationals` accept and give: in lowest terms,
with a denominator that is not zero, zero not negative, limbs without a zero at their end, and
within the limit of exact arithmetic. -/
def Rational.Valid (a : math.rationals.Rational) : Prop := Operand a

/-! ### The working precision -/

/-- The Rust functions of the approximate functions of one operand. -/
def approximateUnary : Ir.Op →
    Option (math.rationals.Rational → Result math.approximate.Approximation)
  | .sqrt => some math.approximate.sqrt
  | .exp => some math.approximate.exp
  | .log => some math.approximate.log
  | .sin => some math.approximate.sin
  | .cos => some math.approximate.cos
  | .tan => some math.approximate.tan
  | .atan => some math.approximate.atan
  | .asin => some math.approximate.asin
  | .acos => some math.approximate.acos
  | _ => none

/-- What the working precision of the Rust decides: the Rust function on the
valid representations of the operands does not return `NotDecided`. Of an operation that is not an
approximate function, nothing is undecided. -/
def δRust : Ir.Precision := fun op x y =>
  match op with
  | .pow => ¬ ∃ a b, Rational.Valid a ∧ Rational.Valid b ∧ Rational.toQ a = x ∧
      Rational.toQ b = y ∧ math.approximate.power a b = ok .NotDecided
  | op => ∀ f, approximateUnary op = some f →
      ¬ ∃ a, Rational.Valid a ∧ Rational.toQ a = x ∧ f a = ok .NotDecided

end Lemma.Proofs
