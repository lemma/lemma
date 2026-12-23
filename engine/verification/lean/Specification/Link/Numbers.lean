module
public import Aeneas
public import Generated.Funs
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Lemmas
public import Specification.Ir.Primitives
public import Specification.Ir.Representable

/-! The numbers of the Rust (`engine/src/core/math`) as the numbers of the specification.

A `Natural` is limbs, least first, in base `2^32`. A `Rational` is in the small form, a numerator
and a denominator of type `i128`, when its numerator and its denominator in lowest terms are below
`2^127` in magnitude, and otherwise in the large form, `Parts`: a sign, a numerator and a
denominator of type `Natural`. `Rational.toQ` is the rational number that a representation stands
for, and `Rational.Valid` says that it is the one the functions of `math::rationals` accept and
give: in lowest terms, with a denominator above zero, zero not negative, limbs without a zero at
their end, in the small form exactly when it fits it, and within the limit of exact arithmetic. The
representation of a number is then the only one (`Proofs.Math.LinkExact`).

`δRust` is the working precision that the Rust decides: the approximate functions of
`engine/src/core/math/approximate.rs` do not return `NotDecided`.

These definitions are kept in the namespace `Lemma.Proofs`, where the proofs of `engine/src/core/math`
(`Proofs/Math`) had them, so that those proofs keep their names. -/

@[expose] public section

/-! ## The room of the machine

The parts of the indices that the Rust leaves free, each once. The checks are in
`core/eval/storage.rs`. -/

/-- What a run holds before a step is within this (`storage::room`, `storage::keys_room`): the step
adds less than the rest, so no index of it overflows. -/
notation "heapRoom" => Aeneas.Std.Usize.max / 8

/-- The items that one step goes through are within this (`storage::step_room`): the step adds several
cells for each. -/
notation "stepRoom" => Aeneas.Std.Usize.max / 64

/-- The measures of a program are within this (`storage::measures_room`): the exponents of a
dimension have up to 63 bits for each measure, with two dimensions in one vector. -/
notation "measuresRoom" => Aeneas.Std.Usize.max / 128

/-- The places that one step reads on the paths of a supplied value are within this: the two counts
that `paths::reads_room` checks with `storage::step_room`, together. -/
notation "pathsRoom" => Aeneas.Std.Usize.max / 16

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

/-- The bound of the small form: its numerator and its denominator are below `2^127` in
magnitude. -/
def smallBound : ℕ := 2 ^ 127

/-- The rational number that parts stand for. -/
def Parts.value (a : math.rationals.Parts) : ℚ :=
  signed a.negative ((Natural.value a.numerator : ℚ) / Natural.value a.denominator)

/-- The rational number that a number in the small form stands for. -/
def Small.value (a : math.rationals.Small) : ℚ := (a.numerator.val : ℚ) / a.denominator.val

/-- The rational number that a representation stands for. -/
def Rational.value : math.rationals.Rational → ℚ
  | .Small a => Small.value a
  | .Large a => Parts.value a

/-- Parts are well formed: in lowest terms, with a denominator that is not zero, zero not
negative, and limbs without a zero at their end. -/
structure Parts.Wf (a : math.rationals.Parts) : Prop where
  numerator : Natural.Wf a.numerator
  denominator : Natural.Wf a.denominator
  pos : 0 < Natural.value a.denominator
  coprime : Nat.Coprime (Natural.value a.numerator) (Natural.value a.denominator)
  sign : a.negative = true → Natural.value a.numerator ≠ 0

/-- A number in the small form is well formed: in lowest terms, with a denominator above zero, and
a numerator and a denominator below `2^127` in magnitude. -/
structure Small.Wf (a : math.rationals.Small) : Prop where
  pos : 0 < a.denominator.val
  numerator : a.numerator.val.natAbs < smallBound
  denominator : a.denominator.val.natAbs < smallBound
  coprime : Nat.Coprime a.numerator.val.natAbs a.denominator.val.natAbs

/-- Well formed: in the small form when the numerator and the denominator in lowest terms are below
`2^127` in magnitude, and otherwise in the large form, as parts that are well formed. -/
def Rational.Wf : math.rationals.Rational → Prop
  | .Small a => Small.Wf a
  | .Large a => Parts.Wf a ∧
      ¬ (Natural.value a.numerator < smallBound ∧ Natural.value a.denominator < smallBound)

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
with a denominator above zero, zero not negative, limbs without a zero at their end, in the small
form exactly when it fits it, and within the limit of exact arithmetic. -/
def Rational.Valid (a : math.rationals.Rational) : Prop := Operand a

/-! ### The working precision -/

/-- Precision observes the checked computation with all its requests granted. -/
abbrev ArithmeticRun (α : Type) := ∀ {M : Type}, plan.premises.TableBuffer M U32 → M →
  Result (core.result.Result α eval.storage.Stop × M)

namespace Approximate

def granted {α : Type} (run : ArithmeticRun α) : Result α := do
  let (r, _) ← run (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) ()
  plan.types.copied r

def sqrt (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_sqrt slot s a)

def exp (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_exp slot s a)

def log (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_log slot s a)

def sin (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_sin slot s a)

def cos (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_cos slot s a)

def tan (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_tan slot s a)

def asin (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_asin slot s a)

def acos (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_acos slot s a)

def atan (a : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_atan slot s a)

def power (a b : math.rationals.Rational) : Result math.approximate.Approximation :=
  granted (fun slot s => math.approximate.try_power slot s a b)

end Approximate

/-- The Rust functions of the approximate functions of one operand. -/
def approximateUnary : Ir.Op →
    Option (math.rationals.Rational → Result math.approximate.Approximation)
  | .sqrt => some Approximate.sqrt
  | .exp => some Approximate.exp
  | .log => some Approximate.log
  | .sin => some Approximate.sin
  | .cos => some Approximate.cos
  | .tan => some Approximate.tan
  | .atan => some Approximate.atan
  | .asin => some Approximate.asin
  | .acos => some Approximate.acos
  | _ => none

/-- What the working precision of the Rust decides: the Rust function on the
valid representations of the operands does not return `NotDecided`. Of an operation that is not an
approximate function, nothing is undecided. -/
def δRust : Ir.Precision := fun op x y =>
  match op with
  | .pow => ¬ ∃ a b, Rational.Valid a ∧ Rational.Valid b ∧ Rational.toQ a = x ∧
      Rational.toQ b = y ∧ Approximate.power a b = ok .NotDecided
  | op => ∀ f, approximateUnary op = some f →
      ¬ ∃ a, Rational.Valid a ∧ Rational.toQ a = x ∧ f a = ok .NotDecided

end Lemma.Proofs
