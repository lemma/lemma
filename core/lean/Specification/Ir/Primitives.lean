module
public import Specification.Ir.Values
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The primitives on values (`CORE.md` 8): the operator table, the approximate functions, and the
arithmetic on dates and times. A primitive reads the operand values (3.1): an amount of a dimension
as a number, an amount of the ratio as a ratio. What it gives is a value or a cause. It knows no
place: the rule that applies it adds one (7.3). -/

@[expose] public section

namespace Lemma.Ir

/-! ## Limits (8.2) -/

/-- The most bits of a numerator or a denominator. -/
def bits : Nat := 32768

/-- A rational within the limit of exact arithmetic. -/
def Fits (q : ℚ) : Prop := q.num.natAbs < 2 ^ bits ∧ q.den < 2 ^ bits

/-- The microseconds of a day, and of a second. -/
def dayMicros : Int := 86400000000
def secondMicros : Int := 1000000

/-- The days of the years 0001 to 9999: the dates are those up to, and not including, the day
after them (3.4). -/
def days : Int := 3652059

/-- A date that is representable (3.4). -/
def Date.Valid (n : Int) : Prop := 0 ≤ n ∧ n < days * dayMicros

/-- A time whose standing is within the limits of 3.4. -/
def Time.Valid (n : Int) : Prop := -dayMicros < n ∧ n < 2 * dayMicros

/-! ## What a primitive reads (3.1) -/

/-- A scalar that a primitive reads: the operand value of a value. -/
inductive Sc where
  | bool (b : Bool)
  | num (q : ℚ)
  | ratio (q : ℚ)
  | text (points : List Nat)
  | date (n : Int)
  | time (n : Int)

/-- What a primitive reads of a value, with the dimension of an amount (zero for the rest). -/
def view : Value → Option (Sc × Dimension)
  | .bool b => some (.bool b, 0)
  | .num q => some (.num q, 0)
  | .amt q .ratio => some (.ratio q, 0)
  | .amt q (.dimension d) => some (.num q, d)
  | .text s => some (.text s, 0)
  | .date n => some (.date n, 0)
  | .time n => some (.time n, 0)
  | _ => none

/-- A scalar and a dimension as a value: a number of no dimension is a number. -/
noncomputable def make : Sc → Dimension → Value
  | .bool b, _ => .bool b
  | .num q, d => if d = 0 then .num q else .amt q (.dimension d)
  | .ratio q, _ => .amt q .ratio
  | .text s, _ => .text s
  | .date n, _ => .date n
  | .time n, _ => .time n

/-- The result of a primitive: a value, or the cause that there is none. -/
abbrev Res := Except Cause Value

open Classical in
/-- A number or a ratio within the limit, or the veto beyond it (8.2). -/
noncomputable def exact (k : ℚ → Sc) (d : Dimension) (q : ℚ) : Res :=
  if Fits q then .ok (make (k q) d) else .error .beyondExact

/-- A truth value. -/
def holds (b : Prop) [Decidable b] : Res := .ok (.bool (decide b))

/-- The nearest integer, an exact half away from zero. -/
def nearest (q : ℚ) : Int := if 0 ≤ q then ⌊q + 1 / 2⌋ else ⌈q - 1 / 2⌉

open Classical in
/-- A whole multiple of a step, or the veto of a step that is not greater than zero (8.2). -/
noncomputable def stepped (k : ℚ → Sc) (d : Dimension) (round : ℚ → Int) (q step : ℚ) : Res :=
  if 0 < step then exact k d (round (q / step) * step) else .error .stepNotPositive

open Classical in
/-- A quotient, or the veto of a zero divisor (8.2). -/
noncomputable def divided (k : ℚ → Sc) (d : Dimension) (q divisor : ℚ) : Res :=
  if divisor = 0 then .error .divisionByZero else exact k d q

/-! ## Approximate functions (8.3) -/

/-- What the working precision decides (8.3): of which functions, with which operands, the digits of
a result that is not rational. -/
abbrev Precision := Op → ℚ → ℚ → Prop

/-- The real power (8.3): for a base below zero the real root, `(-1)^p * |x|^y` with `p` the
numerator of the exponent in lowest terms. -/
noncomputable def realPower (x y : ℚ) : ℝ :=
  if x < 0 then (-1) ^ y.num * |(x : ℝ)| ^ (y : ℝ) else (x : ℝ) ^ (y : ℝ)

/-- The real value of a function. One of one operand has no second. -/
noncomputable def realOf : Op → ℚ → ℚ → ℝ
  | .sqrt, x, _ => √(x : ℝ)
  | .sin, x, _ => Real.sin x
  | .cos, x, _ => Real.cos x
  | .tan, x, _ => Real.tan x
  | .asin, x, _ => Real.arcsin x
  | .acos, x, _ => Real.arccos x
  | .atan, x, _ => Real.arctan x
  | .log, x, _ => Real.log x
  | .exp, x, _ => Real.exp x
  | _, x, y => realPower x y

/-- The operands of a function that are in its domain. -/
def InDomain : Op → ℚ → ℚ → Prop
  | .sqrt, x, _ => 0 ≤ x
  | .asin, x, _ | .acos, x, _ => -1 ≤ x ∧ x ≤ 1
  | .log, x, _ => 0 < x
  | .pow, x, y => ¬ (x < 0 ∧ Even y.den)
  | _, _, _ => True

/-- The multiple of `10^-28` nearest to a real number. -/
noncomputable def rounded (f : ℝ) : ℚ := (round (f * 10 ^ 28) : ℚ) / 10 ^ 28

open Classical in
/-- An approximate function: its exact value when that is rational, and otherwise the multiple of
`10^-28` nearest to it, where the working precision decides it (8.3). -/
noncomputable def approximate (δ : Precision) (k : ℚ → Sc) (op : Op) (x y : ℚ) : Res :=
  if op = .pow ∧ x = 0 ∧ y < 0 then .error .divisionByZero
  else if InDomain op x y then
    if h : ∃ q : ℚ, (q : ℝ) = realOf op x y then exact k 0 h.choose
    else if δ op x y then exact k 0 (rounded (realOf op x y))
    else .error .precisionNotEnough
  else .error .outsideDomain

/-- Nothing but a real number within `10^-100` of the middle of two multiples of `10^-28`, in such
multiples, or a tangent where the cosine is below `10^-76`, is not decided. -/
def Faithful (δ : Precision) : Prop := ∀ op x y, InDomain op x y →
  (¬ ∃ m : ℤ, |realOf op x y * 10 ^ 28 - (m + 1 / 2)| < 1 / 10 ^ 100) →
  (op = .tan → 1 / 10 ^ 76 ≤ |Real.cos x|) → δ op x y

/-! ## Dates and times (8.4) -/

open Classical in
/-- A whole number of microseconds that a number of seconds is, if it is one. -/
noncomputable def toMicros (q : ℚ) : Option Int :=
  if h : ∃ m : Int, (m : ℚ) = q * 1000000 then some h.choose else none

open Classical in
/-- A date moved by seconds (8.4). -/
noncomputable def shiftDate (n : Int) (q : ℚ) : Res :=
  match toMicros q with
  | none => .error .notMicroseconds
  | some m => if Date.Valid (n + m) then .ok (.date (n + m)) else .error .dateOutOfRange

open Classical in
/-- A time moved by seconds (8.4). -/
noncomputable def shiftTime (n : Int) (q : ℚ) : Res :=
  match toMicros q with
  | none => .error .notMicroseconds
  | some m => if Time.Valid (n + m) then .ok (.time (n + m)) else .error .timeOutOfRange

/-- The seconds from `b` to `a`: an amount of the duration. -/
noncomputable def seconds (a b : Int) : Value :=
  .amt (((a - b : Int) : ℚ) / 1000000) (.dimension durationDimension)

/-! ## The operator table (8.2, 8.4) -/

open Classical in
/-- A number to a power that is a number: for a plain number the approximate power of 8.3, which is
exact for a whole exponent, and for an amount a whole exponent that multiplies the dimension (6.3). -/
noncomputable def powered (δ : Precision) (a : ℚ) (d : Dimension) (n : ℚ) : Option Res :=
  if d = 0 then some (approximate δ .num .pow a n)
  else if h : ∃ m : Int, (m : ℚ) = n then
    if a = 0 ∧ h.choose < 0 then some (.error .divisionByZero)
    else some (exact .num (h.choose • d) (a ^ h.choose))
  else none

open Classical in
/-- A primitive applied to values: none where it has no meaning, which an accepted program and
request never reach (theorem 1). -/
noncomputable def Op.apply (δ : Precision) (op : Op) (vs : List Value) : Option Res :=
  match op, vs.mapM view with
  -- add and sub on amounts of one kind
  | .add, some [(.num a, d), (.num b, e)] =>
    if d = e then some (exact .num d (a + b)) else
    -- a date or a time and an amount of the duration is not here: see below
    none
  | .add, some [(.ratio a, _), (.ratio b, _)] => some (exact .ratio 0 (a + b))
  | .sub, some [(.num a, d), (.num b, e)] =>
    if d = e then some (exact .num d (a - b)) else none
  | .sub, some [(.ratio a, _), (.ratio b, _)] => some (exact .ratio 0 (a - b))
  | .add, some [(.date n, _), (.num q, d)] =>
    if d = durationDimension then some (shiftDate n q) else none
  | .sub, some [(.date n, _), (.num q, d)] =>
    if d = durationDimension then some (shiftDate n (-q)) else none
  | .sub, some [(.date a, _), (.date b, _)] => some (.ok (seconds a b))
  | .add, some [(.time n, _), (.num q, d)] =>
    if d = durationDimension then some (shiftTime n q) else none
  | .sub, some [(.time n, _), (.num q, d)] =>
    if d = durationDimension then some (shiftTime n (-q)) else none
  | .sub, some [(.time a, _), (.time b, _)] => some (.ok (seconds a b))
  | .mod, some [(.num a, _), (.num b, _)] => some (divided .num 0 (a - b * ⌊a / b⌋) b)
  -- the product keeps the kind that is not a ratio, and the dimensions add
  | .mul, some [(.num a, d), (.num b, e)] => some (exact .num (d + e) (a * b))
  | .mul, some [(.num a, d), (.ratio b, _)] => some (exact .num d (a * b))
  | .mul, some [(.ratio a, _), (.num b, d)] => some (exact .num d (a * b))
  | .mul, some [(.ratio a, _), (.ratio b, _)] => some (exact .ratio 0 (a * b))
  | .div, some [(.num a, d), (.num b, e)] => some (divided .num (d - e) (a / b) b)
  | .div, some [(.num a, d), (.ratio b, _)] => some (divided .num d (a / b) b)
  | .div, some [(.ratio a, _), (.num b, d)] =>
    if d = 0 then some (divided .ratio 0 (a / b) b) else none
  | .div, some [(.ratio a, _), (.ratio b, _)] => some (divided .ratio 0 (a / b) b)
  | .abs, some [(.num a, d)] => some (.ok (make (.num |a|) d))
  | .abs, some [(.ratio a, _)] => some (.ok (make (.ratio |a|) 0))
  | .round, some [(.num a, d)] => some (stepped .num d nearest a 1)
  | .floor, some [(.num a, d)] => some (stepped .num d Int.floor a 1)
  | .ceil, some [(.num a, d)] => some (stepped .num d Int.ceil a 1)
  | .round, some [(.ratio a, _)] => some (stepped .ratio 0 nearest a 1)
  | .floor, some [(.ratio a, _)] => some (stepped .ratio 0 Int.floor a 1)
  | .ceil, some [(.ratio a, _)] => some (stepped .ratio 0 Int.ceil a 1)
  | .round, some [(.num a, d), (.num s, e)] =>
    if d = e then some (stepped .num d nearest a s) else none
  | .floor, some [(.num a, d), (.num s, e)] =>
    if d = e then some (stepped .num d Int.floor a s) else none
  | .ceil, some [(.num a, d), (.num s, e)] =>
    if d = e then some (stepped .num d Int.ceil a s) else none
  | .round, some [(.ratio a, _), (.ratio s, _)] => some (stepped .ratio 0 nearest a s)
  | .floor, some [(.ratio a, _), (.ratio s, _)] => some (stepped .ratio 0 Int.floor a s)
  | .ceil, some [(.ratio a, _), (.ratio s, _)] => some (stepped .ratio 0 Int.ceil a s)
  -- comparisons
  | .lt, some [(.num a, d), (.num b, e)] => if d = e then some (holds (a < b)) else none
  | .le, some [(.num a, d), (.num b, e)] => if d = e then some (holds (a ≤ b)) else none
  | .gt, some [(.num a, d), (.num b, e)] => if d = e then some (holds (b < a)) else none
  | .ge, some [(.num a, d), (.num b, e)] => if d = e then some (holds (b ≤ a)) else none
  | .is, some [(.num a, d), (.num b, e)] => if d = e then some (holds (a = b)) else none
  | .lt, some [(.ratio a, _), (.ratio b, _)] => some (holds (a < b))
  | .le, some [(.ratio a, _), (.ratio b, _)] => some (holds (a ≤ b))
  | .gt, some [(.ratio a, _), (.ratio b, _)] => some (holds (b < a))
  | .ge, some [(.ratio a, _), (.ratio b, _)] => some (holds (b ≤ a))
  | .is, some [(.ratio a, _), (.ratio b, _)] => some (holds (a = b))
  | .lt, some [(.date a, _), (.date b, _)] => some (holds (a < b))
  | .le, some [(.date a, _), (.date b, _)] => some (holds (a ≤ b))
  | .gt, some [(.date a, _), (.date b, _)] => some (holds (b < a))
  | .ge, some [(.date a, _), (.date b, _)] => some (holds (b ≤ a))
  | .is, some [(.date a, _), (.date b, _)] => some (holds (a = b))
  | .lt, some [(.time a, _), (.time b, _)] => some (holds (a < b))
  | .le, some [(.time a, _), (.time b, _)] => some (holds (a ≤ b))
  | .gt, some [(.time a, _), (.time b, _)] => some (holds (b < a))
  | .ge, some [(.time a, _), (.time b, _)] => some (holds (b ≤ a))
  | .is, some [(.time a, _), (.time b, _)] => some (holds (a = b))
  | .is, some [(.bool a, _), (.bool b, _)] => some (holds (a = b))
  | .is, some [(.text a, _), (.text b, _)] => some (holds (a = b))
  | .not, some [(.bool a, _)] => some (.ok (.bool (!a)))
  | .toNumber, some [(.ratio a, _)] => some (.ok (.num a))
  | .toRatio, some [(.num a, d)] => if d = 0 then some (.ok (.amt a .ratio)) else none
  | .textLength, some [(.text s, _)] => some (.ok (.num s.length))
  -- powers: an exponent of an amount is a whole number, and the dimension is multiplied by it
  | .pow, some [(.num a, d), (.num n, e)] => if e = 0 then powered δ a d n else none
  | .pow, some [(.num a, _), (.ratio b, _)] => some (approximate δ .num .pow a b)
  | .pow, some [(.ratio a, _), (.num b, _)] => some (approximate δ .ratio .pow a b)
  | .pow, some [(.ratio a, _), (.ratio b, _)] => some (approximate δ .ratio .pow a b)
  | .sqrt, some [(.num a, _)] => some (approximate δ .num .sqrt a 0)
  | .sin, some [(.num a, _)] => some (approximate δ .num .sin a 0)
  | .cos, some [(.num a, _)] => some (approximate δ .num .cos a 0)
  | .tan, some [(.num a, _)] => some (approximate δ .num .tan a 0)
  | .asin, some [(.num a, _)] => some (approximate δ .num .asin a 0)
  | .acos, some [(.num a, _)] => some (approximate δ .num .acos a 0)
  | .atan, some [(.num a, _)] => some (approximate δ .num .atan a 0)
  | .log, some [(.num a, _)] => some (approximate δ .num .log a 0)
  | .exp, some [(.num a, _)] => some (approximate δ .num .exp a 0)
  | _, _ => none

end Lemma.Ir
