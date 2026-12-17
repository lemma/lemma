module
public import Specification.Ir.RadicalArithmetic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The primitives on values: the operator table and the approximate functions. A
primitive reads the operand values: an amount of a dimension as a number, an amount of the
ratio as a ratio. What it gives is a value or a cause. It knows no place: the rule that applies it
adds one. -/

@[expose] public section

namespace Lemma.Ir

/-- Each stored rational, including both radicands, fits the exact limit. -/
def Radical.within : Radical → Prop
  | .single _ x => x.within
  | .pair _ e x => x.constant.within ∧ x.coefficient.within ∧ 0 ≤ e ∧ Fits e

noncomputable def Radical.value : Radical → ℝ
  | .single _ x => x.value
  | .pair _ _ x => x.value

/-! ## What a primitive reads -/

/-- A scalar that a primitive reads: the operand value of a value. -/
inductive Sc where
  | bool (b : Bool)
  | num (q : ℚ)
  | radical (x : Radical)
  | ratio (q : ℚ)
  | text (points : List Nat)

/-- What a primitive reads of a value, with the dimension of an amount (zero for the rest). -/
def view : Value → Option (Sc × Dimension)
  | .bool b => some (.bool b, 0)
  | .num q => some (.num q, 0)
  | .radical x d => some (.radical x, d)
  | .amt q .ratio => some (.ratio q, 0)
  | .amt q (.dimension d) => some (.num q, d)
  | .text s => some (.text s, 0)
  | _ => none

/-- A scalar and a dimension as a value: a number of no dimension is a number. -/
noncomputable def make : Sc → Dimension → Value
  | .bool b, _ => .bool b
  | .num q, d => if d = 0 then .num q else .amt q (.dimension d)
  | .radical x, d => .radical x d
  | .ratio q, _ => .amt q .ratio
  | .text s, _ => .text s

/-- The result of a primitive: a value, or the cause that there is none. -/
abbrev Res := Except Cause Value

open Classical in
/-- A nonnegative rational has either a rational root or an exact radical. -/
noncomputable def squareRoot (q : ℚ) : Res :=
  if q < 0 then .error .outsideDomain
  else if h : ∃ k : ℚ, (k : ℝ) = Real.sqrt (q : ℝ) then .ok (.num h.choose)
  else .ok (.radical (.single q ⟨0, 1⟩) 0)

open Classical in
/-- A number or a ratio within the limit, or the violation beyond it. -/
noncomputable def exact (k : ℚ → Sc) (d : Dimension) (q : ℚ) : Res :=
  if Fits q then .ok (make (k q) d) else .error .beyondExact

/-- A truth value. -/
def holds (b : Prop) [Decidable b] : Res := .ok (.bool (decide b))

/-- The nearest integer, an exact half away from zero. -/
def nearest (q : ℚ) : Int := if 0 ≤ q then ⌊q + 1 / 2⌋ else ⌈q - 1 / 2⌉

open Classical in
/-- A whole multiple of a step, or the violation of a step that is not greater than zero: the
violation carries the step as the operand value (`make (k step) d`). -/
noncomputable def stepped (k : ℚ → Sc) (d : Dimension) (round : ℚ → Int) (q step : ℚ) : Res :=
  if 0 < step then exact k d (round (q / step) * step) else .error (.stepNotPositive (make (k step) d))

open Classical in
/-- A quotient, or the violation of a zero divisor. -/
noncomputable def divided (k : ℚ → Sc) (d : Dimension) (q divisor : ℚ) : Res :=
  if divisor = 0 then .error .divisionByZero else exact k d q

/-! ## Approximate functions -/

/-- What the working precision decides: of which functions, with which operands, the digits of
a result that is not rational. -/
abbrev Precision := Op → ℚ → ℚ → Prop

/-- The real power: for a base below zero the real root, `(-1)^p * |x|^y` with `p` the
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
`10^-28` nearest to it, where the working precision decides it. -/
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

/-! ## The operator table -/

open Classical in
/-- A number to a power that is a number: for a plain number the approximate power (`approximate`), which is
exact for a whole exponent, and for an amount a whole exponent that multiplies the dimension. -/
noncomputable def powered (δ : Precision) (a : ℚ) (d : Dimension) (n : ℚ) : Option Res :=
  if d = 0 then some (approximate δ .num .pow a n)
  else if h : ∃ m : Int, (m : ℚ) = n then
    if a = 0 ∧ h.choose < 0 then some (.error .divisionByZero)
    else some (exact .num (h.choose • d) (a ^ h.choose))
  else none

noncomputable def compareReal (op : Op) (a b : ℝ) : Option Res :=
  match op with
  | .lt => some (holds (a < b))
  | .le => some (holds (a ≤ b))
  | .gt => some (holds (b < a))
  | .ge => some (holds (b ≤ a))
  | .is => some (holds (a = b))
  | _ => none

open Classical in
/-- Rounding uses the exact scaled value. A pair has no single-root reduction. -/
noncomputable def radicalStep (op : Op) (a : Radical) (d : Dimension) (step : ℚ) : Res :=
  match a with
  | .pair .. => .error .precisionNotEnough
  | .single _ x =>
    if op = .round ∨ op = .floor ∨ op = .ceil then
      if 0 < step then
        let b := x.scaled step
        if b.roundFits op step then .ok (make (.num (b.multiple op ⌊b.value⌋ * step)) d)
        else .error .precisionNotEnough
      else .error (.stepNotPositive (make (.num step) d))
    else .error .precisionNotEnough

/-- Drop a basis whose contribution is identically zero. -/
noncomputable def Quadratic.simplify {d : ℚ} (x : Quadratic d) : Sc :=
  if x.coefficient = 0 ∨ d = 0 then .num x.constant else .radical (.single d x)

open Classical in
noncomputable def Radical.simplify : Radical → Sc
  | .single _ x => x.simplify
  | .pair d e x =>
    if x.dropsSecond then x.constant.simplify
    else .radical (.pair d e x)

noncomputable def reduction (op : Op) : Sc → Sc → Option Radical
  | .radical (.single _ a), .radical (.single _ b) => Quadratic.arithmetic op a b
  | .radical (.single _ a), .num q => Quadratic.combine op a (.rational q)
  | .num q, .radical (.single _ b) => Quadratic.combine op (.rational q) b
  | .radical (.pair _ _ a), .radical (.pair _ _ b) =>
    if op = .mul then a.product b else none
  | _, _ => none

noncomputable def resultDim (op : Op) (d e : Dimension) : Dimension :=
  match op with
  | .mul => d + e
  | .div => d - e
  | _ => d

open Classical in
noncomputable def reducedResult (d : Dimension) (x : Option Radical) : Res :=
  match x with
  | none => .error .precisionNotEnough
  | some a => if a.within then .ok (make a.simplify d) else .error .precisionNotEnough

noncomputable def algebraic (op : Op) (x y : Sc) (d e : Dimension) : Res :=
  let zeroDivisor : Bool := match x, y with
    | .radical (.single ..), .num q => decide (op = .div ∧ q = 0)
    | _, _ => false
  if zeroDivisor then .error .divisionByZero
  else reducedResult (resultDim op d e) (reduction op x y)

@[simp] noncomputable def symbolicPair (op : Op) (x y : Sc) (d e : Dimension)
    (a b : ℝ) (rounding : Res) : Option Res :=
  if op = .mul ∨ op = .div then some (algebraic op x y d e)
  else if op = .mod ∨ op = .pow then some (.error .precisionNotEnough)
  else if d = e then
    if op = .add ∨ op = .sub then some (algebraic op x y d e)
    else if op = .round ∨ op = .floor ∨ op = .ceil then some rounding
    else compareReal op a b
  else none

@[simp] noncomputable def symbolic (op : Op) (args : Option (List (Sc × Dimension))) : Option Res :=
  match args with
  | some [(.radical a, d)] => some (radicalStep op a d 1)
  | some [(.radical a, d), (.num b, e)] =>
    symbolicPair op (.radical a) (.num b) d e a.value b (radicalStep op a d b)
  | some [(.num a, d), (.radical b, e)] =>
    symbolicPair op (.num a) (.radical b) d e a b.value (.error .precisionNotEnough)
  | some [(.radical a, d), (.radical b, e)] =>
    symbolicPair op (.radical a) (.radical b) d e a.value b.value (.error .precisionNotEnough)
  | some [(.radical .., _), (.ratio _, _)]
  | some [(.ratio _, _), (.radical .., _)] => some (.error .precisionNotEnough)
  | _ => none

open Classical in
/-- A primitive applied to values: none where it has no meaning, which an accepted program and
request never reach (theorem 1). -/
noncomputable def Op.apply (δ : Precision) (op : Op) (vs : List Value) : Option Res :=
  match op, vs.mapM view with
  -- add and sub on amounts of one kind
  | .add, some [(.num a, d), (.num b, e)] =>
    if d = e then some (exact .num d (a + b)) else
    none
  | .add, some [(.ratio a, _), (.ratio b, _)] => some (exact .ratio 0 (a + b))
  | .sub, some [(.num a, d), (.num b, e)] =>
    if d = e then some (exact .num d (a - b)) else none
  | .sub, some [(.ratio a, _), (.ratio b, _)] => some (exact .ratio 0 (a - b))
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
  | .sqrt, some [(.num a, _)] => some (squareRoot a)
  | .sin, some [(.num a, _)] => some (approximate δ .num .sin a 0)
  | .cos, some [(.num a, _)] => some (approximate δ .num .cos a 0)
  | .tan, some [(.num a, _)] => some (approximate δ .num .tan a 0)
  | .asin, some [(.num a, _)] => some (approximate δ .num .asin a 0)
  | .acos, some [(.num a, _)] => some (approximate δ .num .acos a 0)
  | .atan, some [(.num a, _)] => some (approximate δ .num .atan a 0)
  | .log, some [(.num a, _)] => some (approximate δ .num .log a 0)
  | .exp, some [(.num a, _)] => some (approximate δ .num .exp a 0)
  | op, args => symbolic op args

end Lemma.Ir
