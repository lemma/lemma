module
public import Proofs.Math.RationalsPower

/-! Rational numbers (`engine/src/core/math/rationals.rs`), the exact arithmetic of `exact` and `Fits`, in
five files: the two forms and their sign, numerator and denominator (`RationalsForms`), making a
number and the functions of one number (`RationalsMake`), order, sum, difference, product and
quotient (`RationalsArith`), rounding and the floor (`RationalsRound`), and the remainder and the
power (`RationalsPower`). Machine numbers below `2^256` are in `Wide`, `WideDivide` and
`WideGcd`. -/
