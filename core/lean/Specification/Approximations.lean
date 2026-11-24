import Specification.Core
import Specification.LibraryReal

/-! The approximate functions (`CORE.md` 8.3). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

/-! ## The real values and their rounding -/

namespace Approximate

/-- The multiple of `10^-28` nearest to a real number (`CORE.md` 8.3). -/
noncomputable def Rounded (f : ℝ) : ℚ := (round (f * 10 ^ 28) : ℚ) / 10 ^ 28

/-- How near a value is to the middle of two multiples of `10^-28`, in such multiples, when it is
not decided which is the nearest. -/
@[irreducible] noncomputable def halfWidth : ℝ := 1 / 10 ^ 100

/-- A real number so near to the middle of two multiples of `10^-28` that 128 decimal places do
not tell which is the nearest. -/
def NearHalf (f : ℝ) : Prop := ∃ m : ℤ, |f * 10 ^ 28 - (m + 1 / 2)| < halfWidth

/-- The real power of `CORE.md` 8.3: for a base below zero the real root, `(-1)^p * |x|^y` with
`p` the numerator of the exponent in lowest terms. -/
noncomputable def realPower (x y : ℚ) : ℝ :=
  if x < 0 then (-1) ^ y.num * |(x : ℝ)| ^ (y : ℝ) else (x : ℝ) ^ (y : ℝ)

/-- How near to zero a cosine is when its tangent is not decided. -/
@[irreducible] noncomputable def poleWidth : ℝ := 1 / 10 ^ 76

/-- Near a pole of the tangent: the cosine is below `10^-76`. -/
def NearPole (x : ℝ) : Prop := |Real.cos x| < poleWidth

end Approximate

open Approximate

/-! ## The outcomes -/

/-- The outcome of a function with the exact real value `f` (`CORE.md` 8.3): `f` itself when it is
rational and the multiple of `10^-28` nearest to it when it is not, within the limit; that this
number is beyond the limit; or that the working precision is not enough, for an `f` that is not
rational and is next to a half. -/
def Evaluated (kind : ℚ → Val) (f : ℝ) (o : Out) : Prop :=
  (∃ y : ℚ, o = .value (kind y) ∧ Fits y ∧ ((y : ℝ) = f ∨ Irrational f ∧ y = Rounded f)) ∨
  o = .veto (.computation .BeyondExact) ∧
    ((∃ y : ℚ, (y : ℝ) = f ∧ ¬ Fits y) ∨ Irrational f ∧ ¬ Fits (Rounded f)) ∨
  o = .veto (.computation .NotDecided) ∧ Irrational f ∧ NearHalf f

/-- The outcome of an approximate function with the exact real value `f` in its domain
(`CORE.md` 8.3): outside the domain it is that veto, and it is nowhere else. -/
def Approximated (kind : ℚ → Val) (f : ℝ) (inDomain : Prop) (o : Out) : Prop :=
  (inDomain → Evaluated kind f o) ∧
    (¬ inDomain → o = .veto (.computation .OutsideDomain))

end Lemma.Specification
