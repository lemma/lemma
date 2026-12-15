module
public import Proofs.Math.Basic
public import Specification.Ir.Primitives

/-! The notions of `Specification.Ir.Primitives` that the proofs of the approximate
functions use, in the form that they were proven in: the nearest multiple of `10^-28`, a real
number next to the middle of two such multiples, and a cosine next to zero. Each is the notion of
the specification, which the theorems at the end of this file say. -/

@[expose] public section

namespace Lemma.Proofs.Notions

/-- The multiple of `10^-28` nearest to a real number (`rounded`). -/
noncomputable def Rounded (f : ℝ) : ℚ := (round (f * 10 ^ 28) : ℚ) / 10 ^ 28

/-- How near a value is to the middle of two multiples of `10^-28`, in such multiples, when it is
not decided which is the nearest. -/
@[irreducible] noncomputable def halfWidth : ℝ := 1 / 10 ^ 100

/-- A real number so near to the middle of two multiples of `10^-28` that 128 decimal places do
not tell which is the nearest. -/
def NearHalf (f : ℝ) : Prop := ∃ m : ℤ, |f * 10 ^ 28 - (m + 1 / 2)| < halfWidth

/-- The real power (`realPower`): for a base below zero the real root, `(-1)^p * |x|^y` with
`p` the numerator of the exponent in lowest terms. -/
noncomputable def realPower (x y : ℚ) : ℝ :=
  if x < 0 then (-1) ^ y.num * |(x : ℝ)| ^ (y : ℝ) else (x : ℝ) ^ (y : ℝ)

/-- How near to zero a cosine is when its tangent is not decided. -/
@[irreducible] noncomputable def poleWidth : ℝ := 1 / 10 ^ 76

/-- Near a pole of the tangent: the cosine is below `10^-76`. -/
def NearPole (x : ℝ) : Prop := |Real.cos x| < poleWidth

theorem rounded_eq (f : ℝ) : Rounded f = Ir.rounded f := rfl

theorem realPower_eq (x y : ℚ) : realPower x y = Ir.realPower x y := rfl

theorem halfWidth_eq : halfWidth = 1 / 10 ^ 100 := by unfold halfWidth; rfl

theorem poleWidth_eq : poleWidth = 1 / 10 ^ 76 := by unfold poleWidth; rfl

theorem nearHalf_iff (f : ℝ) :
    NearHalf f ↔ ∃ m : ℤ, |f * 10 ^ 28 - (m + 1 / 2)| < 1 / 10 ^ 100 := by
  unfold NearHalf; rw [halfWidth_eq]

theorem nearPole_iff (x : ℝ) : NearPole x ↔ |Real.cos x| < 1 / 10 ^ 76 := by
  unfold NearPole; rw [poleWidth_eq]

end Lemma.Proofs.Notions
