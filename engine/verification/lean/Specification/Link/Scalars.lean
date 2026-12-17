module
public import Specification.Link.Numbers

@[expose] public section

namespace Lemma

open Lemma.Proofs

noncomputable def math.quadratic.Quadratic.decode (x : math.quadratic.Quadratic) (d : ℚ) :
    Ir.Quadratic d := ⟨Rational.toQ x.constant, Rational.toQ x.coefficient⟩

def math.quadratic.Quadratic.Valid (x : math.quadratic.Quadratic) : Prop :=
  Rational.Valid x.constant ∧ Rational.Valid x.coefficient ∧
  Rational.Valid x.radicand ∧ 0 ≤ Rational.toQ x.radicand

def math.biquadratic.Biquadratic.Valid (x : math.biquadratic.Biquadratic) : Prop :=
  x.constant.Valid ∧ x.coefficient.Valid ∧ x.constant.radicand = x.coefficient.radicand ∧
  Rational.Valid x.radicand ∧ 0 ≤ Rational.toQ x.radicand

/-- The scalar that a `Sc` stands for. -/
noncomputable def primitives.Sc.toIr : primitives.Sc → Ir.Sc
  | .Bool b => .bool b
  | .Num r => .num (Rational.toQ r)
  | .Radical x => .radical (.single (Rational.toQ x.radicand) (x.decode _))
  | .Pair x => .radical (.pair (Rational.toQ x.constant.radicand) (Rational.toQ x.radicand)
      ⟨x.constant.decode _, x.coefficient.decode _⟩)
  | .Ratio r => .ratio (Rational.toQ r)
  | .Text v => .text (v.val.map fun x => x.val)

/-- The scalar of the kind `k`. -/
def primitives.Kind.toSc : primitives.Kind → ℚ → Ir.Sc
  | .Num => .num
  | .Ratio => .ratio

/-- Numeric coefficients are valid rationals with nonnegative radicands, and a text has fewer than `nameLimit` characters. -/
def primitives.Sc.Valid : primitives.Sc → Prop
  | .Num r => Rational.Valid r
  | .Radical x => x.Valid
  | .Pair x => x.Valid
  | .Ratio r => Rational.Valid r
  | .Text v => v.val.length < Ir.nameLimit
  | _ => True

/-- Only a number has a dimension. -/
def primitives.Sc.IsNum : primitives.Sc → Prop
  | .Num _ | .Radical _ | .Pair _ => True
  | _ => False

end Lemma
