module
public import Proofs.Math.ApproximateScaleStorage

/-! Success projections for the numerical arguments. Refusals and the order
of the checked operations are proved against the generated functions. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
namespace Lemma.Proofs.Approximate.Watch

noncomputable def approximate.reflected (watch : Monitor) :=
  projectArithmetic% math.approximate.reflected with watch

noncomputable def approximate.parts (watch : Monitor) :=
  projectArithmetic% math.approximate.parts with watch

noncomputable def approximate.multiple (watch : Monitor) :=
  projectArithmetic% math.approximate.multiple with watch

noncomputable def approximate.agreed (watch : Monitor) :=
  projectArithmetic% math.approximate.agreed with watch

noncomputable def approximate.nearest (watch : Monitor) :=
  projectArithmetic% math.approximate.nearest with watch

noncomputable def approximate.decided (watch : Monitor) :=
  projectArithmetic% math.approximate.decided with watch

noncomputable def approximate.acos_of (watch : Monitor) :=
  projectArithmetic% math.approximate.acos_of with watch

noncomputable def approximate.acos (watch : Monitor) :=
  projectArithmetic% math.approximate.try_acos with watch

noncomputable def approximate.asin_of (watch : Monitor) :=
  projectArithmetic% math.approximate.asin_of with watch

noncomputable def approximate.asin (watch : Monitor) :=
  projectArithmetic% math.approximate.try_asin with watch

noncomputable def approximate.atan (watch : Monitor) :=
  projectArithmetic% math.approximate.try_atan with watch

noncomputable def approximate.tangent (watch : Monitor) :=
  projectArithmetic% math.approximate.tangent with watch

noncomputable def approximate.choice (watch : Monitor) :=
  projectArithmetic% math.approximate.choice with watch

noncomputable def approximate.tan_of (watch : Monitor) :=
  projectArithmetic% math.approximate.tan_of with watch

noncomputable def approximate.tan (watch : Monitor) :=
  projectArithmetic% math.approximate.try_tan with watch

noncomputable def approximate.cos_of (watch : Monitor) :=
  projectArithmetic% math.approximate.cos_of with watch

noncomputable def approximate.cos (watch : Monitor) :=
  projectArithmetic% math.approximate.try_cos with watch

noncomputable def approximate.sin_of (watch : Monitor) :=
  projectArithmetic% math.approximate.sin_of with watch

noncomputable def approximate.sin (watch : Monitor) :=
  projectArithmetic% math.approximate.try_sin with watch

noncomputable def approximate.log_of (watch : Monitor) :=
  projectArithmetic% math.approximate.log_of with watch

noncomputable def approximate.log_positive (watch : Monitor)
    (a : math.rationals.Parts) :
    Result math.approximate.Approximation := do
  let o ← math.naturals.compare a.numerator a.denominator
  match o with
  | .Less => approximate.log_of watch true a.denominator a.numerator
  | .Equal => math.approximate.nothing
  | .Greater => approximate.log_of watch false a.numerator a.denominator

noncomputable def approximate.log (watch : Monitor) :=
  projectArithmetic% math.approximate.try_log with watch

noncomputable def approximate.decay (watch : Monitor) :=
  projectArithmetic% math.approximate.decay with watch

noncomputable def approximate.shrinking (watch : Monitor) :=
  projectArithmetic% math.approximate.shrinking with watch

noncomputable def approximate.growing (watch : Monitor) :=
  projectArithmetic% math.approximate.growing with watch

noncomputable def approximate.exp_of (watch : Monitor) :=
  projectArithmetic% math.approximate.exp_of with watch

noncomputable def approximate.exp (watch : Monitor) :=
  projectArithmetic% math.approximate.try_exp with watch

noncomputable def approximate.rounded_square_root (watch : Monitor) :=
  projectArithmetic% math.approximate.rounded_square_root with watch

noncomputable def approximate.square_root_of (watch : Monitor)
    (a : math.rationals.Parts) (above below : Option math.naturals.Natural) :
    Result math.approximate.Approximation := do
  match above with
  | none => approximate.rounded_square_root watch a
  | some x =>
    match below with
    | none => approximate.rounded_square_root watch a
    | some y =>
      let r ← ratio watch false x y
      let e ← math.rationals.within r
      math.approximate.exactly e

noncomputable def approximate.sqrt (watch : Monitor) :=
  projectArithmetic% math.approximate.try_sqrt with watch

noncomputable def approximate.integer_power (watch : Monitor) :=
  projectArithmetic% math.approximate.integer_power with watch

noncomputable def approximate.is_half (watch : Monitor) :=
  projectArithmetic% math.approximate.is_half with watch

noncomputable def approximate.power_of_root (watch : Monitor) :=
  projectArithmetic% math.approximate.power_of_root with watch

noncomputable def approximate.exponent_of (watch : Monitor) :=
  projectArithmetic% math.approximate.exponent_of with watch

noncomputable def approximate.growth (watch : Monitor) :=
  projectArithmetic% math.approximate.growth with watch

noncomputable def approximate.power_above (watch : Monitor) :=
  projectArithmetic% math.approximate.power_above with watch

noncomputable def approximate.irrational_power (watch : Monitor)
    (base exponent : math.rationals.Parts) :
    Result math.approximate.Approximation := do
  let neg ← math.rationals.power_is_negative base exponent
  let o ← math.naturals.compare base.numerator base.denominator
  match o with
  | .Less => approximate.power_above watch neg (!exponent.negative) base.denominator base.numerator exponent
  | .Equal => math.approximate.unity
  | .Greater => approximate.power_above watch neg exponent.negative base.numerator base.denominator exponent

noncomputable def approximate.power_with_roots (watch : Monitor)
    (base exponent : math.rationals.Parts)
    (above below : Option math.naturals.Natural) : Result math.approximate.Approximation := do
  match above with
  | none => approximate.irrational_power watch base exponent
  | some x =>
    match below with
    | none => approximate.irrational_power watch base exponent
    | some y => approximate.power_of_root watch x y base exponent

noncomputable def approximate.power_of_nonzero (watch : Monitor) :=
  projectArithmetic% math.approximate.power_of_nonzero with watch

noncomputable def approximate.root_power (watch : Monitor) :=
  projectArithmetic% math.approximate.root_power with watch

noncomputable def approximate.power (watch : Monitor) :=
  projectArithmetic% math.approximate.try_power with watch

end Lemma.Proofs.Approximate.Watch
