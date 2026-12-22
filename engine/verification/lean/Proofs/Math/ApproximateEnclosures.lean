module
public import Proofs.Math.ApproximateProjection

/-! Arithmetic projections for the error and convergence estimates.
The loop states are the sums or the scaled magnitude and iteration index. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open Lemma.math.naturals (Natural)
open Lemma.math.enclosures (Fraction Taylor Powers)
namespace Lemma.Proofs.Approximate.Watch.enclosures

noncomputable def inverse (watch : Monitor) :=
  projectArithmetic% math.enclosures.inverse with watch

noncomputable def over (watch : Monitor) :=
  projectArithmetic% math.enclosures.over with watch

noncomputable def times (watch : Monitor) :=
  projectArithmetic% math.enclosures.times with watch

noncomputable def powers_round (watch : Monitor) :=
  projectArithmetic% math.enclosures.powers_round with watch

noncomputable def powers_loop.body (watch : Monitor) (n d : Natural) (sums : Powers) :
    Result (ControlFlow Powers Powers) := do
  let b ← math.naturals.is_zero sums.power
  if b then ok (done sums) else
    let next ← powers_round watch sums ⟨n,d⟩
    ok (cont next)

noncomputable def powers_loop (watch : Monitor) (n d : Natural) (sums : Powers) :=
  loop (powers_loop.body watch n d) sums

noncomputable def powers (watch : Monitor) :=
  projectArithmetic% math.enclosures.powers with watch

noncomputable def arctangent_series (watch : Monitor) :=
  projectArithmetic% math.enclosures.arctangent_series with watch

noncomputable def scaled (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_scaled with watch

noncomputable def shortened (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_shortened with watch

noncomputable def arctangent_upper (watch : Monitor) :=
  projectArithmetic% math.enclosures.arctangent_upper with watch

noncomputable def arctangent_unit (watch : Monitor) :=
  projectArithmetic% math.enclosures.arctangent_unit with watch

noncomputable def arccosine (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_arccosine with watch

noncomputable def half_pi (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_half_pi with watch

noncomputable def arctangent (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_arctangent with watch

noncomputable def next_term (watch : Monitor) :=
  projectArithmetic% math.enclosures.next_term with watch

noncomputable def taylor_round (watch : Monitor) :=
  projectArithmetic% math.enclosures.taylor_round with watch

noncomputable def taylor_loop.body (watch : Monitor) (x : Fraction) (sums : Taylor) :
    Result (ControlFlow Taylor Taylor) := do
  let b ← math.naturals.is_zero sums.term
  if b then ok (done sums) else
    let next ← taylor_round watch sums x
    ok (cont next)

noncomputable def taylor_loop (watch : Monitor) (x : Fraction) (sums : Taylor) :=
  loop (taylor_loop.body watch x) sums

noncomputable def taylor (watch : Monitor) :=
  projectArithmetic% math.enclosures.taylor with watch

noncomputable def angle (watch : Monitor) :=
  projectArithmetic% math.enclosures.angle with watch

noncomputable def turns (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_turns with watch

noncomputable def area_tangent_series (watch : Monitor) :=
  projectArithmetic% math.enclosures.area_tangent_series with watch

noncomputable def half_log_of_power (watch : Monitor) :=
  projectArithmetic% math.enclosures.half_log_of_power with watch

noncomputable def mantissa_of (watch : Monitor) :=
  projectArithmetic% math.enclosures.mantissa_of with watch

noncomputable def mantissa (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_mantissa with watch

noncomputable def logarithm (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_logarithm with watch

noncomputable def exponential_series (watch : Monitor) :=
  projectArithmetic% math.enclosures.exponential_series with watch

noncomputable def square_at (watch : Monitor) :=
  projectArithmetic% math.enclosures.square_at with watch

noncomputable def squared_loop.body (watch : Monitor) (count precision : Usize)
    (a : Natural) (i : Usize) : Result (ControlFlow (Natural × Usize) Natural) := do
  if i < count then
    let y ← square_at watch a precision
    let j ← i + 1#usize
    ok (cont (y,j))
  else ok (done a)

noncomputable def squared_loop (watch : Monitor) (a : Natural) (count precision i : Usize) :=
  loop (fun (b,j) => squared_loop.body watch count precision b j) (a,i)

noncomputable def squared (watch : Monitor) :=
  projectArithmetic% math.enclosures.squared with watch

noncomputable def exponential (watch : Monitor) :=
  projectArithmetic% math.enclosures.try_exponential with watch

end Lemma.Proofs.Approximate.Watch.enclosures
