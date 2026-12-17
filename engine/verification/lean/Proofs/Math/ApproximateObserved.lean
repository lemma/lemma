module
public import Proofs.Math.ApproximateMonitor

/-! Derive the observed expression from the generated definition, replacing
only named calls. This preserves bind order, branch tests, loop bodies and
return values. With the plain monitor the expression reduces to the original. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
namespace Lemma.Proofs.Approximate.Watch

open Lean Meta Elab Term in
elab "observe% " fn:ident " with " observer:term : term => do
  let declName ← realizeGlobalConstNoOverloadWithInfo fn
  let .defnInfo info ← getConstInfo declName | throwError "expected generated definition"
  let mon ← elabTerm observer (some (mkConst ``Monitor))
  let env ← getEnv
  let calls : List (Name × Name) := [
    (``math.naturals.multiply, ``multiply),
    (``math.naturals.add, ``add),
    (``math.naturals.divide, ``divide),
    (``math.naturals.double, ``double),
    (``math.naturals.difference, ``difference),
    (``math.naturals.without, ``without),
    (``math.naturals.unit, ``unit),
    (``math.naturals.Natural.Insts.CoreCloneClone.clone, ``clone),
    (``math.naturals.power, ``power),
    (``math.naturals.zero, ``zero),
    (``math.naturals.one, ``one),
    (``math.naturals.small, ``small),
    (``math.naturals.from_u64, ``from_u64),
    (``math.rationals.ratio, ``ratio),
    (``math.rationals.parts, ``parts),
    (``math.rationals.power, ``ratPower),
    (``math.rationals.whole, ``whole)]
  let observed := info.value.replace fun e => do
    let .const n us := e | none
    if let some target := calls.lookup n then return mkApp (mkConst target us) mon
    guard ((`Lemma.math).isPrefixOf n)
    let target := `Lemma.Proofs.Approximate.Watch ++ n.replacePrefix `Lemma.math Name.anonymous
    guard (env.contains target)
    return mkApp (mkConst target us) mon
  -- Follow every unmodified generated dependency. A missed allocating
  -- helper must be accounted for before the observed term can elaborate.
  let mut pending := observed.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if (`Aeneas.Std.alloc.vec).isPrefixOf n &&
        !([``alloc.vec.Vec, ``alloc.vec.Vec.len, ``alloc.vec.Vec.deref,
          ``alloc.vec.Vec.is_empty, ``alloc.vec.Vec.index].contains n) then
      throwError "unobserved vector operation {n} in {declName}"
    if (`Lemma.math).isPrefixOf n then
      if let some body := (← getConstInfo n).value? then
        pending := pending ++ body.getUsedConstants
  return observed

noncomputable def roots.half (watch : Monitor) :=
  observe% math.roots.half with watch

noncomputable def roots.nearer (watch : Monitor) :=
  observe% math.roots.nearer with watch

noncomputable def roots.guess (watch : Monitor) :=
  observe% math.roots.guess with watch

noncomputable def naturals.power_of_two (watch : Monitor) :=
  observe% math.naturals.power_of_two with watch

noncomputable def roots.positive_square_root_loop.body (watch : Monitor) :=
  observe% math.roots.positive_square_root_loop.body with watch

noncomputable def roots.positive_square_root_loop (watch : Monitor) :=
  observe% math.roots.positive_square_root_loop with watch

noncomputable def roots.positive_square_root (watch : Monitor) :=
  observe% math.roots.positive_square_root with watch

noncomputable def roots.square_root (watch : Monitor) :=
  observe% math.roots.square_root with watch

noncomputable def enclosures.inverse (watch : Monitor) :=
  observe% math.enclosures.inverse with watch

noncomputable def enclosures.over (watch : Monitor) :=
  observe% math.enclosures.over with watch

noncomputable def enclosures.times (watch : Monitor) :=
  observe% math.enclosures.times with watch

noncomputable def enclosures.powers_round (watch : Monitor) :=
  observe% math.enclosures.powers_round with watch

noncomputable def enclosures.powers_loop.body (watch : Monitor) :=
  observe% math.enclosures.powers_loop.body with watch

noncomputable def enclosures.powers_loop (watch : Monitor) :=
  observe% math.enclosures.powers_loop with watch

noncomputable def enclosures.powers (watch : Monitor) :=
  observe% math.enclosures.powers with watch

noncomputable def enclosures.arctangent_series (watch : Monitor) :=
  observe% math.enclosures.arctangent_series with watch

noncomputable def enclosures.scaled (watch : Monitor) :=
  observe% math.enclosures.scaled with watch

noncomputable def enclosures.shortened (watch : Monitor) :=
  observe% math.enclosures.shortened with watch

noncomputable def enclosures.arctangent_upper (watch : Monitor) :=
  observe% math.enclosures.arctangent_upper with watch

noncomputable def enclosures.arctangent_unit (watch : Monitor) :=
  observe% math.enclosures.arctangent_unit with watch

noncomputable def enclosures.arccosine (watch : Monitor) :=
  observe% math.enclosures.arccosine with watch

noncomputable def enclosures.half_pi (watch : Monitor) :=
  observe% math.enclosures.half_pi with watch

noncomputable def approximate.reflected (watch : Monitor) :=
  observe% math.approximate.reflected with watch

noncomputable def approximate.parts (watch : Monitor) :=
  observe% math.approximate.parts with watch

noncomputable def approximate.multiple (watch : Monitor) :=
  observe% math.approximate.multiple with watch

noncomputable def approximate.agreed (watch : Monitor) :=
  observe% math.approximate.agreed with watch

noncomputable def approximate.nearest (watch : Monitor) :=
  observe% math.approximate.nearest with watch

noncomputable def approximate.decided (watch : Monitor) :=
  observe% math.approximate.decided with watch

noncomputable def approximate.acos_of (watch : Monitor) :=
  observe% math.approximate.acos_of with watch

noncomputable def approximate.acos (watch : Monitor) :=
  observe% math.approximate.acos with watch

noncomputable def approximate.asin_of (watch : Monitor) :=
  observe% math.approximate.asin_of with watch

noncomputable def approximate.asin (watch : Monitor) :=
  observe% math.approximate.asin with watch

noncomputable def enclosures.arctangent (watch : Monitor) :=
  observe% math.enclosures.arctangent with watch

noncomputable def approximate.atan (watch : Monitor) :=
  observe% math.approximate.atan with watch

noncomputable def enclosures.next_term (watch : Monitor) :=
  observe% math.enclosures.next_term with watch

noncomputable def enclosures.taylor_round (watch : Monitor) :=
  observe% math.enclosures.taylor_round with watch

noncomputable def enclosures.taylor_loop.body (watch : Monitor) :=
  observe% math.enclosures.taylor_loop.body with watch

noncomputable def enclosures.taylor_loop (watch : Monitor) :=
  observe% math.enclosures.taylor_loop with watch

noncomputable def enclosures.taylor (watch : Monitor) :=
  observe% math.enclosures.taylor with watch

noncomputable def enclosures.angle (watch : Monitor) :=
  observe% math.enclosures.angle with watch

noncomputable def enclosures.turns (watch : Monitor) :=
  observe% math.enclosures.turns with watch

noncomputable def approximate.tangent (watch : Monitor) :=
  observe% math.approximate.tangent with watch

noncomputable def approximate.choice (watch : Monitor) :=
  observe% math.approximate.choice with watch

noncomputable def approximate.tan_of (watch : Monitor) :=
  observe% math.approximate.tan_of with watch

noncomputable def approximate.tan (watch : Monitor) :=
  observe% math.approximate.tan with watch

noncomputable def approximate.cos_of (watch : Monitor) :=
  observe% math.approximate.cos_of with watch

noncomputable def approximate.cos (watch : Monitor) :=
  observe% math.approximate.cos with watch

noncomputable def approximate.sin_of (watch : Monitor) :=
  observe% math.approximate.sin_of with watch

noncomputable def approximate.sin (watch : Monitor) :=
  observe% math.approximate.sin with watch

noncomputable def enclosures.area_tangent_series (watch : Monitor) :=
  observe% math.enclosures.area_tangent_series with watch

noncomputable def enclosures.half_log_of_power (watch : Monitor) :=
  observe% math.enclosures.half_log_of_power with watch

noncomputable def enclosures.mantissa_of (watch : Monitor) :=
  observe% math.enclosures.mantissa_of with watch

noncomputable def enclosures.mantissa (watch : Monitor) :=
  observe% math.enclosures.mantissa with watch

noncomputable def enclosures.logarithm (watch : Monitor) :=
  observe% math.enclosures.logarithm with watch

noncomputable def approximate.log_of (watch : Monitor) :=
  observe% math.approximate.log_of with watch

noncomputable def approximate.log_positive (watch : Monitor) :=
  observe% math.approximate.log_positive with watch

noncomputable def approximate.log (watch : Monitor) :=
  observe% math.approximate.log with watch

noncomputable def enclosures.exponential_series (watch : Monitor) :=
  observe% math.enclosures.exponential_series with watch

noncomputable def enclosures.squared_loop.body (watch : Monitor) :=
  observe% math.enclosures.squared_loop.body with watch

noncomputable def enclosures.squared_loop (watch : Monitor) :=
  observe% math.enclosures.squared_loop with watch

noncomputable def enclosures.squared (watch : Monitor) :=
  observe% math.enclosures.squared with watch

noncomputable def enclosures.exponential (watch : Monitor) :=
  observe% math.enclosures.exponential with watch

noncomputable def approximate.decay (watch : Monitor) :=
  observe% math.approximate.decay with watch

noncomputable def approximate.shrinking (watch : Monitor) :=
  observe% math.approximate.shrinking with watch

noncomputable def approximate.growing (watch : Monitor) :=
  observe% math.approximate.growing with watch

noncomputable def approximate.exp_of (watch : Monitor) :=
  observe% math.approximate.exp_of with watch

noncomputable def approximate.exp (watch : Monitor) :=
  observe% math.approximate.exp with watch

noncomputable def roots.exact_square_root (watch : Monitor) :=
  observe% math.roots.exact_square_root with watch

noncomputable def approximate.rounded_square_root (watch : Monitor) :=
  observe% math.approximate.rounded_square_root with watch

noncomputable def quadratic.square_root_of (watch : Monitor) :=
  observe% math.quadratic.square_root_of with watch

noncomputable def quadratic.square_root (watch : Monitor) :=
  observe% math.quadratic.square_root with watch

noncomputable def approximate.sqrt (watch : Monitor) :=
  observe% math.approximate.sqrt with watch

noncomputable def approximate.integer_power (watch : Monitor) :=
  observe% math.approximate.integer_power with watch

noncomputable def approximate.is_half (watch : Monitor) :=
  observe% math.approximate.is_half with watch

noncomputable def roots.when_power (watch : Monitor) :=
  observe% math.roots.when_power with watch

noncomputable def roots.is_wide (watch : Monitor) :=
  observe% math.roots.is_wide with watch

noncomputable def roots.power_at_most (watch : Monitor) :=
  observe% math.roots.power_at_most with watch

noncomputable def roots.halved (watch : Monitor) :=
  observe% math.roots.halved with watch

noncomputable def roots.bisected_loop.body (watch : Monitor) :=
  observe% math.roots.bisected_loop.body with watch

noncomputable def roots.bisected_loop (watch : Monitor) :=
  observe% math.roots.bisected_loop with watch

noncomputable def roots.bisected (watch : Monitor) :=
  observe% math.roots.bisected with watch

noncomputable def roots.exact_root (watch : Monitor) :=
  observe% math.roots.exact_root with watch

noncomputable def approximate.power_of_root (watch : Monitor) :=
  observe% math.approximate.power_of_root with watch

noncomputable def approximate.exponent_of (watch : Monitor) :=
  observe% math.approximate.exponent_of with watch

noncomputable def approximate.growth (watch : Monitor) :=
  observe% math.approximate.growth with watch

noncomputable def approximate.power_above (watch : Monitor) :=
  observe% math.approximate.power_above with watch

noncomputable def approximate.irrational_power (watch : Monitor) :=
  observe% math.approximate.irrational_power with watch

noncomputable def approximate.power_with_roots (watch : Monitor) :=
  observe% math.approximate.power_with_roots with watch

noncomputable def approximate.power_of_nonzero (watch : Monitor) :=
  observe% math.approximate.power_of_nonzero with watch

noncomputable def approximate.root_power (watch : Monitor) :=
  observe% math.approximate.root_power with watch

noncomputable def approximate.power (watch : Monitor) :=
  observe% math.approximate.power with watch

end Lemma.Proofs.Approximate.Watch
