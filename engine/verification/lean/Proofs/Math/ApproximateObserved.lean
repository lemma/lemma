module
public import Proofs.Math.ApproximateScaleStorage

/-! Derive the observed expression from the generated definition, replacing
only named calls. This preserves bind order, branch tests, loop bodies and
return values. With the plain monitor the expression reduces to the original. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
namespace Lemma.Proofs.Approximate.Watch

/-- A direct call unwraps the checked return. Its numerical postcondition
comes from the same execution that certifies every host's allocation trace. -/
noncomputable def checkedEnclosure {α : Type} (watch : Monitor) (run : ArithmeticRun α) : Result α :=
  watch.seal (do
    let (r, _) ← run (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) ()
    plan.types.copied r) run

theorem enclosure_spec {α : Type} (watch : Monitor) {view : Result α} {run : ArithmeticRun α}
    {P : α → Prop} (calls : Corresponds view run) (arithmetic : WP.spec view P) :
    WP.spec (checkedEnclosure watch run) P := by
  refine Stored.spec (Corresponds.store calls arithmetic ?_) watch
  intro x direct
  simp only [direct, bind_ok, plan.types.copied]
  rfl

noncomputable abbrev published.scaled (watch : Monitor) (a b : math.naturals.Natural) (p : Usize) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_scaled slot s a b p)

noncomputable abbrev published.shortened (watch : Monitor) (a b : math.naturals.Natural) (p : Usize) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_shortened slot s a b p)

noncomputable abbrev published.arctangent (watch : Monitor) (a b : math.naturals.Natural) (p : Usize) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_arctangent slot s a b p)

noncomputable abbrev published.arccosine (watch : Monitor) (a b : math.naturals.Natural) (p : Usize) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_arccosine slot s a b p)

noncomputable abbrev published.turns (watch : Monitor) (a b : math.naturals.Natural) (p : Usize) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_turns slot s a b p)

noncomputable abbrev published.logarithm (watch : Monitor) (a b : math.naturals.Natural) (p : Usize) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_logarithm slot s a b p)

noncomputable abbrev published.mantissa (watch : Monitor) (a b : math.naturals.Natural) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_mantissa slot s a b)

noncomputable abbrev published.exponential (watch : Monitor) (x : math.enclosures.Fraction) (size : Usize) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_exponential slot s x size)

noncomputable abbrev published.half_pi (watch : Monitor) (p : Usize) :=
  checkedEnclosure watch (fun slot s => math.enclosures.try_half_pi slot s p)

open Lean Meta Elab Term in
elab "observe% " fn:ident " with " observer:term : term => do
  let declName ← realizeGlobalConstNoOverloadWithInfo fn
  let .defnInfo info ← getConstInfo declName | throwError "expected generated definition"
  let mon ← elabTerm observer (some (mkConst ``Monitor))
  let env ← getEnv
  let calls : List (Name × Name) := [
    (``math.enclosures.scaled, ``published.scaled),
    (``math.enclosures.shortened, ``published.shortened),
    (``math.enclosures.arctangent, ``published.arctangent),
    (``math.enclosures.arccosine, ``published.arccosine),
    (``math.enclosures.turns, ``published.turns),
    (``math.enclosures.logarithm, ``published.logarithm),
    (``math.enclosures.mantissa, ``published.mantissa),
    (``math.enclosures.exponential, ``published.exponential),
    (``math.enclosures.half_pi, ``published.half_pi),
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

noncomputable def approximate.atan (watch : Monitor) :=
  observe% math.approximate.atan with watch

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

noncomputable def approximate.log_of (watch : Monitor) :=
  observe% math.approximate.log_of with watch

noncomputable def approximate.log_positive (watch : Monitor) :=
  observe% math.approximate.log_positive with watch

noncomputable def approximate.log (watch : Monitor) :=
  observe% math.approximate.log with watch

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

noncomputable def approximate.rounded_square_root (watch : Monitor) :=
  observe% math.approximate.rounded_square_root with watch

noncomputable def approximate.square_root_of (watch : Monitor) :=
  observe% math.approximate.square_root_of with watch

noncomputable def approximate.sqrt (watch : Monitor) :=
  observe% math.approximate.sqrt with watch

noncomputable def approximate.integer_power (watch : Monitor) :=
  observe% math.approximate.integer_power with watch

noncomputable def approximate.is_half (watch : Monitor) :=
  observe% math.approximate.is_half with watch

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
