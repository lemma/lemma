module
public import Proofs.Math.ApproximateObserved
public meta import Lean

/-! Every successful numerical projection gives the host requests of the
generated call. The limb bind proves both the success and refusal branches. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open Lemma.math.naturals (Natural)
open Lemma.math.rationals (Rational Parts)
open Lemma.math.enclosures (Angle Fraction)
namespace Lemma.Proofs.Approximate.Watch.approximate

/- Select the correspondence for the projected call. Both the arguments
and the entire checked computation must match its conclusion. -/
open Lean Meta Elab Tactic in
elab "arithmetic_leaf" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOf ``Corresponds do failure
  let view := target.appFn!.appArg!.headBeta
  let some (.str p n) := view.getAppFn.constName? | failure
  let args := view.getAppArgs.extract 1
  let term ←
    if p == `Lemma.Proofs.Approximate.Watch then do
      let ctor := Name.str ``Request n
      unless (← getEnv).contains ctor do failure
      mkAppM ``Request.replay #[mkAppN (mkConst ctor) args]
    else do
      let lemmaName := Name.str p (n ++ "_call")
      unless (← getEnv).contains lemmaName do failure
      pure (mkAppN (mkConst lemmaName) args)
  unless ← isDefEq (← inferType term) target do failure
  goal.assign term
  replaceMainGoal []

local macro "arithmetic_steps" : tactic =>
  `(tactic| repeat' (first
    | arithmetic_leaf
    | exact sealed_call _ _
    | exact Corresponds.done _
    | exact Corresponds.pureReturn _
    | (refine Corresponds.bind ?_ ?_ ?_
       · first | arithmetic_leaf | exact sealed_call _ _
       · intros
         simp [core.convert.FromSame.from,
           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
       intro
       simp only [bind_ok])
    | (refine Corresponds.pureCall fun _ => ?_)
    | split_ifs))

theorem reflected_call (negative : Bool) (arccosine : Natural) :
    Corresponds (reflected certified negative arccosine)
      (fun slot s => math.approximate.reflected slot s negative arccosine) := by
  unfold reflected math.approximate.reflected
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem parts_call :
    Corresponds (parts certified)
      (fun slot s => math.approximate.parts slot s) := by
  unfold parts math.approximate.parts
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem multiple_call (negative : Bool) (count : Natural) :
    Corresponds (multiple certified negative count)
      (fun slot s => math.approximate.multiple slot s negative count) := by
  unfold multiple math.approximate.multiple
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem agreed_call (negative : Bool) (lower upper : Natural) :
    Corresponds (agreed certified negative lower upper)
      (fun slot s => math.approximate.agreed slot s negative lower upper) := by
  unfold agreed math.approximate.agreed
  arithmetic_steps

theorem nearest_call (magnitude : Natural) :
    Corresponds (nearest certified magnitude)
      (fun slot s => math.approximate.nearest slot s magnitude) := by
  unfold nearest math.approximate.nearest
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem decided_call (negative : Bool) (magnitude : Natural) :
    Corresponds (decided certified negative magnitude)
      (fun slot s => math.approximate.decided slot s negative magnitude) := by
  unfold decided math.approximate.decided
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem acos_of_call (a : Parts) :
    Corresponds (acos_of certified a)
      (fun slot s => math.approximate.acos_of slot s a) := by
  unfold acos_of math.approximate.acos_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem acos_call (a : Rational) :
    Corresponds (acos certified a)
      (fun slot s => math.approximate.try_acos slot s a) := by
  unfold acos math.approximate.try_acos
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem asin_of_call (a : Parts) :
    Corresponds (asin_of certified a)
      (fun slot s => math.approximate.asin_of slot s a) := by
  unfold asin_of math.approximate.asin_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem asin_call (a : Rational) :
    Corresponds (asin certified a)
      (fun slot s => math.approximate.try_asin slot s a) := by
  unfold asin math.approximate.try_asin
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem atan_call (a : Rational) :
    Corresponds (atan certified a)
      (fun slot s => math.approximate.try_atan slot s a) := by
  unfold atan math.approximate.try_atan
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem tangent_call (negative : Bool) (sine cosine : Natural) :
    Corresponds (tangent certified negative sine cosine)
      (fun slot s => math.approximate.tangent slot s negative sine cosine) := by
  unfold tangent math.approximate.tangent
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem choice_call (crossed : Bool) (even odd : Natural) :
    Corresponds (choice certified crossed even odd)
      (fun slot s => math.approximate.choice slot s crossed even odd) := by
  unfold choice math.approximate.choice
  arithmetic_steps

theorem tan_of_call (negative : Bool) (x : Angle) :
    Corresponds (tan_of certified negative x)
      (fun slot s => math.approximate.tan_of slot s negative x) := by
  unfold tan_of math.approximate.tan_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem tan_call (a : Rational) :
    Corresponds (tan certified a)
      (fun slot s => math.approximate.try_tan slot s a) := by
  unfold tan math.approximate.try_tan
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem cos_of_call (x : Angle) :
    Corresponds (cos_of certified x)
      (fun slot s => math.approximate.cos_of slot s x) := by
  unfold cos_of math.approximate.cos_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem cos_call (a : Rational) :
    Corresponds (cos certified a)
      (fun slot s => math.approximate.try_cos slot s a) := by
  unfold cos math.approximate.try_cos
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem sin_of_call (negative : Bool) (x : Angle) :
    Corresponds (sin_of certified negative x)
      (fun slot s => math.approximate.sin_of slot s negative x) := by
  unfold sin_of math.approximate.sin_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem sin_call (a : Rational) :
    Corresponds (sin certified a)
      (fun slot s => math.approximate.try_sin slot s a) := by
  unfold sin math.approximate.try_sin
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem log_of_call (negative : Bool) (above below : Natural) :
    Corresponds (log_of certified negative above below)
      (fun slot s => math.approximate.log_of slot s negative above below) := by
  unfold log_of math.approximate.log_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem log_positive_call (a : Parts) :
    Corresponds (log_positive certified a)
      (fun slot s => math.approximate.log_positive slot s a) := by
  unfold log_positive math.approximate.log_positive
  refine Corresponds.pureCall fun o => ?_
  cases o <;> simp only <;> arithmetic_steps

theorem log_call (a : Rational) :
    Corresponds (log certified a)
      (fun slot s => math.approximate.try_log slot s a) := by
  unfold log math.approximate.try_log
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem decay_call (x : Fraction) (size : Usize) :
    Corresponds (decay certified x size)
      (fun slot s => math.approximate.decay slot s x size) := by
  unfold decay math.approximate.decay
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem shrinking_call (negative : Bool) (x : Fraction) (size : Usize) :
    Corresponds (shrinking certified negative x size)
      (fun slot s => math.approximate.shrinking slot s negative x size) := by
  unfold shrinking math.approximate.shrinking
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem growing_call (negative : Bool) (x : Fraction) (size : Usize) :
    Corresponds (growing certified negative x size)
      (fun slot s => math.approximate.growing slot s negative x size) := by
  unfold growing math.approximate.growing
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem exp_of_call (a : Parts) :
    Corresponds (exp_of certified a)
      (fun slot s => math.approximate.exp_of slot s a) := by
  unfold exp_of math.approximate.exp_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem exp_call (a : Rational) :
    Corresponds (exp certified a)
      (fun slot s => math.approximate.try_exp slot s a) := by
  unfold exp math.approximate.try_exp
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem rounded_square_root_call (a : Parts) :
    Corresponds (rounded_square_root certified a)
      (fun slot s => math.approximate.rounded_square_root slot s a) := by
  unfold rounded_square_root math.approximate.rounded_square_root
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem square_root_of_call (a : Parts) (above below : Option Natural) :
    Corresponds (square_root_of certified a above below)
      (fun slot s => math.approximate.square_root_of slot s a above below) := by
  unfold square_root_of math.approximate.square_root_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  cases above <;> cases below <;> simp only <;> arithmetic_steps

theorem sqrt_call (a : Rational) :
    Corresponds (sqrt certified a)
      (fun slot s => math.approximate.try_sqrt slot s a) := by
  unfold sqrt math.approximate.try_sqrt
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem integer_power_call (base exponent : Rational) :
    Corresponds (integer_power certified base exponent)
      (fun slot s => math.approximate.integer_power slot s base exponent) := by
  unfold integer_power math.approximate.integer_power
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem is_half_call (exponent : Parts) :
    Corresponds (is_half certified exponent)
      (fun slot s => math.approximate.is_half slot s exponent) := by
  unfold is_half math.approximate.is_half
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem power_of_root_call (above below : Natural) (base exponent : Parts) :
    Corresponds (power_of_root certified above below base exponent)
      (fun slot s => math.approximate.power_of_root slot s above below base exponent) := by
  unfold power_of_root math.approximate.power_of_root
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem exponent_of_call (above below : Natural) (exponent : Parts) (size : Usize) :
    Corresponds (exponent_of certified above below exponent size)
      (fun slot s => math.approximate.exponent_of slot s above below exponent size) := by
  unfold exponent_of math.approximate.exponent_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem growth_call (above below : Natural) (exponent : Parts) :
    Corresponds (growth certified above below exponent)
      (fun slot s => math.approximate.growth slot s above below exponent) := by
  unfold growth math.approximate.growth
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem power_above_call (negative inverted : Bool) (above below : Natural) (exponent : Parts) :
    Corresponds (power_above certified negative inverted above below exponent)
      (fun slot s => math.approximate.power_above slot s negative inverted above below exponent) := by
  unfold power_above math.approximate.power_above
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem irrational_power_call (base exponent : Parts) :
    Corresponds (irrational_power certified base exponent)
      (fun slot s => math.approximate.irrational_power slot s base exponent) := by
  unfold irrational_power math.approximate.irrational_power
  refine Corresponds.pureCall fun neg => ?_
  refine Corresponds.pureCall fun o => ?_
  cases o <;> simp only <;> arithmetic_steps

theorem power_with_roots_call (base exponent : Parts) (above below : Option Natural) :
    Corresponds (power_with_roots certified base exponent above below)
      (fun slot s => math.approximate.power_with_roots slot s base exponent above below) := by
  unfold power_with_roots math.approximate.power_with_roots
  cases above <;> cases below <;> simp only <;> arithmetic_steps

theorem power_of_nonzero_call (base exponent : Parts) :
    Corresponds (power_of_nonzero certified base exponent)
      (fun slot s => math.approximate.power_of_nonzero slot s base exponent) := by
  unfold power_of_nonzero math.approximate.power_of_nonzero
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem root_power_call (base exponent : Rational) :
    Corresponds (root_power certified base exponent)
      (fun slot s => math.approximate.root_power slot s base exponent) := by
  unfold root_power math.approximate.root_power
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  arithmetic_steps

theorem power_call (base exponent : Rational) :
    Corresponds (power certified base exponent)
      (fun slot s => math.approximate.try_power slot s base exponent) := by
  unfold power math.approximate.try_power
  arithmetic_steps

end Lemma.Proofs.Approximate.Watch.approximate
