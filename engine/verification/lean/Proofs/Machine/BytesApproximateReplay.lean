module
public import Proofs.Machine.BytesApproximateWork

/-! Erasing the observations keeps each return, including a precision fault.
For a loop, replay every observed step on the original generated body. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs.Approximate
namespace Lemma.Machine.GlobalBytes

def Replays {α : Type} (observed actual : Result α) :=
  ∀ r, observed = ok r → actual = ok r

namespace Replays

theorem same {α : Type} {x : Result α} : Replays x x := fun _ h => h

theorem leaf {α : Type} {e : Request α} : Replays (physicalMonitor.visit e) e.run :=
  fun _ h => (checkedWork h).1

theorem through {α β : Type} {x y : Result α} {f g : α → Result β}
    (first : Replays x y) (next : ∀ a, Replays (f a) (g a)) :
    Replays (Std.bind x f) (Std.bind y g) := by
  intro b call
  obtain ⟨a,head,tail⟩ := (bind_eq_ok ..).mp call
  exact (bind_eq_ok ..).mpr ⟨a,first a head,next a b tail⟩

theorem iterate {S T : Type} {f g : S → Result (ControlFlow S T)} {s}
    (step : ∀ x, Replays (f x) (g x)) : Replays (loop f s) (loop g s) := by
  intro t run
  have hist := (historyOfCall (fun _ => True) (fun _ => True)
    (work := fun z r => g z = ok r) run trivial (by
      intro z valid r body
      exact ⟨step z r body,by cases r <;> trivial⟩)).1
  clear run
  induction hist with
  | stop _ body => rw [loop.eq_1,body,bind_ok]
  | more _ body _ ih => rw [loop.eq_1,body,bind_ok]; exact ih

/- Each named replay checks the original generated expression against its
observed counterpart. Reuse earlier replays at calls, also inside loops. -/
open Lean Meta Elab Tactic in
elab "arithmetic_call" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.isForall then
    replaceMainGoal [(← (← getMainGoal).intro1P).2]
    return
  unless target.isAppOf ``Replays do failure
  let args := target.getAppArgs
  let left := args[1]!.headBeta
  let right := args[2]!.headBeta
  let goal ← getMainGoal
  if left == right then
    goal.assign (mkApp2 (mkConst ``same) args[0]! left)
    replaceMainGoal []
    return
  let some head := left.getAppFn.constName? | failure
  if head == ``Bind.bind || head == ``Aeneas.Std.bind then
    replaceMainGoal (← goal.apply (mkConst ``through))
  else if head == ``loop then
    replaceMainGoal (← goal.apply (mkConst ``iterate))
  else if (`Lemma.Proofs.Approximate.Watch).isPrefixOf head then
    let replay := head.replacePrefix `Lemma.Proofs.Approximate.Watch
      `Lemma.Machine.GlobalBytes.Replays
    if (← getEnv).contains replay then
      replaceMainGoal (← goal.apply (mkConst replay))
    else
      let some call ← unfoldDefinition? left | failure
      unless call.isAppOf ``Monitor.visit do failure
      goal.assign (mkApp2 (mkConst ``leaf) args[0]! call.appArg!)
      replaceMainGoal []
  else failure

open Lean in
macro "replay_call " f:ident xs:ident* : command => do
  let observed := mkIdent (`Lemma.Proofs.Approximate.Watch ++ f.getId)
  let original := mkIdent (`Lemma.math ++ f.getId)
  `(theorem $f $[{$xs}]* :
      Replays ($observed physicalMonitor $xs*) ($original $xs*) := by
    unfold $observed $original
    repeat' first | arithmetic_call | split | dsimp only [Aeneas.Std.uncurry])

replay_call roots.half a
replay_call roots.nearer a x
replay_call roots.guess a current
replay_call naturals.power_of_two exponent
replay_call roots.positive_square_root_loop.body a x
replay_call roots.positive_square_root_loop a x
replay_call roots.positive_square_root a
replay_call roots.square_root a
replay_call enclosures.inverse x
replay_call enclosures.over a divisor
replay_call enclosures.times a x
replay_call enclosures.powers_round sums square
replay_call enclosures.powers_loop.body n n1 sums
replay_call enclosures.powers_loop n n1 sums
replay_call enclosures.powers x precision
replay_call enclosures.arctangent_series x precision
replay_call enclosures.scaled above below precision
replay_call enclosures.shortened above below precision
replay_call enclosures.arctangent_upper above below precision
replay_call enclosures.arctangent_unit above below precision
replay_call enclosures.arccosine above below precision
replay_call enclosures.half_pi precision
replay_call approximate.reflected negative arccosine
replay_call approximate.parts
replay_call approximate.multiple negative count
replay_call approximate.agreed negative lower upper
replay_call approximate.nearest magnitude
replay_call approximate.decided negative magnitude
replay_call approximate.acos_of a
replay_call approximate.acos a
replay_call approximate.asin_of a
replay_call approximate.asin a
replay_call enclosures.arctangent above below precision
replay_call approximate.atan a
replay_call enclosures.next_term term x place
replay_call enclosures.taylor_round sums x
replay_call enclosures.taylor_loop.body x sums
replay_call enclosures.taylor_loop x sums
replay_call enclosures.taylor x precision
replay_call enclosures.angle rest crossed turned precision
replay_call enclosures.turns above below precision
replay_call approximate.tangent negative sine cosine
replay_call approximate.choice crossed even odd
replay_call approximate.tan_of negative x
replay_call approximate.tan a
replay_call approximate.cos_of x
replay_call approximate.cos a
replay_call approximate.sin_of negative x
replay_call approximate.sin a
replay_call enclosures.area_tangent_series x precision
replay_call enclosures.half_log_of_power exponent precision
replay_call enclosures.mantissa_of below exponent
replay_call enclosures.mantissa above below
replay_call enclosures.logarithm above below precision
replay_call approximate.log_of negative above below
replay_call approximate.log_positive a
replay_call approximate.log a
replay_call enclosures.exponential_series x precision
replay_call enclosures.squared_loop.body count precision a i
replay_call enclosures.squared_loop a count precision i
replay_call enclosures.squared a count precision
replay_call enclosures.exponential x size
replay_call approximate.decay x size
replay_call approximate.shrinking negative x size
replay_call approximate.growing negative x size
replay_call approximate.exp_of a
replay_call approximate.exp a
replay_call roots.exact_square_root a
replay_call approximate.rounded_square_root a
replay_call quadratic.square_root_of a above below
replay_call quadratic.square_root a
replay_call approximate.sqrt a
replay_call approximate.integer_power base exponent
replay_call approximate.is_half exponent
replay_call roots.when_power root exponent a
replay_call roots.is_wide x
replay_call roots.power_at_most x exponent a
replay_call roots.halved x a exponent
replay_call roots.bisected_loop.body a exponent x
replay_call roots.bisected_loop a exponent x
replay_call roots.bisected a exponent
replay_call roots.exact_root a exponent
replay_call approximate.power_of_root above below base exponent
replay_call approximate.exponent_of above below exponent size
replay_call approximate.growth above below exponent
replay_call approximate.power_above negative inverted above below exponent
replay_call approximate.irrational_power base exponent
replay_call approximate.power_with_roots base exponent above below
replay_call approximate.power_of_nonzero base exponent
replay_call approximate.root_power base exponent
replay_call approximate.power base exponent

end Replays
end Lemma.Machine.GlobalBytes
