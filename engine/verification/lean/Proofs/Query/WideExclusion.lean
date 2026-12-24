module
public import Proofs.Query.PatternQueue

/-! Source exclusion is the least set closed under a zero-slack vote
for every represented source and stop predicate. -/

@[expose] public section

namespace Lemma.Ir.PatternWitness

open Work

variable [DecidableEq Place] {c : Ctx} {es : List Entry} {g : Place} {b : Bool}
    {src stop : Place → Prop} {has : Place → Bool} {facts : Facts}

theorem ExclusionInputs.closure (input : ExclusionInputs c es g b src stop has facts) :
    Closure es (facts.requires c.prog g b has) (fun _ => 0)
      (SourceExclusion c stop g (.decision b) src) := by
  constructor
  · intro ρ marks inside sound step
    exact input.step_sound inside sound ((ready _ _ _ _ _ _ _).mp step)
  · intro ρ marks inside closed
    exact input.step_complete inside fun y mem step => closed y mem ((ready _ _ _ _ _ _ _).mpr step)

end Lemma.Ir.PatternWitness
