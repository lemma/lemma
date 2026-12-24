module
public import Proofs.Query.ConditionRun

@[expose] public section

namespace Lemma.Ir.PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {π g : Place} {seed : Place → Prop}
  {es : List Entry} {b : Bool} {base aligned : Place → Bool}

theorem BlockedInputs.closure (input : BlockedInputs c es g seed base aligned) :
    Closure es (fun y => (gate c.prog base aligned b y).inputs)
      (fun y => (gate c.prog base aligned b y).slack)
      (SplitBlocked c.prog seed g (.decision b)) :=
  ⟨fun inside sound hit => input.sound inside sound hit,
   fun inside stable required => input.least inside stable required⟩

theorem restrict_blocked (law : TotalLaw c es)
    (seeds : ∀ y, HasEntry es y → (base y = true ↔ seed y))
    (entry : HasEntry es π) :
    π ∈ restrict c.prog es base g b ↔ SplitBlocked c.prog seed g (.decision b) π := by
  let aligned := fun y => decide (y ∈ ConditionAt.flags es g)
  have input : BlockedInputs c es g seed base aligned := by
    refine ⟨law,seeds,fun y inside => ?_⟩
    simp only [aligned,decide_eq_true_eq,(ConditionAt.flags_spec law.1 g).2,inside,true_and]
  exact (finished (input.closure (b := b)) (indexed _ law.1.1) _ _ [] (Nat.le_refl _)
    (initial law.1.1) .nil (List.nil_subset _) (by simp)).2.2 π entry

end Lemma.Ir.PatternWitness.Work
