module
public import Proofs.Veto.ScalarScheduleTerminal
public import Proofs.Veto.ScalarExact
public import Proofs.Query.ConditionOrigin
public import Proofs.Query.ConditionContext

@[expose] public section

namespace Lemma.Ir.ScalarSchedule

open Execution.Conditions PatternWitness.Work

variable {c : Ctx} {A : Annotations} {π : Place} {k : Key}
  {es : List Entry} {d : Region c} {guards : List Place} {base : Place → Bool}

/-- The executable target pass and the repeated terminal guards agree
with the unrestricted mandatory solver, including when unrelated rows
were not solved. Their seed columns may contain universal answers. -/
theorem mandatory_complete [DecidableEq Place] (setup : Setup c c.ann)
    (law : TotalLaw c es) (inside : d.active π) (entry : HasEntry es π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ d.seed q k))
    (cover : ∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) :
    mandatory c.prog es base π guards = true ↔ RefinedRequired c c.ann π Set.univ k := by
  have complete := terminal_complete (guards := {g | g ∈ guards}) (k := k)
    setup law inside entry cover
  rw [← complete]
  simp only [mandatory,Bool.or_eq_true,required _ entry,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,d.pass setup law inside entry required]
  constructor
  · rintro (reported | ⟨g,active,both⟩)
    · exact (reported inside).refined
    · exact RefinedRequired.decisions.mpr (.inr ⟨g,by simpa using active,both⟩)
  · intro refined
    rcases RefinedRequired.decisions.mp refined with old | ⟨g,active,both⟩
    · exact .inl fun _ => (ReportedRequired.bounds setup).1 old
    · exact .inr ⟨g,by simpa using active,both⟩

end Lemma.Ir.ScalarSchedule
