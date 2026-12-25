module
public import Proofs.Query.ConditionRequiredInputs

@[expose] public section

namespace Lemma.Ir.PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {A : Annotations} {π g : Place} {k : Key}
  {es : List Entry} {b : Bool} {base : Place → Bool} {guards : List Place}

def rules (P : Program) (es : List Entry) (base : Place → Bool) (g : Place) (b : Bool) :=
  let same := ConditionAt.flags es g
  gate P base (fun y => decide (y ∈ same)) b

def restrict (P : Program) (es : List Entry) (base : Place → Bool) (g : Place) (b : Bool) :=
  let gates := rules P es base g b
  run (fun y => (gates y).inputs) (es.map Entry.place) (fun y => (gates y).slack)

def mandatory (P : Program) (es : List Entry) (base : Place → Bool)
    (π : Place) (guards : List Place) :=
  base π || (π :: guards).any fun g =>
    decide (π ∈ restrict P es base g false) && decide (π ∈ restrict P es base g true)

theorem restrict_spec (setup : Setup c A) (law : TotalLaw c es)
    (seeds : ∀ y, HasEntry es y → (base y = true ↔ ReportedRequired c A y k))
    (entry : HasEntry es π) :
    π ∈ restrict c.prog es base g b ↔ SplitRequired c A g (.decision b) π k := by
  let aligned := fun y => decide (y ∈ ConditionAt.flags es g)
  have input : Inputs c A es g k base aligned := by
    refine ⟨setup,law,seeds,fun y inside => ?_⟩
    simp only [aligned,decide_eq_true_eq,(ConditionAt.flags_spec law.1 g).2,inside,true_and]
  let gates := rules c.prog es base g b
  have closed : Closure es (fun y => (gates y).inputs) (fun y => (gates y).slack)
      (fun y => SplitRequired c A g (.decision b) y k) :=
    ⟨fun inside sound hit => input.sound inside sound hit,
      fun inside stable required => input.least inside stable required⟩
  exact (finished closed (indexed _ law.1.1) _ _ [] (Nat.le_refl _)
    (initial law.1.1) .nil (List.nil_subset _) (by simp)).2.2 π entry

theorem mandatory_spec (setup : Setup c A) (law : TotalLaw c es)
    (seeds : ∀ y, HasEntry es y → (base y = true ↔ ReportedRequired c A y k))
    (entry : HasEntry es π) :
    mandatory c.prog es base π guards = true ↔ RefinedRequired c A π {g | g ∈ guards} k := by
  simp only [mandatory,Bool.or_eq_true,seeds _ entry,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,restrict_spec setup law seeds entry]
  constructor
  · rintro (reported | ⟨g,active,both⟩)
    · exact reported.refined
    · exact RefinedRequired.decisions.mpr (.inr ⟨g,by simpa using active,both⟩)
  · intro refined
    rcases RefinedRequired.decisions.mp refined with old | ⟨g,active,both⟩
    · exact .inl ((ReportedRequired.bounds setup).1 old)
    · exact .inr ⟨g,by simpa using active,both⟩

end Lemma.Ir.PatternWitness.Work
