module
public import Proofs.Query.ConditionRegion
public import Proofs.Query.ConditionCandidates

@[expose] public section

namespace Lemma.Ir.Execution.Conditions.Region

open PatternWitness PatternWitness.Work

variable {c : Ctx} {es : List Entry} {g π : Place} {k : Key}
  {base : Place → Bool} {b : Bool} {guards : List Place}

theorem pass [DecidableEq Place] (region : Region c) (setup : Setup c c.ann)
    (law : TotalLaw c es) (within : region.active π) (entry : HasEntry es π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k)) :
    π ∈ restrict c.prog es base g b ↔ SplitRequired c c.ann g (.decision b) π k := by
  let same := fun q => decide (q ∈ ConditionAt.flags es g)
  have aligned : ∀ q, HasEntry es q → (same q = true ↔ ConditionAt c.prog g q) := by
    intro q inside
    simp only [same,decide_eq_true_eq,(ConditionAt.flags_spec law.1 g).2,inside,true_and]
  have closed := region.closure (b := b) setup law required aligned
  have result := (finished closed (indexed _ law.1.1) _ _ [] (Nat.le_refl _)
    (initial law.1.1) .nil (List.nil_subset _) (by simp)).2.2 π entry
  exact result.trans ⟨fun hit => hit within,fun hit _ => hit⟩

/-- A key absent from all finite rows has the empty path's column.
On the target's closed region, this column determines both answers. -/
theorem origin (region : Region c) (setup : Setup c c.ann)
    (law : TotalLaw c es) (within : region.active π) (entry : HasEntry es π)
    (finite : ¬ RefinedRequired c c.ann π {g | g ∈ guards} [])
    (hit : RefinedRequired c c.ann π {g | g ∈ guards} k) :
    ∃ y, HasEntry es y ∧ region.seed y k ∧ ¬ region.seed y [] := by
  classical
  by_contra absent
  let seed := fun y => decide (region.seed y [])
  have universal : ∀ y, HasEntry es y → (seed y = true ↔ region.seed y []) :=
    fun _ _ => decide_eq_true_eq.to_iff
  have same : ∀ y, HasEntry es y → (seed y = true ↔ region.seed y k) := by
    intro y mem
    rw [universal _ mem]
    constructor
    · intro yes active
      have impossible := (ReportedRequired.empty_iff setup).mp (yes active)
      exact (ReportedRequired.bounds setup).1 (.never fun can =>
        impossible (CanValueFor.program (c := c) (t := (c.accepting c.ann).ctx) rfl can))
    · exact fun need => Classical.byContradiction fun no => absent ⟨y,mem,need,no⟩
  apply finite
  rcases RefinedRequired.decisions.mp hit with old | ⟨guard,inside,yes,no⟩
  · have bit := (same _ entry).mpr fun _ => (ReportedRequired.bounds setup).1 old
    exact ((universal _ entry).mp bit within).refined
  · exact RefinedRequired.decisions.mpr (.inr ⟨guard,inside,
      (region.pass setup law within entry universal).mp ((region.pass setup law within entry same).mpr yes),
      (region.pass setup law within entry universal).mp ((region.pass setup law within entry same).mpr no)⟩)

end Lemma.Ir.Execution.Conditions.Region
