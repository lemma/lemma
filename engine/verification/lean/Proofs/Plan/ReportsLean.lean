module
public import Specification.Link.Plan

/-! The spots of a program, on the side of the Lean: the spots that a program has, and that a spot
that it has not has nothing to fail (`Spot.Holds` is `True` there). -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

/-- The spots of a program (`Spot`): the program, its measures, its definitions, the members
of a definition by label, and the sizes of the units of the tables of a definition by measure and
name. -/
def InProg (P : Program) : Spot → Prop
  | .program => True
  | .measure m => m < P.measures.length
  | .definition d => d < P.definitions.length
  | .member d l => ∃ D, P.definitions[d]? = some D ∧ (D.member l).isSome
  | .size d m u => ∃ D, P.definitions[d]? = some D ∧ ∃ t ∈ D.tables, t.measure = m ∧
      ∃ r ∈ t.rows, r.name = u

/-- A spot that the program has not holds for every kind. -/
theorem holds_outside (P : Program) (A : Annotations) (L : Limits) (s : Spot) (hs : ¬ InProg P s)
    (k : Rejection) : Spot.Holds P A L k s := by
  cases s with
  | program => exact absurd trivial hs
  | measure m =>
    cases k <;> simp only [Spot.Holds]
    have hm : P.measures[m]? = none := by
      simp only [InProg] at hs; exact List.getElem?_eq_none (by omega)
    constructor
    · intro fs h; rw [hm] at h; simp at h
    · intro h; rw [hm] at h; simp at h
  | definition d =>
    have hm : P.definitions[d]? = none := by
      simp only [InProg] at hs; exact List.getElem?_eq_none (by omega)
    cases k <;> simp only [Spot.Holds]
    all_goals (intro D hD; rw [hm] at hD; simp at hD)
  | member d l =>
    simp only [InProg, not_exists, not_and] at hs
    cases k <;> simp only [Spot.Holds]
    all_goals
      intro D m hD hm
      exact absurd (by simp [hm]) (hs D hD)
  | size d m u =>
    simp only [InProg, not_exists, not_and] at hs
    cases k <;> simp only [Spot.Holds]
    all_goals
      intro D t r hD ht htm hr hru
      exact absurd hru (hs D hD t ht htm r hr)

end Lemma.Link
