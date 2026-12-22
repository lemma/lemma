module
public import Proofs.QueryVeto
public import Proofs.QueryAbsStepKeys

/-! Inspecting the outcomes of a query record before closing the result
under the rules of the abstract world. A pending representative admits
both Boolean decisions as well as a genuinely unresolved inspection. -/

@[expose] public section

namespace Lemma.Ir.AbsStep

open Decide

variable {w : Late.World} {p : Place} {a : ARec}

theorem inspection_unresolved (exactRecord : Late.ARec.Rep w p a) :
    a.rep.isTop = true ↔ ∃ o, Late.MayOut w p o ∧ o.inspectVeto.HasPresent := by
  simp only [rep_isTop exactRecord, Late.MayBePresent, Outcome.inspectVeto_hasPresent]

theorem inspection_false (exactRecord : Late.ARec.Rep w p a) :
    (a.rep.isTop || a.rep.hasValues) = true ↔
      ∃ o, Late.MayOut w p o ∧ o.inspectVeto = .val (.bool false) := by
  rw [Bool.or_eq_true, rep_hasValues exactRecord]
  constructor
  · rintro (top | ⟨_, v, value⟩)
    · obtain ⟨o, ho, hp⟩ := (rep_isTop exactRecord).mp top
      refine ⟨.val (.bool false), .free ho hp ?_, rfl⟩
      rintro v eq
      cases eq
      exact rigid_bool _
    · exact ⟨_, value, rfl⟩
  · rintro ⟨o, ho, eq⟩
    obtain ⟨v, rfl⟩ := Outcome.vetoStatus_false.mp (Outcome.inspectVeto_bool.mp eq)
    cases top : a.rep.isTop with
    | true => exact .inl rfl
    | false => exact .inr ⟨rfl, v, ho⟩

theorem inspection_true (exactRecord : Late.ARec.Rep w p a) :
    a.rep.mayViolation = true ↔
      ∃ o, Late.MayOut w p o ∧ o.inspectVeto = .val (.bool true) := by
  rw [rep_mayViolation exactRecord]
  constructor
  · rintro ⟨o, ho, no⟩
    by_cases pending : o.HasPresent
    · refine ⟨finalWitness w.ctx p, .free ho pending ?_, ?_⟩
      · exact fun v eq => (finalWitness_noValue w.ctx p v eq).elim
      · exact Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_true.mpr
          ⟨finalWitness_noValue _ _, Outcome.allFinal_of_not_hasPresent (finalWitness_notPresent _ _)⟩)
    · exact ⟨_, ho, Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_true.mpr
        ⟨no, Outcome.allFinal_of_not_hasPresent pending⟩)⟩
  · rintro ⟨o, ho, eq⟩
    exact ⟨_, ho, (Outcome.vetoStatus_true.mp (Outcome.inspectVeto_bool.mp eq)).1⟩

end Lemma.Ir.AbsStep
