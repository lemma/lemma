module
public import Proofs.Veto.QueryScheduleSummary
public import Proofs.Veto.ScalarScheduleLogResult
public import Proofs.Query.ConditionGuardLoop

@[expose] public section

namespace Lemma.Ir.QuerySchedule

open Execution.Conditions ScalarSchedule PatternWitness PatternWitness.Work

variable {c : Ctx} {A : Annotations} {π : Place}
  {es : List Entry} {d : Region c} {ids : Indices}

theorem selected (law : TotalLaw c es) (scan : Execution.Conditions.Selected d es ids) :
    ∃ guards : List Place, Row (es.map Entry.place) ids.val guards ∧
      (∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) := by
  obtain ⟨v,log,rfl,recorded,auth,tracks⟩ := scan
  obtain ⟨guards,mapped⟩ := recorded.row tracks
  exact ⟨guards,mapped,(auth.schedule law recorded tracks mapped).2.2.1⟩

/-- Actual repeated-guard IDs are sufficient for both the executable
selection and for the declarative demand, with no schedule fixed in
advance across different requests. -/
theorem scan_complete [DecidableEq Place] {sources : Place → List Key} {answers : Place → RequiredKeys}
    (setup : Setup c c.ann) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (scan : Execution.Conditions.Selected d es ids)
    (rows : ∀ q, HasEntry es q → d.active q → Lemma.Link.QueryContract.PendingKeys c es q (sources q))
    (seeds : ∀ q, HasEntry es q → ((answers q).test [] = true ↔ d.seed q [])) :
    ∃ guards : List Place, Row (es.map Entry.place) ids.val guards ∧
      Covers d es π {g | g ∈ guards} ∧
      (∀ p, select (summary c.prog es sources answers) c.prog (es.map Entry.place) guards π p = true ↔
        PathActive c c.ann π Set.univ p) ∧
      (∀ k, PathDemand c c.ann π {g | g ∈ guards} k ↔ PathDemand c c.ann π Set.univ k) := by
  obtain ⟨guards,mapped,terminal⟩ := selected law scan
  have cover := covers_terminal (π := π) (guards := {g | g ∈ guards}) law terminal
  exact ⟨guards,mapped,cover,fun _ => select_complete setup law inside entry
    (local_summary setup law rows seeds) terminal,fun _ => demand setup law inside entry cover⟩

end Lemma.Ir.QuerySchedule
