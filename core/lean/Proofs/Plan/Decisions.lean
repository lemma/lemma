module
public import Proofs.Plan.DecisionsOnly
public import Proofs.Reasons.AssembleReports
public import Proofs.Reports.ReportsCompleteOf
public import Proofs.Reports.FailsComplete

/-! `PlanRefines`, from the decision of the room of the query (`Decide.room`, which waits for the
Rust to decide and report it): the reports of the Rust are those of `Reports`
(`reports_proof`), and a program is planned exactly when it has none (`reportsComplete_of`, from
`failsComplete`). -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

/-- The Rust plan refines the laws of the plan, when it decides and reports the room of the query
(`Decide.room`). -/
theorem planRefines (hRoom : Decide.room) : PlanRefines :=
  plan_of_reports (reports_proof hRoom) (reportsComplete_of failsComplete)

end Lemma.Link
