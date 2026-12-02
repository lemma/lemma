module
public import Proofs.Plan.DecisionsOnly
public import Proofs.Reasons.AssembleReports
public import Proofs.Reports.ReportsCompleteOf
public import Proofs.Reports.FailsComplete

/-! `PlanRefines`, with no hypothesis: the reports of the Rust are those of `Reports`
(`reports_proof`), and a program is planned exactly when it has none (`reportsComplete_of`, from
`failsComplete`). -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

/-- The Rust plan refines the laws of the plan, with no hypothesis. -/
theorem planRefines : PlanRefines :=
  plan_of_reports reports_proof (reportsComplete_of failsComplete)

end Lemma.Link
