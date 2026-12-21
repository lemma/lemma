module
public import Specification.Link.ReportStorage

@[expose] public section

namespace Lemma.Link

/-- Only the secondary flag of a size typing failure may change after
insertion. Its first row determines the path, position and allocation. -/
def occupiedReport (r : plan.reports.Report) : plan.reports.Report :=
  match r.reason with
  | .SizeNoType _ => { r with secondary := false }
  | _ => r

def ReportPrefix (before after : List plan.reports.Report) : Prop :=
  (before.map occupiedReport).IsPrefix (after.map occupiedReport)

end Lemma.Link
