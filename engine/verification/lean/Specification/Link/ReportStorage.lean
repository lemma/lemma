module
public import Specification.Link.Static
public import Specification.Ir.ReportStorage

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir.Execution

namespace Lemma.Link

/-- Paths copied at report emission. Typing transfers paths already collected
by its traversal, so its writes need only an output slot. -/
def reasonPath : plan.reports.Reason → List Usize
  | .AnnotationShape path | .UnresolvedName path | .UnknownDefinition path
  | .DuplicateArgument path | .ArgumentNotGiven path | .ApplicationOpen path => path.val
  | .Rank path => path.val
  | _ => []

/-- Each position acquires its path before it enters the vector. A root or
a transferred payload needs no copy. The queue and the final output have
independent growth histories. -/
def pathEvents {α : Type} (path : α → List Usize) (g : Growth) (word stride : Nat) :
    Nat → List α → List Event
  | _, [] => []
  | n, r :: rs =>
    diagnosticEvents g word stride n true false (path r) ++
      pathEvents path g word stride (n + 1) rs

abbrev reportEvents := pathEvents (fun r : plan.reports.Report => reasonPath r.reason)

abbrev positionEvents := pathEvents (fun p : plan.scope_reasons.AnnPos => p.path.val)

end Lemma.Link
