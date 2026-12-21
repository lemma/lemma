module
public import Proofs.ExecutionWrites
public import Proofs.Reasons.AssembleStep
public import Specification.Link.ReportStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC


theorem pathEvents_append {α : Type} (path : α → List Usize) (g : Growth) (word stride n : Nat)
    (left right : List α) :
    pathEvents path g word stride n (left ++ right) =
      pathEvents path g word stride n left ++ pathEvents path g word stride (n + left.length) right := by
  induction left generalizing n with
  | nil => simp [pathEvents]
  | cons r rs ih =>
    rw [List.cons_append,pathEvents,pathEvents,ih,List.append_assoc,List.length_cons]
    rw [show n + 1 + rs.length = n + (rs.length + 1) by omega]

theorem reportEvents_append (g : Growth) (word stride n : Nat)
    (left right : List plan.reports.Report) :
    reportEvents g word stride n (left ++ right) =
      reportEvents g word stride n left ++ reportEvents g word stride (n + left.length) right :=
  pathEvents_append _ g word stride n left right

/-- Every checked growth is a prefix of the actual output history. -/
theorem reportEvents_prefix (g : Growth) (word stride n : Nat)
    {left right : List plan.reports.Report} (before : left.IsPrefix right) :
    (reportEvents g word stride n left).IsPrefix (reportEvents g word stride n right) := by
  obtain ⟨suffix,rfl⟩ := before
  exact ⟨_,(reportEvents_append g word stride n left suffix).symm⟩


/-- A stopped report writer has encountered the first refused allocation
or the first request that exceeds the signed byte limit. -/
def WriteStop (m : Machine) (history : List Event) (stop : eval.storage.Stop) : Prop :=
  ∃ bytes, (stop = .Refused ∧ ResourceFailureAt m history (.refused bytes)) ∨
    (stop = .Layout ∧ ResourceFailureAt m history (.layout bytes))

theorem failure_append {m : Machine} {history : List Event} {reason : ResourceFailure}
    (failure : ResourceFailureAt m history reason) (tail : List Event) :
    ResourceFailureAt m (history ++ tail) reason := by
  obtain ⟨before,e,after,eq,stop,passed⟩ := failure
  exact ⟨before,e,after ++ tail,by simp [eq],stop,passed⟩

theorem WriteStop.append {m : Machine} {history : List Event} {stop : eval.storage.Stop}
    (failure : WriteStop m history stop) (tail : List Event) :
    WriteStop m (history ++ tail) stop := by
  obtain ⟨bytes,⟨code,failed⟩ | ⟨code,failed⟩⟩ := failure
  · exact ⟨bytes,.inl ⟨code,failure_append failed tail⟩⟩
  · exact ⟨bytes,.inr ⟨code,failure_append failed tail⟩⟩

end Lemma.Link.SC
