module
public import Specification.Link.ReportSlots
public import Proofs.Reasons.ScopeEvents

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir.Execution

namespace Lemma.Link

variable {xs ys zs : List plan.reports.Report}

theorem ReportPrefix.of_prefix (h : xs.IsPrefix ys) : ReportPrefix xs ys :=
  h.map _

theorem ReportPrefix.trans (h : ReportPrefix xs ys) (k : ReportPrefix ys zs) :
    ReportPrefix xs zs := List.IsPrefix.trans h k

theorem ReportPrefix.length_le (h : ReportPrefix xs ys) : xs.length ≤ ys.length := by
  unfold ReportPrefix at h
  simpa only [List.length_map] using h.length_le

theorem reportEvents_occupied (g : Growth) (word stride n : Nat)
    (rs : List plan.reports.Report) :
    reportEvents g word stride n (rs.map occupiedReport) = reportEvents g word stride n rs := by
  unfold reportEvents
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,pathEvents,pathEvents,ih]
    have fields : (occupiedReport r).reason = r.reason := by
      unfold occupiedReport
      split <;> rfl
    rw [fields]

theorem ReportPrefix.events (h : ReportPrefix xs ys) (g : Growth) (word stride n : Nat) :
    (reportEvents g word stride n xs).IsPrefix (reportEvents g word stride n ys) := by
  simpa only [reportEvents_occupied] using SC.reportEvents_prefix g word stride n h

end Lemma.Link
