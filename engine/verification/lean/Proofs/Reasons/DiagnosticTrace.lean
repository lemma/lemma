module
public import Specification.Link.DiagnosticTrace
public import Proofs.Reasons.ReportSlots

@[expose] public section

open Aeneas.Std Lemma.Ir.Execution

namespace Lemma.Link.DiagnosticAction

variable {xs ys : List DiagnosticAction} {a b c : List plan.reports.Report}

theorem reports_append (left right : List DiagnosticAction) :
    reports (left ++ right) = reports left ++ reports right := by
  induction left with
  | nil => rfl
  | cons head tail ih => cases head <;> simp [reports,ih]

theorem Spans.thenSteps (one : Spans xs a b) (two : Spans ys b c) :
    Spans (xs ++ ys) a c := by
  unfold Spans at *
  rw [two,List.map_append,one,reports_append,← List.append_assoc,← List.map_append]

theorem Spans.prefix (span : Spans xs a b) : ReportPrefix a b := by
  unfold ReportPrefix
  rw [span,List.map_append]
  exact ⟨_,rfl⟩

theorem Spans.length (span : Spans xs a b) : b.length = a.length + (reports xs).length := by
  simpa only [List.length_map,List.length_append] using congrArg List.length span

theorem events_append (g : Growth) (word stride position n : Nat)
    (left right : List DiagnosticAction) :
    events g word stride position n (left ++ right) =
      events g word stride position n left ++
        events g word stride position (n + (reports left).length) right := by
  induction left generalizing n with
  | nil => simp [events,reports]
  | cons head tail ih =>
    cases head with
    | positions | discovery | slot | inference => simp only [List.cons_append,events,reports,ih,List.append_assoc]
    | emit =>
      simp only [List.cons_append,events,reports,ih,List.append_assoc,List.length_cons]
      rw [show n + 1 + (reports tail).length = n + ((reports tail).length + 1) by omega]

theorem Spans.events (span : Spans xs a b) (g : Growth) (word stride : Nat) :
    reportEvents g word stride 0 b = reportEvents g word stride 0 a ++
      reportEvents g word stride a.length (reports xs) := by
  rw [← reportEvents_occupied g word stride 0 b,span,reportEvents_occupied,
    SC.reportEvents_append,Nat.zero_add]

private theorem split_layout {bits : Nat} {left right : List Event}
    (whole : Addressable bits (left ++ right)) :
    Addressable bits left ∧ Addressable bits right := by
  exact ⟨⟨fun n h => whole.1 n (List.mem_append_left _ h),
          fun n h => whole.2 n (List.mem_append_left _ h)⟩,
         ⟨fun n h => whole.1 n (List.mem_append_right _ h),
          fun n h => whole.2 n (List.mem_append_right _ h)⟩⟩

/-- Only the layout check separates over the queues and the output. Grants
must still be checked in the interleaved history. -/
theorem layout {bits word stride position n : Nat} {g : Growth}
    (output : Addressable bits (reportEvents g word stride n (reports xs)))
    (queues : ∀ growth queue, positions growth queue ∈ xs →
      Addressable bits (positionEvents growth word position 0 queue))
    (walks : ∀ kind s writes, discovery kind s writes ∈ xs →
      Addressable bits (DiscoveryWrite.events s 0 0 writes))
    (slots : ∀ kind growth width occupied, slot kind growth width occupied ∈ xs →
      Addressable bits (growth.push width occupied))
    (inferences : ∀ req, inference req ∈ xs → Addressable bits req) :
    Addressable bits (events g word stride position n xs) := by
  induction xs generalizing n with
  | nil => exact output
  | cons head tail ih =>
    have rest := fun growth queue h => queues growth queue (List.mem_cons_of_mem head h)
    have others := fun kind s writes h => walks kind s writes (List.mem_cons_of_mem head h)
    have grown := fun kind policy width count h => slots kind policy width count (List.mem_cons_of_mem head h)
    have calls := fun req h => inferences req (List.mem_cons_of_mem head h)
    cases head with
    | inference req =>
      exact (inferences req List.mem_cons_self).append (ih output rest others grown calls)
    | slot kind policy width count =>
      exact (slots kind policy width count List.mem_cons_self).append (ih output rest others grown calls)
    | positions growth queue =>
      exact (queues growth queue List.mem_cons_self).append (ih output rest others grown calls)
    | discovery kind s writes =>
      exact (walks kind s writes List.mem_cons_self).append (ih output rest others grown calls)
    | emit report =>
      simp only [reports,reportEvents,pathEvents] at output
      obtain ⟨first,later⟩ := split_layout output
      exact first.append (ih later rest others grown calls)

end Lemma.Link.DiagnosticAction
