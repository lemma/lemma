module
public import Specification.Ir.Continuation
public import Proofs.Execution

@[expose] public section

namespace Lemma.Ir.Execution

variable {m : Machine} {prior events : List Event}

theorem Machine.after_append (m : Machine) (prior events : List Event) :
    (m.after prior).after events = m.after (prior ++ events) := by
  simp [Machine.after, List.append_assoc]

theorem Event.check_after (m : Machine) (prior events : List Event) (event : Event) :
    event.check (m.after prior) events = event.check m (prior ++ events) := by
  cases event <;> rfl

theorem checkFrom_after (m : Machine) (prior localEvents events : List Event) :
    checkFrom (m.after prior) localEvents events =
      checkFrom m (prior ++ localEvents) events := by
  induction events generalizing localEvents with
  | nil => rfl
  | cons e es ih =>
    simp only [checkFrom, Event.check_after]
    cases e.check m (prior ++ localEvents) <;> simp [ih]

theorem Passed.check_after (h : Passed m prior) (events : List Event) :
    checkFrom (m.after prior) [] events = checkFrom m [] (prior ++ events) := by
  have before : Passed m ([] ++ prior) := by simpa
  rw [checkFrom_after,List.append_nil,checkFrom_append,before.resume,List.nil_append]

theorem Passed.failure_after (h : Passed m prior) {cause : ResourceFailure} :
    ResourceFailureAt (m.after prior) events cause ↔
      ResourceFailureAt m (prior ++ events) cause := by
  rw [← stopped_iff, ← stopped_iff, h.check_after]

theorem Passed.after_iff (h : Passed m prior) :
    Passed (m.after prior) events ↔ Passed m (prior ++ events) := by
  constructor
  · intro success
    have localPass : Passed (m.after prior) ([] ++ events) := by simpa
    have pass := localPass.resume
    rw [checkFrom_after,List.append_nil] at pass
    simpa [pass] using checkFrom_spec h events
  intro success
  have pass := success.resume
  have result := checkFrom_spec (m := m.after prior) (history := []) (by simp [Passed]) events
  simpa [checkFrom_after,pass] using result

theorem Run.Meets.after {α : Type} {run : Run α} {law : α → Prop}
    (h : Passed m prior) (correct : run.Meets (m.after prior) events law) :
    run.Meets m (prior ++ events) law := by
  refine ⟨correct.safe,correct.sound,fun cause stop =>
    h.failure_after.mp (correct.stopped cause stop),?_⟩
  intro inputs room
  have all := passed_iff.mp (h.after_iff.mpr (passed_iff.mpr ⟨inputs,room⟩))
  exact correct.completes all.1 all.2

end Lemma.Ir.Execution
