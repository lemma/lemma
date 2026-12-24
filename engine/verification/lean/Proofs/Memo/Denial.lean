module
public import Proofs.Plan.ExpressionStorage
public import Proofs.ExecutionContinuation

@[expose] public section

open Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

variable {m : Machine} {prior events : List Event} {reason : eval.storage.Stop}

/-- Earlier successes cannot explain a later halt. With addressable writes
the only remaining cause is a denied allocation in this call. -/
theorem GrowthStop.denied (failure : GrowthStop m (prior ++ events) reason)
    (passed : Passed m prior) (fits : Addressable m.bits events) :
    reason = .Refused ∧ ∃ before bytes after,
      events = before ++ .allocate bytes :: after ∧
      m.grants (prior ++ before) bytes = false := by
  cases reason <;> simp only [GrowthStop] at failure
  all_goals
    obtain ⟨bytes,fail⟩ := failure
    obtain ⟨before,e,after,eq,check,_⟩ := passed.failure_after.mpr fail
    have mem : e ∈ events := by rw [eq]; simp
    cases e with
    | input => simp [Event.check] at check
    | index => simp [Event.check] at check
    | release => contradiction
    | allocate n =>
      rw [Event.check_after] at check
      by_cases yes : m.grants (prior ++ before) n = true
      · simp [Event.check,fits.2 n mem,yes] at check
      · first
        | exact ⟨rfl,before,n,after,eq,by simpa using yes⟩
        | simp [Event.check,fits.2 n mem,yes] at check

/-- The request that a refusal names is the first event of the call that the machine does not
meet: the machine met every event before it, a layout holds its size, and the machine refuses it
at that history. -/
theorem GrowthStop.first (failure : GrowthStop m (prior ++ events) reason)
    (passed : Passed m prior) (fits : Addressable m.bits events) :
    reason = .Refused ∧ ∃ before bytes after,
      events = before ++ .allocate bytes :: after ∧ Passed m (prior ++ before) ∧
      bytes < 2 ^ (m.bits - 1) ∧ m.grants (prior ++ before) bytes = false := by
  cases reason <;> simp only [GrowthStop] at failure
  all_goals
    obtain ⟨bytes,fail⟩ := failure
    obtain ⟨before,e,after,eq,check,met⟩ := passed.failure_after.mpr fail
    have mem : e ∈ events := by rw [eq]; simp
    cases e with
    | input => simp [Event.check] at check
    | index => simp [Event.check] at check
    | release => contradiction
    | allocate n =>
      rw [Event.check_after] at check
      by_cases yes : m.grants (prior ++ before) n = true
      · simp [Event.check,fits.2 n mem,yes] at check
      · first
        | exact ⟨rfl,before,n,after,eq,passed.after_iff.mp met,fits.2 n mem,by simpa using yes⟩
        | simp [Event.check,fits.2 n mem,yes] at check

end Lemma.Link.PlanRoom
