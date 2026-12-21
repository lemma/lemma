module
public import Proofs.Reasons.TypingMemberWrite
public import Proofs.Reasons.TypingDefinitionWrite
public import Proofs.Reasons.TypingMeasureWrite
public import Proofs.Reasons.TypingSizeSpotWrite

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

variable {M : Type} {w : Writer M} {rp : ir.program.Program} {ra : ir.annotations.Annotations}

/-- Typing preserves report order and the host history through every spot.
Repeated size paths consume a slot only at the first occurrence. -/
theorem tracks_typing (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (sh : plan.Shared)
    (spot : plan.reports.Spot) (out : ReportsVec) {P : Ir.Program} {A : Ir.Annotations}
    (hin : PlanInputs rp ra P A) (indexes : ReportIndexes rp ra P A sh)
    {S : Spot} (hs : SpotRep spot S) (ready : w.Covers rp ra P A) :
    w.Tracks out (plan.reasons.typing_reasons directReports rp ra sh spot out ())
      (plan.reasons.typing_reasons (plan.reports.ReportBuffer.Blanket w.host) rp ra sh spot out) := by
  unfold plan.reasons.typing_reasons plan.typing_reasons.reasons
  cases spot with
  | Program => exact tracks_program width rp out
  | Measure i => exact tracks_measure_reasons width hin.1 hin.2.2.2.2.1 i out
  | Definition d => exact tracks_definition_reasons width sh.members rp d out
  | Member d l =>
    cases S <;> simp only [SpotRep] at hs
    exact tracks_member_reasons physical width rp ra sh (.Member d l) d l out hin indexes hs.1 hs.2 ready
  | Size d m u =>
    cases S <;> simp only [SpotRep] at hs
    exact tracks_size_spot_reasons physical width sh rp ra (.Size d m u) d m u hs.1 hs.2.1
      hs.2.2 out hin indexes ready

end Lemma.Link.SC.Writer
