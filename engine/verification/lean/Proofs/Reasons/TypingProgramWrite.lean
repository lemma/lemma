module
public import Proofs.Reasons.TypingOutput

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem tracks_program (width : w.machine.bits = Usize.numBits)
    (rp : ir.program.Program) (out : ReportsVec) :
    w.Tracks out (program_reasons directReports rp ((),out))
      (fun state => program_reasons (plan.reports.ReportBuffer.Blanket w.host) rp (state,out)) := by
  unfold program_reasons
  apply Tracks.read
  intro b step
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,report,bind_ok]
    exact tracks_flat width out ⟨.Program,.Typing,.RootOutOfRange,false⟩ rfl
  · simp only [↓reduceIte]
    exact w.tracks_stay out

end Lemma.Link.SC.Writer
