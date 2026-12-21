module
public import Proofs.Reasons.TypingBranches

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem tracks_declared_reasons (width : w.machine.bits = Usize.numBits)
    (rp : ir.program.Program) (spot : plan.reports.Spot) (d : Usize) (mi : Usize)
    (out : ReportsVec) :
    w.Tracks out (declared_reasons directReports rp spot d mi ((),out))
      (fun state => declared_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp spot d mi (state,out)) := by
  simp only [declared_reasons,uncurry,report,bind_ok]
  repeat' typing_step width
  all_goals simp only [uncurry,bind_ok,Std.bind_assoc]
  all_goals repeat' typing_step width

end Lemma.Link.SC.Writer
