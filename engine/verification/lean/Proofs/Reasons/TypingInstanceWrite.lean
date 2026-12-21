module
public import Proofs.Reasons.TypingBranches

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem tracks_instance_reasons (width : w.machine.bits = Usize.numBits)
    (rp : ir.program.Program) (sh : plan.Shared) (spot : plan.reports.Spot) (d : Usize) (mi : Usize)
    (out : ReportsVec) :
    w.Tracks out (instance_reasons directReports rp sh spot d mi ((),out))
      (fun state => instance_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp sh spot d mi (state,out)) := by
  simp only [instance_reasons,uncurry,report,bind_ok]
  repeat' typing_step width

end Lemma.Link.SC.Writer
