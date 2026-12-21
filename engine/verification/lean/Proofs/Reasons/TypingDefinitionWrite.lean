module
public import Proofs.Reasons.TypingTableWrite

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem tracks_definition_reasons (width : w.machine.bits = Usize.numBits)
    (members : eval.table.KeyTable) (rp : ir.program.Program) (d : Usize)
    (out : ReportsVec) :
    w.Tracks out (definition_reasons directReports members rp d ((),out))
      (fun state => definition_reasons (plan.reports.ReportBuffer.Blanket w.host)
        members rp d (state,out)) := by
  simp only [definition_reasons,uncurry,report,bind_ok]
  repeat' first
    | (apply Tracks.bind (tracks_typing_tables width rp d _ 0#usize)
       · typing_stop
       intro next wrote
       simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok])
    | typing_step width

end Lemma.Link.SC.Writer
