module
public import Proofs.Reasons.TypingPathWrite
public import Proofs.Reasons.TypingFailureWrite

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem Tracks.branch {out : ReportsVec} {b : Prop} [Decidable b]
    {yes no : Emission Unit} {left right : M → Emission M}
    (positive : w.Tracks out yes left) (negative : w.Tracks out no right) :
    w.Tracks out (if b then yes else no) (fun s => if b then left s else right s) := by
  by_cases h : b
  · simp only [h,ite_true]; exact positive
  · simp only [h,ite_false]; exact negative

macro "typing_step " width:term : tactic => `(tactic|
  first
  | exact tracks_stay _ _
  | (apply Tracks.push $width rfl
     · typing_stop
     · typing_stop
     intro next
     simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok])
  | (apply Tracks.read
     intro value call)
  | apply Tracks.branch
  | split)

theorem tracks_about (width : w.machine.bits = Usize.numBits)
    (rp : ir.program.Program) (sh : plan.Shared) (spot : plan.reports.Spot) (d mi : Usize)
    (out : ReportsVec) :
    w.Tracks out (about_reasons directReports rp sh spot d mi ((),out))
      (fun state => about_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp sh spot d mi (state,out)) := by
  simp only [about_reasons,uncurry,report,bind_ok]
  repeat' typing_step width

end Lemma.Link.SC.Writer
