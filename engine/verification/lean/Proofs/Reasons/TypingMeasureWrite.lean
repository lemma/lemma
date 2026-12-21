module
public import Proofs.Plan.MeasuresOk5
public import Proofs.Plan.MeasuresOk6
public import Proofs.Reasons.InferenceWrite
public import Proofs.Reasons.TypingBranches

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem tracks_measure_reasons (width : w.machine.bits = Usize.numBits)
    {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) (fit : P.Fits) (i : Usize)
    (out : ReportsVec) :
    w.Tracks out (measure_reasons directReports rp i ((),out))
      (fun state => measure_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp i (state,out)) := by
  simp only [measure_reasons,uncurry,report,bind_ok]
  by_cases present : i < alloc.vec.Vec.len rp.measures
  · simp only [present,ite_true]
    obtain ⟨hp,hn,hC⟩ := Meas.rep_parts fit
    have valid : i.val < P.measures.length := by have := Meas.meas_len h; scalar_tac
    obtain ⟨ids,cycle,walk,post⟩ := Meas.reachable_spec h hp hn i valid true
    obtain ⟨d,tables,_⟩ := Meas.dimension_from_proof h hp hC i ids post.start
      post.distinct (post.closed (.inl rfl))
    obtain ⟨b,check,_⟩ := Meas.linked_proof h fit i
    repeat' first
      | (apply Tracks.check check
         · typing_stop
         simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok])
      | (apply Tracks.check walk
         · typing_stop
         simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok])
      | (apply Tracks.check tables
         · typing_stop
         simp only [uncurry,bind_ok])
      | typing_step width
  · simp only [present,ite_false]
    exact tracks_stay _ _

end Lemma.Link.SC.Writer
