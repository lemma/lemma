module
public import Proofs.Reasons.TypingProgramWrite
public import Proofs.Reasons.TypingWrite
public import Proofs.Reasons.TypingTransfer

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

private theorem failure_unfold (inst : plan.reports.ReportBuffer M)
    (spot : plan.reports.Spot) (start : Usize) (state : M) (out : ReportsVec) (found : DiagnosticPaths) (i : Usize) :
    size_failures_loop inst spot start found state out i = (do
      let action ← size_failures_loop.body inst spot start found state out i
      match action with
      | .cont t => size_failures_loop inst spot start t.1 t.2.1 t.2.2.1 t.2.2.2
      | .done result => ok result) := by
  unfold size_failures_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem tracks_size_failures (width : w.machine.bits = Usize.numBits)
    (spot : plan.reports.Spot) (start : Usize) (found : DiagnosticPaths) (out : ReportsVec) (i : Usize) :
    w.Tracks out (size_failures_loop directReports spot start found () out i)
      (fun state => size_failures_loop (plan.reports.ReportBuffer.Blanket w.host)
        spot start found state out i) := by
  rw [failure_unfold]
  conv => arg -1; ext state; rw [failure_unfold]
  by_cases more : i < found.len
  · have lt := (vec_len_lt found i).mp more
    obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hit := List.getElem?_eq_getElem lt
    simp only [size_failures_loop.body,more,ite_true,alloc.vec.Vec.index_mut_slice_index,
      vec_idx_mut i hit,take_failure,core.mem.swap,uncurry,bind_ok,Std.bind_assoc]
    apply Tracks.bind (tracks_size_path width out start spot _ _)
    · intros
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    intro next call
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc]
    exact tracks_size_failures width spot start _ next j
  · simp only [size_failures_loop.body,more,ite_false,bind_ok]
    exact w.tracks_stay out
termination_by Usize.max - i.val
decreasing_by scalar_tac

end Lemma.Link.SC.Writer
