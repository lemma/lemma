module
public import Proofs.Reasons.TypingProgramWrite
public import Proofs.Reasons.TypingTransfer

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

private theorem no_type_unfold (inst : plan.reports.ReportBuffer M)
    (spot : plan.reports.Spot) (state : M) (out : ReportsVec) (found : DiagnosticPaths) (i : Usize) :
    push_no_type_loop inst spot state out found i = (do
      let action ← push_no_type_loop.body inst spot state out found i
      match action with
      | .cont t => push_no_type_loop inst spot t.1 t.2.1 t.2.2.1 t.2.2.2
      | .done result => ok result) := by
  unfold push_no_type_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem tracks_no_type (width : w.machine.bits = Usize.numBits)
    (spot : plan.reports.Spot) (found : DiagnosticPaths) (out : ReportsVec) (i : Usize) :
    w.Tracks out (push_no_type_loop directReports spot () out found i)
      (fun state => push_no_type_loop (plan.reports.ReportBuffer.Blanket w.host)
        spot state out found i) := by
  rw [no_type_unfold]
  conv => arg -1; ext state; rw [no_type_unfold]
  by_cases more : i < found.len
  · have lt := (vec_len_lt found i).mp more
    obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hit := List.getElem?_eq_getElem lt
    simp only [push_no_type_loop.body,more,ite_true,alloc.vec.Vec.index_mut_slice_index,
      vec_idx_mut i hit,take_failure,core.mem.swap,uncurry,bind_ok,report,Std.bind_assoc]
    apply Tracks.push width rfl
    · intros
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intros
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    intro next
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc]
    exact tracks_no_type width spot _ next j
  · simp only [push_no_type_loop.body,more,ite_false,bind_ok]
    exact w.tracks_stay out
termination_by Usize.max - i.val
decreasing_by scalar_tac

end Lemma.Link.SC.Writer
