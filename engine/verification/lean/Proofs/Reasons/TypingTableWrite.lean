module
public import Proofs.Reasons.TypingBranches
public import Proofs.Reasons.TypingSizeSpot

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}
private theorem table_unfold (inst : plan.reports.ReportBuffer M)
    (rp : ir.program.Program) (d : Usize) (state : M) (out : ReportsVec) (i : Usize) :
    table_reasons_loop inst rp d state out d i = (do
      let action ← table_reasons_loop.body inst rp d d state out i
      match action with
      | .cont t => table_reasons_loop inst rp d t.1 t.2.1 d t.2.2
      | .done result => ok result) := by
  unfold table_reasons_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem tracks_typing_tables (width : w.machine.bits = Usize.numBits)
    (rp : ir.program.Program) (d : Usize) (out : ReportsVec) (i : Usize) :
    w.Tracks out (table_reasons_loop directReports rp d () out d i)
      (fun state => table_reasons_loop (plan.reports.ReportBuffer.Blanket w.host)
        rp d state out d i) := by
  rw [table_unfold]
  conv => arg -1; ext state; rw [table_unfold]
  simp only [table_reasons_loop.body,Std.bind_assoc]
  apply Tracks.read
  intro defn atDef
  by_cases more : i < defn.tables.len
  · obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [more,ite_true,Std.bind_assoc,inc,bind_ok,report,distribute_branch]
    repeat' first
      | exact tracks_typing_tables width rp d _ j
      | simp only [Std.bind_assoc,distribute_branch,bind_ok]
      | typing_step width
  · simp only [more,ite_false,bind_ok]
    exact w.tracks_stay out
termination_by Usize.max - i.val
decreasing_by all_goals scalar_tac

end Lemma.Link.SC.Writer
