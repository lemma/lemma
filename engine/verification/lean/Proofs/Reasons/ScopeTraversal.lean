module
public import Proofs.Reasons.PositionWalk
public import Proofs.Reasons.ScopePositions
public import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.SC.Writer

open plan.scope_reasons

variable {M : Type} {w : Writer M} {rp : ir.program.Program} {ra : ir.annotations.Annotations}

private theorem expr_unfold (inst : plan.reports.ReportBuffer M)
    (sh : plan.Shared) (place : plan.reports.Spot × Usize) (fit : Bool) (state : M)
    (out : ReportsVec) (d expr : Usize) (positions : alloc.vec.Vec AnnPos) (i : Usize) :
    emit_positions_loop inst rp ra sh d expr fit place state out positions i = (do
      let action ← emit_positions_loop.body inst rp ra d expr fit place positions sh state out i
      match action with
      | .cont q => emit_positions_loop inst rp ra q.1 d expr fit place q.2.1 q.2.2.1 positions q.2.2.2
      | .done x => ok x) := by
  unfold emit_positions_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem tracks_positions (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (sh : plan.Shared)
    (spot : plan.reports.Spot) (start : Usize) (fit : Bool) (out : ReportsVec)
    (d expr : Usize) (positions : alloc.vec.Vec AnnPos) (i : Usize)
    (invalid : w.invalid) (short : ∀ pos ∈ positions.val, pos.path.val.length < nodeLimit)
    (roots : fit = true → ∀ pos ∈ positions.val, ScopeRoot sh.members rp d expr pos) :
    w.Tracks out (emit_positions_loop directReports rp ra sh d expr fit (spot,start) () out positions i)
      (fun s => emit_positions_loop (plan.reports.ReportBuffer.Blanket w.host)
        rp ra sh d expr fit (spot,start) s out positions i) := by
  rw [expr_unfold]
  conv => arg -1; ext s; rw [expr_unfold]
  by_cases more : i < positions.len
  · obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [emit_positions_loop.body,more,ite_true,Std.bind_assoc,inc,bind_ok]
    apply Tracks.read
    intro ap read
    have pos := (HeapSpec.vec_index_usize_eq_ok_iff ..).mp read
    apply Tracks.bind (tracks_position physical width sh.members rp ra d expr fit spot start ap out
      invalid (short ap (List.mem_of_getElem? pos)) (fun yes => roots yes ap (List.mem_of_getElem? pos)))
    · intro reason s
      simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    intro one first
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc]
    apply Tracks.read
    intro node found
    apply Tracks.read
    rintro ⟨facts,opened⟩ test
    dsimp only [uncurry]
    apply Tracks.bind (tracks_add physical width one spot start opened .ApplicationOpen ap.path)
    · intro reason s
      simp [bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    intro two second
    simp only [bind_ok]
    exact tracks_positions physical width {sh with facts := facts} spot start fit two d expr positions j invalid short roots
  · simp only [emit_positions_loop.body,more,ite_false,bind_ok]
    exact w.tracks_stay out
termination_by Usize.max - i.val
decreasing_by scalar_tac

theorem tracks_expression (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (sh : plan.Shared)
    (spot : plan.reports.Spot) (start : Usize) (fit : Bool) (out : ReportsVec)
    (d expr : Usize) (ann : plan.AnnRef) (allowed : w.Allows rp ra expr ann)
    (paths : CheckedPaths sh.members rp ra d expr ann fit) :
    w.Tracks out (expression_reasons directReports rp ra sh (d,expr,ann) (spot,start) fit ((),out))
      (fun s => expression_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp ra sh (d,expr,ann) (spot,start) fit (s,out)) := by
  intro result direct
  unfold expression_reasons at direct
  obtain ⟨⟨decision,⟨⟩⟩,walk,rest⟩ := (HeapSpec.bind_eq_ok ..).mp direct
  have observed : ∀ base, (w.queue base (w.queues base)).Tracks (alloc.vec.Vec.new _)
      (ann_positions directReports rp ra expr ann ())
      (fun state => ann_positions (plan.reports.ReportBuffer.Blanket w.host) rp ra expr ann state) :=
    fun base => PositionWriter.tracks_walk (w := w.queue base (w.queues base)) physical width expr ann
  obtain ⟨ps,rfl,_⟩ := observed w.prior decision walk
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,emit_positions] at rest
  obtain ⟨prepared,checked,reports⟩ := (HeapSpec.bind_eq_ok ..).mp rest
  have roots : fit = true → ∀ pos ∈ prepared.val, ScopeRoot sh.members rp d expr pos := by
    intro yes
    simp only [yes,ite_true,ok.injEq] at checked
    subst prepared
    exact paths ps walk yes
  obtain ⟨v,eq,delivery⟩ := tracks_positions physical width sh spot start fit out d expr prepared 0#usize
    (allowed ps walk).2.1 ((allowed ps walk).2.2 fit prepared checked) roots result reports
  refine ⟨v,eq,?_⟩
  intro base
  let g := w.queues base
  let writer := w.queue base g
  obtain ⟨q,same,visit⟩ := observed base (.Ok ps) walk
  cases same
  obtain ⟨tail,span,later,scheduled,emit⟩ := delivery (writer.history ps)
  refine ⟨.positions g ps.val :: tail,span,?_,?_,?_⟩
  · intro growth queue atQueue
    rcases List.mem_cons.mp atQueue with first | rest
    · cases first
      exact (allowed ps walk).1
    · exact later growth queue rest
  · refine ⟨rfl,?_⟩
    simpa only [history,DiagnosticAction.events,List.append_nil,writer,queue,PositionWriter.history]
      using scheduled
  intro state obs here passed
  have empty : writer.history (alloc.vec.Vec.new _) = base := by
    change base ++ [] = base
    exact List.append_nil _
  have split : w.history base out.val.length (.positions g ps.val :: tail) =
      w.history (writer.history ps) out.val.length tail := by
    simp [history,DiagnosticAction.events,writer,queue,PositionWriter.history]
  rw [split]
  have next := obs.2
  simp only [history,DiagnosticAction.events,List.append_nil] at next
  obtain ⟨mid,⟨run,alive,success⟩ | ⟨reason,run,failed⟩⟩ :=
    visit.2 state (obs.1 ps rfl) (empty.symm ▸ here) (empty.symm ▸ passed)
  · simp only [expression_reasons,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      emit_positions,checked]
    exact emit mid next alive success
  · refine ⟨mid,.inr ⟨reason,?_,failed.append _⟩⟩
    simp [expression_reasons,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.SC.Writer
