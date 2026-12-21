module
public import Proofs.Reasons.PositionTraversal

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.PositionWriter

open HeapSpec plan.scope_reasons plan.reports

variable {M : Type} {w : PositionWriter M}
  {rp : ir.program.Program} {ra : ir.annotations.Annotations}

private theorem walk_unfold (inst : ReportBuffer M) (s : M) (q : Positions) (next : Usize) :
    ann_positions_loop inst rp ra s q next = (do
      let action ← ann_positions_loop.body inst rp ra s q next
      match action with
      | .cont t => ann_positions_loop inst rp ra t.1 t.2.1 t.2.2
      | .done x => ok x) := by
  unfold ann_positions_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem tracks_enqueued (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (q : Positions) (next : Usize) :
    w.Tracks q (enqueue_children directReports rp ra q next ())
      (fun s => enqueue_children (ReportBuffer.Blanket w.host) rp ra q next s) := by
  unfold enqueue_children
  apply Tracks.read
  intro pos found
  apply Tracks.read
  intro node indexed
  apply Tracks.read
  intro count counted
  exact tracks_children physical width q next pos.expr pos.in_body pos.ann node count 0#usize

theorem tracks_queue (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (q : Positions) (i : Usize) :
    w.Tracks q (ann_positions_loop directReports rp ra () q i)
      (fun s => ann_positions_loop (ReportBuffer.Blanket w.host) rp ra s q i) := by
  rw [walk_unfold]
  conv => arg -1; ext s; rw [walk_unfold]
  by_cases more : i < q.len
  · obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [ann_positions_loop.body,more,ite_true,Std.bind_assoc,inc,bind_ok]
    apply Tracks.bind (tracks_enqueued physical width q i)
    · intro reason s
      simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    intro next call
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    exact tracks_queue physical width next j
  · simp only [ann_positions_loop.body,more,ite_false,bind_ok]
    exact w.tracks_stay q
termination_by Usize.max - i.val
decreasing_by scalar_tac

private def enqueueRoot (w : PositionWriter M) (pos : AnnPos) (s : M) : Enqueued M := do
  let (result,final,buffer) ← ReportBuffer.Blanket.position w.host s (alloc.vec.Vec.new _) pos
  match result with
  | .Err reason => ok (.Err reason,final)
  | .Ok _ => ok (.Ok buffer,final)

theorem tracks_walk (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (expr : Usize) (ann : plan.AnnRef) :
    w.Tracks (alloc.vec.Vec.new _) (ann_positions directReports rp ra expr ann ())
      (fun s => ann_positions (ReportBuffer.Blanket w.host) rp ra expr ann s) := by
  let pos : AnnPos := ⟨expr,ann,false,true,alloc.vec.Vec.new _⟩
  intro result direct
  simp only [ann_positions,plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.position,
    uncurry,Std.bind_assoc,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at direct
  obtain ⟨mid,push,rest⟩ := (bind_eq_ok ..).mp direct
  have first : w.Follows (alloc.vec.Vec.new _) mid (enqueueRoot w pos) := by
    apply root (pos := pos) width rfl push
    intro state answer last q made
    cases answer <;> simp [enqueueRoot,made,uncurry,bind_ok]
  obtain ⟨v,eq,tail⟩ := tracks_queue physical width mid 0#usize result rest
  refine ⟨v,eq,first.thenRun tail ?_ ?_⟩
  · intro state s call
    unfold enqueueRoot at call
    obtain ⟨⟨r,z,q⟩,added,after⟩ := (bind_eq_ok ..).mp call
    dsimp only [pos] at added
    cases r with
    | Err => cases ok_injective after
    | Ok =>
      cases ok_injective after
      simp [ann_positions,
        added,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  · intro state s reason call
    unfold enqueueRoot at call
    obtain ⟨⟨r,z,q⟩,added,after⟩ := (bind_eq_ok ..).mp call
    dsimp only [pos] at added
    cases r with
    | Ok => cases ok_injective after
    | Err =>
      cases ok_injective after
      simp [ann_positions,added,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Link.SC.PositionWriter
