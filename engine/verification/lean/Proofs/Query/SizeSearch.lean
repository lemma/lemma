module
public import Proofs.Query.DirectKeyOps

public import Proofs.Query.SizeHeap
public import Proofs.Query.RustSearchAt

/-! The sizes of the search of the abstract step (`search` of `astep.rs`): the loop visits each node
of the tree once, so what it adds is at most what a visit adds, for each node of the tree. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

theorem Link_QueryLists_directRead (g : eval.query.astep.Gathered) (p : eval.outcome.Place) :
    Post (Lemma.Link.QueryLists.directRead g p) fun r =>
      r.reads.val.length ≤ g.reads.val.length + 1 := by
  rw [Lemma.Link.QueryTable.gathered_read]
  size_auto

theorem eval_query_astep_Gathered_add (g : eval.query.astep.Gathered) (h : eval.heap.Heap)
    (ps : Slice eval.outcome.Place) (o : eval.outcome.Outcome) :
    Post (eval.query.astep.Gathered.add g h ps o) fun r =>
      r.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  have loop : ∀ g1 : eval.query.astep.Gathered, g1.reads = g.reads →
      Post (eval.query.astep.lists.try_read_places Lemma.Link.QueryTable.directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) g1 ps ()) fun r =>
        r.2.1.reads.val.length ≤ g.reads.val.length + ps.val.length := by
    intro g1 hg
    unfold eval.query.astep.lists.try_read_places eval.query.astep.lists.try_read_places_loop
    refine post_loop (fun x => x.2.2.val ≤ ps.val.length ∧
      x.1.reads.val.length ≤ g.reads.val.length + x.2.2.val) ⟨by simp, by simp [hg]⟩ ?_
    rintro ⟨g2, ⟨⟩, i⟩ ⟨h1, h2⟩
    simp only [eval.query.astep.lists.try_read_places_loop.body,
      Lemma.Link.QueryTable.direct_read,Std.bind_assoc,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    size_auto
  unfold eval.query.astep.Gathered.add eval.query.astep.Gathered.try_add
  size_auto

theorem eval_query_astep_present_witness (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) :
    Post (eval.query.astep.present_witness c h p) fun r => Grew h 3 r.2 := by
  unfold eval.query.astep.present_witness
  size_auto

theorem eval_query_astep_final_witness (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) :
    Post (eval.query.astep.final_witness c h p) fun r => Grew h 3 r.2 := by
  unfold eval.query.astep.final_witness
  size_auto

theorem eval_query_astep_push_items (ws : alloc.vec.Vec eval.outcome.Outcome) (ids : Slice Usize) :
    Post (eval.query.astep.push_items
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Outcome) ws ids ())
      fun r => r.1 = .Ok () := by
  unfold eval.query.astep.push_items eval.query.astep.push_items_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨v, ⟨⟩, i⟩ _
  simp only [eval.query.astep.push_items_loop.body,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_auto

theorem eval_query_astep_push_values (ws : alloc.vec.Vec eval.outcome.Outcome)
    (parts : eval.query.table.Parts) :
    Post (eval.query.astep.push_values
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Outcome) ws parts ())
      fun r => r.1 = .Ok () := by
  unfold eval.query.astep.push_values
  size_auto

theorem eval_query_astep_push_witnesses (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : eval.query.table.Rep) (m : eval.query.astep.Mode)
    (ws : alloc.vec.Vec eval.outcome.Outcome) :
    Post (eval.query.astep.push_witnesses
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepWitnessBuffer c h p r m ws ())
      fun r => Grew h 5 r.2.1 ∧ r.1 = .Ok () := by
  unfold eval.query.astep.push_witnesses
  simp only [
    plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepWitnessBuffer.missing,
    plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepWitnessBuffer.failure,
    plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.boolean,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
    core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.bind_assoc,uncurry,bind_ok]
  size_auto

theorem eval_query_astep_witnesses (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : eval.query.table.Rep) (m : eval.query.astep.Mode) :
    Post (Lemma.Link.QueryLists.directWitnesses c h p r m) fun r => Grew h 5 r.2 := by
  unfold Lemma.Link.QueryLists.directWitnesses eval.query.astep.try_witnesses
  size_auto

theorem eval_query_astep_try_witnesses (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : eval.query.table.Rep) (m : eval.query.astep.Mode) :
    Post (eval.query.astep.try_witnesses
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepWitnessBuffer c h p r m ())
      fun r => Grew h 5 r.2.1 ∧ (∃ v, r.1 = .Ok v) := by
  unfold eval.query.astep.try_witnesses
  size_auto
  exact ⟨_,rfl⟩

/-- The elements of an outcome that is a list. -/
def outLen (cells : List eval.heap.Cell) : eval.outcome.Outcome → Nat
  | .Val v => listLen cells v.val
  | .Violation _ => 0

/-- What one step of a rule gives: at most `k` cells, `k` places read and `k` elements, and it stops
only for the cells, the entries of its memo and `k` elements. -/
def StepSize (h : eval.heap.Heap) (m : eval.outcome.Memo) (k : Nat)
    (r : core.result.Result eval.outcome.Stepped eval.query.table.Halt × eval.heap.Heap) : Prop :=
  Grew h k r.2 ∧ OnStop r.1 (Full (h.cells.val.length + m.entries.val.length + k)) ∧
    OnOk r.1 fun s => match s with
      | .Done rs o => rs.val.length ≤ k ∧ outLen r.2.cells.val o ≤ k
      | .Need _ _ => True

/-- Appending the other missing places adds no heap cells. -/
theorem eval_query_astep_remaining_needs (ms : Slice eval.outcome.Place)
    (more : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.remaining_needs
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      ms more ()) fun r => r.2.1.val.length ≤ more.val.length + ms.val.length ∧ r.1 = .Ok () := by
  unfold eval.query.astep.remaining_needs eval.query.astep.remaining_needs_loop
  refine post_loop (fun x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ ms.val.length + 1 ∧
    x.1.val.length + 1 ≤ more.val.length + x.2.2.val) ⟨by simp, by simp, by simp⟩ ?_
  rintro ⟨v, ⟨⟩, i⟩ ⟨h1,h2,h3⟩
  simp only [eval.query.astep.remaining_needs_loop.body,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_auto

/-- One round of the loop of the search. -/
theorem search_body (p : ir.program.Program) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request) (reps : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (mode : eval.query.astep.Mode)
    (more : alloc.vec.Vec eval.outcome.Place) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (c : eval.query.astep.Choices) (g : eval.query.astep.Gathered)
    (ms : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) (b : Bool) (cur : Usize)
    (k : Nat) (hs : b = true → Post (eval.query.astep.concrete_step ⟨⟨p, a, t, r⟩, reps⟩ h m place cur)
      (StepSize h m k)) :
    Post (eval.query.astep.try_search_loop.body plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep p a t r reps place mode more p a t r reps h () m c g ms
      seen b cur) fun x => match x with
      | .cont (h', _, _, _, g', ms', _, _, _) => Grew h (k + 5) h' ∧
          g'.reads.val.length ≤ g.reads.val.length + k ∧
          ms'.val.length ≤ ms.val.length + 1 ∧ b = true
      | .done (r, h', more', _) => Grew h (k + 5) h' ∧ (b = false → h' = h ∧ OnStop r False) ∧
          OnStop r (Full (h.cells.val.length + m.entries.val.length + g.reads.val.length +
            ms.val.length + c.pool.val.length + k)) ∧
          (OnOk r fun g' => g' = g) ∧ more'.val.length ≤ more.val.length + ms.val.length := by
  cases b with
  | false =>
    simp only [eval.query.astep.try_search_loop.body,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    size_walk
    all_goals size_done
  | true =>
    replace hs := hs rfl
    unfold StepSize at hs
    simp only [eval.query.astep.try_search_loop.body,
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep.resume,
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer.choose_first,
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer.collect_leaf,
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
      Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    size_walk
    all_goals simp only [outLen, Option.some.injEq, forall_eq'] at *
    all_goals size_done

end Lemma.Size
