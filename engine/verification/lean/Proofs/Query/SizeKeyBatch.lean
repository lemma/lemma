module
public import Proofs.Query.SizeKeyRows

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link.QueryTable Lemma.Link.QueryLists eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

/-- The first missing place travels separately in the suspension. -/
theorem eval_query_astep_need_all (rs : ReadReps)
    (ps : Slice eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.try_need_all
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rs ps more ()) fun r =>
      OnStop r.1 False ∧ r.2.1.val.length ≤ more.val.length + (ps.val.length - 1) := by
    unfold eval.query.astep.try_need_all eval.query.astep.try_need_all_loop
    refine post_loop (fun x => x.2.2.2.val ≤ ps.val.length ∧
      x.1.val.length ≤ more.val.length + (if x.2.2.1.isSome then x.2.2.2.val - 1 else 0) ∧
      (x.2.2.1.isSome → 0 < x.2.2.2.val)) ⟨by simp,by simp⟩ ?_
    rintro ⟨dst,⟨⟩,first,k⟩ ⟨a1,a2,a3⟩
    cases first <;> simp [Option.isSome] at a2 a3 <;> simp only [eval.query.astep.try_need_all_loop.body,core.option.Option.is_none,Option.isSome,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
      eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch] <;> size_auto

variable {C : Caps}

/-- The queue grows by at most one place per row. Only a visited row
    can add frames, one per key field. -/
theorem key_batch_loop {l : Look} (hc : ProgCap C l.ctx)
    (h : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place)
    (span : eval.heap.Span) (g : Gathered) (hg : g.reads.val.length ≤ 1) :
    Post (lists.request_row_keys_loop Lemma_irEvalCellsFrameBuffer directIds directPlaceSlot
      h l.ctx.program l.ctx.annotations l.ctx.tables l.ctx.request l.reps more () span.chunk span.start span.len g span.len 0#usize)
      fun r => Grew h (span.len.val * C.keys) r.2.1 ∧
        OnStop r.1 (Full (h.cells.val.length + span.len.val * C.keys)) ∧
        r.2.2.1.val.length ≤ more.val.length + span.len.val := by
  have reads := fun g ps => body_reads g ps
  have queue := fun ps => eval_query_astep_need_all l.reps ps more
  have frames := fun heap inst => eval_query_astep_lists_key_places hc heap inst
  unfold lists.request_row_keys_loop
  refine post_loop (fun x => x.2.2.2.2.val ≤ span.len.val ∧
    Grew h (x.2.2.2.2.val * C.keys) x.1 ∧
    x.2.2.1.reads.val.length + x.2.2.2.1.val ≤ 1 + span.len.val)
    ⟨by simp, (Grew.refl _).mono (by simp), by dsimp only; omega⟩ ?_
  rintro ⟨h1,⟨⟩,s,left,k⟩ ⟨hi,growth,space⟩
  have step : k.val < span.len.val → k.val * C.keys + C.keys ≤ span.len.val * C.keys :=
    fun h => by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  have le := Nat.mul_le_mul_right C.keys hi
  have adv : ∀ j : Usize, j.val = k.val + 1 → j.val * C.keys = k.val * C.keys + C.keys :=
    fun j h => by rw [h, Nat.succ_mul]
  simp only [lists.request_row_keys_loop.body]
  keys_walk
  all_goals
    try have := step (by scalar_tac)
    try have := adv _ (by assumption)
  all_goals size_done
  all_goals first | exact OnStop.mono (by assumption) False.elim | (subst_vars; simp [lists.allocated] at *)

theorem key_batch {l : Look} (hc : ProgCap C l.ctx) (h : eval.heap.Heap)
    (v : Usize) (first : eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) :
    Post (lists.request_row_keys Lemma_irEvalCellsFrameBuffer directIds directPlaceSlot
      h l v first more ()) fun r =>
      Grew h (listLen h.cells.val v.val * C.keys) r.2.1 ∧
      OnStop r.1 (Full (h.cells.val.length + listLen h.cells.val v.val * C.keys)) ∧
      r.2.2.1.val.length ≤ more.val.length + listLen h.cells.val v.val := by
  unfold lists.request_row_keys
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun c eq => ?_
  unfold listLen
  rw [eq]
  cases c <;> try exact post_ok.mpr ⟨(Grew.refl h).mono (Nat.zero_le _),trivial,Nat.le_add_right _ _⟩
  case List span =>
    simp only [direct_gather,direct_read,Std.bind_assoc,uncurry,bind_ok,
      lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    refine post_bind (P := fun g => g.reads.val = []) ?_ fun g hg => ?_
    · rw [Lemma.Link.QueryTable.new_gathered]
      lists_walk
      rfl
    refine post_bind (Link_QueryLists_directRead g first) fun dst len => ?_
    exact key_batch_loop hc h more span dst (by rw [hg] at len; exact len)

end Lemma.Size
