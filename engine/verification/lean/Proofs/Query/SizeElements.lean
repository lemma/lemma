module

public import Proofs.Query.SizeGiven
public import Proofs.Query.SizeRules

/-! The sizes of the rules of the elements of a place (`World::elements` of `world.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size
open plan.occurrences.Direct.Insts Lemma.Link.WorldStorage Lemma.Link.QueryTable

variable {C : Caps} {ctx : eval.context.Ctx}

theorem core_option_Option_expect {T : Type} (o : Option T) (m : Str) :
    Post (core.option.Option.expect o m) fun x => o = some x := by
  cases o with
  | none => exact post_fail
  | some x => exact post_ok.mpr rfl

theorem direct_instances (h : eval.heap.Heap) (r : eval.query.table.Rep) :
    eval.query.world.try_insts_of (Lemma_irPlanTypingSlot _) h r () = (do
      let v ← Lemma.Link.WorldStorage.directInsts h r
      Result.ok (.Ok v,())) := by
  have ok : Post (eval.query.world.try_insts_of (Lemma_irPlanTypingSlot _) h r ())
      fun z => ∃ v, z.1 = .Ok v := by
    unfold eval.query.world.try_insts_of
    refine post_bind (post_true _) fun values _ => ?_
    unfold eval.query.world.try_insts_of_loop
    refine post_loop (fun _ => True) trivial ?_
    rintro ⟨⟨⟩,v,k⟩ -
    simp only [eval.query.world.try_insts_of_loop.body,Lemma_irPlanTypingSlot.store,Std.bind_assoc,
      core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok]
    size_auto
    exact ⟨_,rfl⟩
  unfold Lemma.Link.WorldStorage.directInsts
  cases eq : eval.query.world.try_insts_of (Lemma_irPlanTypingSlot _) h r () with
  | ret a =>
    rw [eq] at ok
    obtain ⟨res,⟨⟩⟩ := a
    obtain ⟨v,hv⟩ := post_ok.mp ok
    change res = .Ok v at hv
    subst res
    simp [uncurry,plan.types.copied]
  | div => simp
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp

theorem eval_query_world_World_add_from {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.add_from Lemma_irEvalQueryWorldRecordBuffer directIds w p e ())
      fun r => Adds C ctx w h 1 r.1 r.2.1 h := by
  unfold eval.query.world.World.add_from
  simp only [try_recall_eq,eval.query.world.Elems.try_add,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto
  all_goals exact (no_insert_stop (by assumption)).elim

theorem eval_query_world_World_pass_elements_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (p : eval.outcome.Place)
    (s : eval.query.table.IdSet) (e : eval.query.world.Elems) (a : ir.program.Program)
    (b : ir.annotations.Annotations) (t : eval.context.Tables) (r : eval.request.Request) :
    Post (eval.query.world.World.pass_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds
      w h p s e () a b t r 0#usize) fun r =>
      Adds C ctx w h s.items.val.length r.1 r.2.1 h := by
  unfold eval.query.world.World.pass_elements_loop
  world_loop (fun x => x.2.2.2.val ≤ s.items.val.length ∧ Fit C ctx w h (x.2.2.2.val * 1) x.1 h)
  rintro ⟨w1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.pass_elements_loop.body]
  world_auto

theorem eval_query_world_World_pass_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (s : eval.query.table.IdSet)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.pass_elements Lemma_irEvalQueryWorldRecordBuffer directIds
      w h p s e ()) fun r =>
      Adds C ctx w h s.items.val.length r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.pass_elements
  world_auto

theorem eval_query_world_World_member_element {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (j l : Usize) (s : eval.query.table.IdSet) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.member_element Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer
      w h j l s e ()) fun r =>
      Adds C ctx w h 2 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.member_element
  simp only [Lemma_irEvalCellsFrameBuffer.frame,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_member_elements_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (s : eval.query.table.IdSet)
    (e : eval.query.world.Elems) (l : Usize) (js : alloc.vec.Vec Usize)
    (hn : js.val.length ≤ C.insts) :
    Post (eval.query.world.World.member_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer
      w h s e () l js 0#usize) fun r =>
      Adds C ctx w h (2 * C.insts) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.member_elements_loop
  world_loop (fun x => x.2.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * 2) x.1 x.2.1)
  rintro ⟨w1, h1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.member_elements_loop.body]
  world_auto

theorem eval_query_world_World_member_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (s : eval.query.table.IdSet)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.member_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _)
      w h p s e ()) fun r =>
      Adds C ctx w h (2 * C.insts + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.member_elements
  simp only [rep_eq,direct_instances,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_picked_elements_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (e : eval.query.world.Elems)
    (s : eval.query.table.Record) (hn : s.elems.items.val.length ≤ C.elems) :
    Post (eval.query.world.World.picked_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds
      w h e () s 0#usize) fun r =>
      Adds C ctx w h C.elems r.1 r.2.1 h := by
  unfold eval.query.world.World.picked_elements_loop
  world_loop (fun x => x.2.2.2.val ≤ s.elems.items.val.length ∧
    Fit C ctx w h (x.2.2.2.val * 1) x.1 h)
  rintro ⟨w1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.picked_elements_loop.body]
  world_auto

theorem eval_query_world_World_picked_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.picked_elements Lemma_irEvalQueryWorldRecordBuffer directIds
      w h p e ()) fun r =>
      Adds C ctx w h (C.elems + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.picked_elements
  simp only [try_top_eq,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_end_element {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (l : Usize) (b : Bool) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.end_element Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsRowBuffer
      w h l b e ()) fun r =>
      Adds C ctx w h 3 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.end_element
  simp only [Lemma.Link.Lists.direct_row,try_recall_eq,eval.query.world.Elems.try_add,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto
  all_goals exact (no_insert_stop (by assumption)).elim

theorem eval_query_world_World_end_elements_loop0 {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (e : eval.query.world.Elems) (js : Slice Usize)
    (hn : js.val.length ≤ C.lists) :
    Post (eval.query.world.World.end_elements_loop0 Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsRowBuffer
      w h e () js 0#usize) fun r =>
      Adds C ctx w h (3 * C.lists) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.end_elements_loop0
  world_loop (fun x => x.2.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * 3) x.1 x.2.1)
  rintro ⟨w1, h1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.end_elements_loop0.body]
  world_auto

theorem eval_query_world_World_end_elements_loop1 {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (e : eval.query.world.Elems) (js : Slice Usize)
    (hn : js.val.length ≤ C.lists) :
    Post (eval.query.world.World.end_elements_loop1 Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsRowBuffer
      w h e () js 0#usize) fun r =>
      Adds C ctx w h (3 * C.lists) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.end_elements_loop1
  world_loop (fun x => x.2.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * 3) x.1 x.2.1)
  rintro ⟨w1, h1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.end_elements_loop1.body]
  world_auto

theorem eval_query_world_World_end_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.end_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsRowBuffer
      w h p e ()) fun r =>
      Adds C ctx w h (3 * C.lists + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.end_elements
  simp only [rep_eq,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_condition {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l c k : Usize) :
    Post (eval.query.world.World.condition Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalSteps_listsMapBuffer
      w h p l c k ()) fun r =>
      Adds C ctx w h 5 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.condition
  simp only [Lemma.Link.Lists.direct_row,Lemma_irEvalSteps_listsMapBuffer.bind,rep_eq,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

/-- The conditions that `find` reads of one list: at most one of each element. -/
theorem eval_query_world_World_conditions_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l c n : Usize) (hn : n.val ≤ C.len) (b : Bool) :
    Post (eval.query.world.World.conditions_loop Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h p l c () n (alloc.vec.Vec.new Usize)
      (alloc.vec.Vec.new eval.query.table.Rep) (alloc.vec.Vec.new Bool) b) fun r =>
      Adds C ctx w h (5 * C.len) r.1 r.2.1 r.2.2.1 ∧
        OnOk r.1 fun x => x.reps.val.length ≤ C.len := by
  unfold eval.query.world.World.conditions_loop
  world_loop (fun x => x.2.2.2.2.1.val.length ≤ n.val ∧
    Fit C ctx w h (x.2.2.2.2.1.val.length * 5) x.1 x.2.1)
  rintro ⟨w1, h1, ⟨⟩, ts, rs, fs, go⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.conditions_loop.body,Lemma_irPlanTypingSlot.store,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_conditions {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l c : Usize)
    (hl : listLen h.cells.val l.val ≤ C.len) :
    Post (eval.query.world.World.conditions Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h p l c ()) fun r =>
      Adds C ctx w h (5 * C.len) r.1 r.2.1 r.2.2.1 ∧
        OnOk r.1 fun x => x.reps.val.length ≤ C.len := by
  unfold eval.query.world.World.conditions
  refine post_bind (eval_cells_list_len h l) fun o ho => ?_
  refine post_bind (core_option_Option_expect o _) fun n hn => ?_
  exact eval_query_world_World_conditions_loop hw p l c n (by rw [ho n hn]; exact hl) true

theorem eval_query_world_World_found_elements_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (e : eval.query.world.Elems)
    (ts : alloc.vec.Vec Usize) (rs : alloc.vec.Vec eval.query.table.Rep)
    (fs : alloc.vec.Vec Bool) (reads : Usize) (hn : rs.val.length ≤ C.len) :
    Post (eval.query.world.World.found_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds
      w h e () ts rs fs reads 0#usize) fun r =>
      Adds C ctx w h C.len r.1 r.2.1 h := by
  unfold eval.query.world.World.found_elements_loop
  world_loop (fun x => x.2.2.2.val ≤ rs.val.length ∧
    Fit C ctx w h (x.2.2.2.val * 1) x.1 h)
  rintro ⟨w1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.found_elements_loop.body]
  world_auto

theorem eval_query_world_World_found_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l c : Usize) (e : eval.query.world.Elems)
    (hl : listLen h.cells.val l.val ≤ C.len) :
    Post (eval.query.world.World.found_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h p l c e ()) fun r =>
      Adds C ctx w h (6 * C.len) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.found_elements
  world_auto

theorem eval_query_world_World_found_in_lists_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (p : eval.outcome.Place) (ls : Slice Usize)
    (hn : ls.val.length ≤ C.lists) (hl : ListsIn C.len h.cells.val ls.val) (c : Usize)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.found_in_lists_loop Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h p ls c e () 0#usize) fun r =>
      Adds C ctx w h (C.lists * (6 * C.len)) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.found_in_lists_loop
  world_loop (fun x => x.2.2.2.2.val ≤ ls.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * (6 * C.len)) x.1 x.2.1)
  rintro ⟨w1, h1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.found_in_lists_loop.body]
  world_auto

theorem eval_query_world_World_found_in_lists {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (ls : Slice Usize)
    (hn : ls.val.length ≤ C.lists) (hl : ListsIn C.len h.cells.val ls.val) (c : Usize)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.found_in_lists Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h p ls c e ()) fun r =>
      Adds C ctx w h (C.lists * (6 * C.len)) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.found_in_lists
  world_auto

theorem eval_query_world_World_find_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.find_elements Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h p e ()) fun r =>
      Adds C ctx w h (C.lists * (6 * C.len) + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.find_elements
  simp only [rep_eq,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_late_add {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_add Lemma_irEvalQueryWorldRecordBuffer directIds
      w p e ()) fun r =>
      Adds C ctx w h 1 r.1 r.2.1 h := by
  unfold eval.query.world.World.late_add
  simp only [try_late_eq,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto
  exact (no_insert_stop (by assumption)).elim

theorem eval_query_world_World_late_pending_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.table.IdSet) (hn : s.items.val.length ≤ C.elems)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_pending_loop Lemma_irEvalQueryWorldRecordBuffer directIds
      w h s e () 0#usize) fun r =>
      Adds C ctx w h C.elems r.1 r.2.1 h := by
  unfold eval.query.world.World.late_pending_loop
  world_loop (fun x => x.2.2.2.val ≤ s.items.val.length ∧
    Fit C ctx w h (x.2.2.2.val * 1) x.1 h)
  rintro ⟨w1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.late_pending_loop.body]
  world_auto

theorem eval_query_world_World_late_pending {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.table.IdSet) (hn : s.items.val.length ≤ C.elems)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_pending Lemma_irEvalQueryWorldRecordBuffer directIds
      w h s e ()) fun r =>
      Adds C ctx w h C.elems r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_pending
  world_auto

theorem eval_query_world_World_late_of_element {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_of_element Lemma_irEvalQueryWorldRecordBuffer directIds
      w h p e ()) fun r =>
      Adds C ctx w h (C.elems + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_element
  simp only [try_recall_eq,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_late_of_pick {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_of_pick Lemma_irEvalQueryWorldRecordBuffer directIds
      w h p e ()) fun r =>
      Adds C ctx w h (C.elems + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_pick
  simp only [try_recall_eq,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_late_of_member {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (j l row : Usize) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_of_member Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer
      w h j l row e ()) fun r =>
      Adds C ctx w h 2 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_member
  simp only [Lemma_irEvalCellsFrameBuffer.frame,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_late_of_members_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (e : eval.query.world.Elems) (l row : Usize)
    (js : alloc.vec.Vec Usize) (hn : js.val.length ≤ C.insts) :
    Post (eval.query.world.World.late_of_members_loop Lemma_irEvalQueryWorldProjectionBuffer (Lemma_irPlanTypingSlot _)
      w h e () l row js 0#usize) fun r =>
      Adds C ctx w h (2 * C.insts) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_members_loop
  world_loop (fun x => x.2.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * 2) x.1 x.2.1)
  rintro ⟨w1, h1, e1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.late_of_members_loop.body]
  world_auto

theorem eval_query_world_World_late_of_members {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_of_members Lemma_irEvalQueryWorldProjectionBuffer (Lemma_irPlanTypingSlot _)
      w h p e ()) fun r =>
      Adds C ctx w h (2 * C.insts + 2) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_members
  simp only [direct_operand_call,Lemma_irEvalQueryWorldProjectionBuffer.possible_row,direct_instances,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_late_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_elements Lemma_irEvalQueryWorldProjectionBuffer (Lemma_irPlanTypingSlot _)
      w h p e ()) fun r =>
      Adds C ctx w h (2 * C.elems + 2 * C.insts + 4) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_elements
  world_auto

/-- What the rules of the elements of a place with `n` reads add. -/
def elementRules (C : Caps) (n : Nat) : Nat :=
  C.lists * (2 * C.len) + n + 4 * C.insts + 3 * C.elems + 3 * C.lists + C.lists * (6 * C.len) + 8

theorem eval_query_world_World_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (r : eval.query.table.Rep)
    (hr : RepCap C h.cells.val r) (s : eval.query.table.IdSet) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.elements Lemma_irEvalQueryWorldProjectionBuffer Lemma_irEvalSteps_listsMapBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h p r s e ()) fun r =>
      Adds C ctx w h (elementRules C s.items.val.length) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.elements elementRules
  world_auto

end Lemma.Size
